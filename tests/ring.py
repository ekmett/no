"""Exercise Lean comparison lowering against the late-characteristic verifier."""
from pathlib import Path
import subprocess
import sys
import tempfile

no, replay, lean = (Path(x).resolve() for x in sys.argv[1:])
examples = Path(__file__).resolve().parents[1]/"examples"
verified = 0
rejected = 0


def run(*args, bad=False):
    global rejected
    result = subprocess.run(args,text=True,capture_output=True,timeout=30)
    if bad:
        rejected += 1
        expected = "reject\n" if args[0] == lean and args[1] == expanded else ""
        assert result.returncode == 1 and result.stdout == expected,(args,result)
    else:
        assert result.returncode == 0,(args,result)
    return result.stdout


def values(*xs):
    return "$values " + " ".join(map(str,xs)) + "\n"


def compile_plan(text):
    original.write_text(text)
    result = run(lean,"--ring-plan",original)
    assert result.startswith("NO-NAT-1 ")
    assert {line.split()[0] for line in result.splitlines()[1:]} <= {"add","mul","eq","v","k"}
    expanded.write_text(result)
    return result


def lift(text, bad=False):
    record.write_text(text)
    return run(lean,"--ring-values",original,record,bad=bad)


def proof(text):
    global verified
    full.write_text(text)
    assert "accept B=" in run(lean,expanded,full)
    nonce = root/f"nonce{verified}"
    proof_file = root/f"proof{verified}"
    digest = run(replay,"--commit",expanded,full,nonce).strip()
    public = run(replay,"--prove-fri",digest,expanded,full,nonce,proof_file).strip()
    assert "linked projection with full integer opening" in run(
        replay,"--verify-projection",digest,expanded,full,nonce,public,proof_file)
    verified += 1


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    original,expanded,record,full,definition,graph = [
        root/name for name in ["plan","ring","original","full","ground.no","claim"]]
    for width in range(16,513,16):
        maximum = 2**width-1
        text = f"NO-NAT-1 {width}\nv\nv\nle 0 1\nlt 0 1\nne 0 1\nne 1 0\nle 1 1\n"
        result = compile_plan(text)
        # The strict guard implies the weak order and both orientations
        # of disequality. Reflexive order needs no private slack.
        assert "mul " not in result
        expected = values(0,maximum,maximum,maximum-1)
        assert lift(values(0,maximum)) == expected
        full.write_text(expected)
        assert "accept B=" in run(lean,expanded,full)
        if width in (16,256,512):
            proof(expected)
            lift(values(maximum,0),bad=True)
            lift(values(0,0),bad=True)
            lift(values(0,maximum+1),bad=True)
            lift(values(0,maximum)*2,bad=True)
            nums = list(map(int,expected.split()[1:]))
            for i in range(2,len(nums)):
                corrupted = nums.copy()
                corrupted[i] ^= 1
                full.write_text(values(*corrupted))
                run(lean,expanded,full,bad=True)
                run(replay,expanded,full,bad=True)
    # Compare the actual compiled bytes with independent single-guard
    # specifications. Keep the first orientation when either one works.
    base = "NO-NAT-1 16\nv\nv\n"
    for tests, spec, a, b in [
        ("ne 1 0\n" + "ne 0 1\n"*1024, "ne 1 0\n", 9, 2),
        ("ne 0 1\nle 1 0\n", "lt 1 0\n", 9, 2),
        ("le 1 0\nle 0 1\n", "eq 1 0\n", 9, 9),
    ]:
        control = compile_plan(base+spec)
        opened = lift(values(a,b))
        assert compile_plan(base+tests) == control
        assert lift(values(a,b)) == opened
    for impossible in ("lt 1 1\n", "lt 0 1\nle 1 0\n", "le 1 0\nne 0 1\nle 0 1\n"):
        compile_plan(base+impossible)
        for a,b in [(0,1),(1,0),(1,1)]:
            lift(values(a,b),bad=True)
    # A repeated product still contributes a consistency equation.
    g = "mul 0 1 2\n"
    plan = compile_plan(base+"v\nne 0 1\n"+g+"ne 1 0\n"+g)
    assert plan.count(g) == 2
    assert lift(values(2,3,6))
    lift(values(2,3,7),bad=True)

    # Biased comparison on signed inputs. Only the two source words
    # receive the offset. Check the exact scratch layout in both orders.
    for width in (16, 256, 512):
        bias = 1 << (width - 1)
        compile_plan(f"NO-NAT-1 {width}\nv\nv\nne 0 1\n")
        for x,y in [(-3,5), (5,-3), (-5,-3), (-bias,bias-1), (0,-1)]:
            u,v = x+bias,y+bias
            d = abs(y-x)
            expanded_values = lift(values(u,v))
            assert expanded_values == values(u,v,max(y-x,0),max(x-y,0),max(u,v),d,d-1)
            if x == -3 and width == 16:
                proof(expanded_values)
        lift(values(bias,bias),bad=True)
        compile_plan(f"NO-NAT-1 {width}\nv\nv\nlt 0 1\n")
        for x,y in [(-3,5), (-bias,bias-1), (-1,0)]:
            u,v = x+bias,y+bias
            assert lift(values(u,v)) == values(u,v,y-x,y-x-1)
            lift(values(v,u),bad=True)
        lift(values(bias,bias),bad=True)
    # Without the zero product, equal inputs with both slacks nonzero
    # can pass all additions. The canonical expansion rejects that row.
    diseq = compile_plan("NO-NAT-1 16\nv\nv\nne 0 1\n")
    lift(values(3,3),bad=True)
    full.write_text(values(3,3,1,1,4,2,1))
    run(lean,expanded,full,bad=True)
    expanded.write_text("".join(line for line in diseq.splitlines(True)
                                if not line.startswith("mul ")))
    assert "accept B=" in run(lean,expanded,full)
    # Exceed the wire budget only after expansion.
    original.write_text("NO-NAT-1 16\n"+"v\n"*4096+"lt 0 1\n")
    run(lean,"--ring-plan",original,bad=True)
    run(lean,"--ring-values",original,record,bad=True)

    # Opposite weak orders on one product leave an equality. Check the
    # exact source graph and both openings against that canonical plan.
    folded = root / "folded.no"
    folded.write_text("bounds : nat -> nat -> type = x y =>\n"
                      "  not (lt y (mul x x)) & not (lt (mul x x) y)\n"
                      "%query bounds X Y\n")
    claim = "%check decide : (bounds 3 9)\n"
    definition.write_text(claim)
    graph.write_text(run(no, "--compile-proof", definition, folded))
    ring = compile_plan(run(no, "--air", "16", folded))
    assert ring == base + "v\nmul 0 0 2\neq 2 1\n"
    assert run(lean, "--ring-plan", expanded) == ring
    row = run(lean, "--relation-values", folded, original, graph)
    assert lift(row) == row == values(3, 9, 9)
    full.write_text(row)
    short = root / "compact"
    short.write_text(run(replay, "--boundary", expanded, full))
    assert short.read_text() == "$boundary 3 9\n"
    previous = root / "previous"
    previous.write_text(ring.replace("mul ", "k 0\nk 1\nmul "))
    for opening in (full, short):
        assert run(lean, "--link-ring", graph, folded, original, expanded, opening) == claim
        run(lean, "--link-ring", graph, folded, original, previous, opening, bad=True)

    source = examples/"pythagoras.no"
    plan = run(no,"--air","256",source)
    ir = compile_plan(plan)
    first = lift(values(7,24,625,49,576,625))
    other = lift(values(15,20,625,225,400,625))
    assert first == values(7,24,625,49,576,625,6,17,23,0,17,16)
    prefix = source.read_text().split("%query")[0]
    for args,own,wrong in [("7 24",first,other),("15 20",other,first)]:
        definition.write_text(prefix+f"answer : triple {args} 25 = decide")
        graph.write_text(run(no,"--core","answer",definition))
        proof(own)
        cmd = [lean,"--link-ring",graph,source,original,expanded,full]
        assert run(*cmd) == "accept ring link\n"
        full.write_text(wrong)
        run(*cmd,bad=True)
        full.write_text(own)
        # This extra gate is true but it changes the compiled statement.
        expanded.write_text(ir+"eq 0 0\n")
        assert "accept B=" in run(lean,expanded,full)
        run(*cmd,bad=True)
        expanded.write_text(ir)

print(f"Ring lowering: 32 widths, {verified} late-field checks, {rejected} negative controls")
