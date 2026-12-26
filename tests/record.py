"""Exercise the proved gate checker and compiled replay on identical files."""
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

no, replay, lean = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"
rng = random.Random(23017)
files = []
verdicts = []


def check_cli(root):
    def call(*args):
        return subprocess.run([lean, *args], cwd=root, capture_output=True, text=True, timeout=10)

    for flag in ("-h", "--help"):
        help_text = call(flag)
        assert help_text.returncode == 0 and not help_text.stderr
        assert "--link-spine SOURCE PLAN RECORD [DAG]" in help_text.stdout
        assert "--chu" in help_text.stdout and "--schedule" in help_text.stdout

    # Even a readable plan named like an option must not turn a malformed
    # command into a successful replay. An explicit separator selects files.
    for name in ("--unknown", "--core"):
        (root / name).write_text("NO-NAT-1 16\nv\nk 5\neq 0 1\n")
    (root / "values").write_text("$values 5\n")
    good = call("--", "--unknown", "values")
    assert good.returncode == 0 and good.stdout.strip() == "accept B=16" and not good.stderr
    for args in [(), ("--",), ("--help", "values"), ("--unknown", "values"),
                 ("--core", "values", "./--unknown", "values"),
                 ("./--unknown", "values", "--core", "values"),
                 ("--schedule", "absent", "--bad"), ("--schedule", "--recursive"),
                 ("--rule-tree", "absent", "red", "extra"),
                 ("--link-spine", "absent", "plan", "record", "dag", "extra"),
                 ("--link-signed", "8", "absent", "plan", "record", "graph", "extra")]:
        p = call(*args)
        assert p.returncode == 2 and not p.stdout and p.stderr, (args, p)

    (root / "invalid").write_bytes(b"\xff")
    for path in ("", "absent", "invalid"):
        for args in [("--chu", path), ("--rule-tree", path, "red"),
                     ("./--unknown", "values", "./--unknown", path)]:
            p = call(*args)
            assert p.returncode == 1 and not p.stdout and p.stderr, (args, p)
            assert "uncaught exception" not in p.stderr, p


def trial(plan, record, accept, bound=None):
    p, r = (root / f"{len(verdicts)}.{ext}" for ext in ("air", "values"))
    p.write_text(plan)
    r.write_text(record)
    files.extend([p, r])
    result = subprocess.run([replay, p, r], capture_output=True, timeout=10)
    assert result.returncode == (0 if accept else 1), (plan, record, result.stderr)
    if not accept:
        assert not result.stdout
        verdicts.append("reject")
    else:
        assert bound is not None
        budget = subprocess.check_output([replay, "--bounds", p], text=True, timeout=10)
        assert f" B={bound} " in budget, budget
        verdicts.append(f"accept B={bound}")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    check_cli(root)
    matrix=root/"cases"
    def covered(text, expected):
        matrix.write_text(text)
        got=subprocess.run([lean,"--coverage",matrix],text=True,capture_output=True,timeout=10)
        assert got.returncode==(0 if expected else 1),(text,got)
        assert got.stdout==(f"accept coverage {expected} cases\n" if expected else ""),got
    def check_outputs(text, count):
        matrix.write_text(text)
        got=subprocess.run([lean,"--output-coverage",matrix],text=True,capture_output=True,timeout=10)
        assert got.returncode==(1 if count is None else 0),(text,got)
        assert got.stdout==("" if count is None else f"accept output coverage {count} calls\n"),got
    for name in ["stlc","linear-stlc"]:
        path=examples/(name+".no")
        text=subprocess.check_output([no,"--coverage","pres",path],text=True,timeout=10)
        covered(text,9)
        outputs=subprocess.check_output([no,"--output-coverage","pres",path],text=True,timeout=10)
        check_outputs(outputs,3)
        check_outputs(outputs.replace("NO-OUTPUT-1 3","NO-OUTPUT-1 1"),None)
        check_outputs(outputs.replace("rule v0 v1","rule v1 v1",1),None)
        check_outputs(outputs.split("end\n")[0],None)
        header,inputs,*lines=text.splitlines()
        assert header=="NO-COVER-1 2 3" and inputs=="inputs v0 v1 v2 v3 v4"
        assert sum(line.startswith("choice ") for line in lines)==6
        covered(text+"junk\n",False)
        covered(text.replace("axis 3","axis 2",1),False)
        covered(text.replace(" v0"," v5000",1),False)
        for i,line in enumerate(lines):
            if line.startswith("rule "):
                # Adjust the count too, so this is a legal but incomplete signature.
                covered("\n".join(["NO-COVER-1 2 2",inputs,*lines[:i],*lines[i+1:]]),False)
        altered=root/"missing.no"
        # Regenerate from the changed declarations, keeping the frozen
        # signature but omitting the frontend's own coverage request.
        sig=path.read_text().split("%covers")[0]
        for part in ["Lit","Lam","App"]:
            missing=re.sub(r"^pres"+part+r" : .*\n(?:[ \t]+.*\n)*","",sig,flags=re.M)
            altered.write_text(missing)
            covered(subprocess.check_output([no,"--coverage","pres",altered],text=True),False)
    # The two fields of pair are independent, even though a single
    # diagonal pattern could match by identifying case variables.
    colors=root/"color.no"
    for pattern,expected in [("pair X Y",3),("pair X X",False)]:
        colors.write_text("color : type\nr : color\nb : color\npair : color -> color -> color\n"
            "p : color -> type\n%mode p +C\n%worlds () (p _)\nred : p r\nblue : p b\n"
            f"step : p ({pattern})\n%freeze color p")
        covered(subprocess.check_output([no,"--coverage","p",colors],text=True),expected)
    # Same input matrix and descent order. A fixed constructor or
    # a known parameter is too specific to receive an arbitrary result.
    for out,ok in [("X",None),("red",None),("Y",1)]:
        colors.write_text("color : type\nred : color\nblue : color\ns : color -> color\n"
            "r : color -> color -> type\n%mode r +M -V\na : r red red\nb : r blue blue\n"
            f"step : r X {out} -> r (s X) {out}\n%worlds () (r _ _)\n"
            "%terminates M (r M _)\n%freeze r color\n%covers r +M -V")
        covered(subprocess.check_output([no,"--coverage","r",colors],text=True),3)
        check_outputs(subprocess.check_output([no,"--output-coverage","r",colors],text=True),ok)
    print("Coverage: input matrices, output constraints, missing clauses and framing controls")
    grid_path = root/"grid"
    clue_path = root/"clues"
    actual_clues = (examples/"sudoku.clues").read_text()
    formal=examples.parent/"formal"
    # Compare every atom and the left-associated spine against the
    # actual source, including digit positions and comparison order.
    signature=(examples/"list-sudoku.no").read_text()
    params,body=signature.split("perm9 :",1)[1].split("=",1)[1].split("=>",1)
    assert params.split()==list("abcdefghi")
    atoms=[" ".join(s.split()) for s in body.split("\npermutation :",1)[0].split("&")]
    assert len(atoms)==54
    expected=atoms[0]
    for atom in atoms[1:]:
        expected=f"({expected} & {atom})"
    generated=subprocess.check_output(["lake","env","lean","-DwarningAsError=true","--run",
        "Perm9Source.lean"],cwd=formal,text=True,timeout=30)
    assert generated.strip()==expected,generated
    # Compare to kernel conversion too. Distinct neutral input variables
    # keep every leaf visible to the comparison.
    comparison=root/"perm.no"
    comparison.write_text(signature.split("%query sudoku",1)[0]+
        "same : (0 a b c d e f g h i : nat) -> perm9 a b c d e f g h i -o "+
        generated.strip()+" = a b c d e f g h i p => p\n")
    subprocess.run([no,comparison],check=True,stdout=subprocess.DEVNULL,timeout=10)
    assert "".join(re.findall(r"[0-9_]",signature.split("%query sudoku",1)[1])).replace("_","0")==(
        "".join(actual_clues.split()))
    def sudoku(clues, grid, valid):
        grid_path.write_text(grid)
        clue_path.write_text(clues)
        result=subprocess.run([lean,"--sudoku",clue_path,grid_path],capture_output=True,
                              text=True,timeout=10)
        assert result.returncode==(0 if valid else 1), (grid[:100],result)
        assert result.stdout==("accept grid\n" if valid else ""),result
        board=subprocess.run([lean,"--board",clue_path,grid_path],capture_output=True,
                             text=True,timeout=10)
        assert board.returncode==(0 if valid else 1),board
        if not valid:
            assert not board.stdout
            return
        assert board.stdout.count("(perm9_intro decide)")==27 and "{" not in board.stdout
        proof=root/"board.proof"
        proof.write_text(board.stdout)
        original=examples/"list-sudoku.no"
        if clues!=actual_clues:
            original=root/"blank.no"
            original.write_text(signature.split("%query sudoku")[0]+"%query sudoku "+
                re.sub(r"[1-9]", "_", signature.split("%query sudoku")[1]))
        subprocess.run([no,"--verify-proof",proof,original],check=True,timeout=10,
                       stdout=subprocess.DEVNULL)
    for example in ["sudoku","vector-sudoku","list-sudoku"]:
        grid=subprocess.check_output([no,examples/(example+".no")],text=True,timeout=10)
        sudoku(actual_clues,grid,True)
        sudoku("1"+actual_clues[1:],grid,False)
        sudoku(actual_clues,grid.replace("9","8",1),False)
        sudoku(actual_clues,grid+grid,False)
    blanks="0"*81
    # A Latin square satisfies row and column constraints but violates the boxes.
    latin="puzzle "+" ".join(str((i+j)%9+1) for i in range(9) for j in range(9))
    sudoku(blanks,latin,False)
    regular="puzzle "+" ".join(str((3*i+i//3+j)%9+1) for i in range(9) for j in range(9))
    sudoku(blanks,regular,True)
    sudoku(blanks[:-1],regular,False)
    print("Sudoku: 54 LF atoms, compact proof replay, three renderings and negative controls")

    source = examples / "pythagoras.no"
    plans=[]
    for bits in range(16, 513, 16):
        plan = subprocess.check_output([no, "--air", str(bits), source], text=True)
        witness = subprocess.check_output([no, "--air-witness", str(bits), source], text=True)
        other = "$values 15 20 625 225 400 625\n"
        trial(plan, witness + other + other, True, 2*bits)
        plans.append(files[-2])
        if bits not in (16, 64, 256, 512):
            continue
        for pos in range(1, len(witness.split())):
            cells = witness.split()
            cells[pos] = str(int(cells[pos]) + 1)
            trial(plan, other + " ".join(cells) + "\n", False)
        trial(plan.replace("k 25\n", "k 26\n"), witness, False)
        trial(plan.replace("lt 0 1", "lt 1 0"), witness, False)
        trial(plan, witness + "$values 0\n", False)

    subprocess.run(["lake", "build", "Judgment"], cwd=formal, check=True,
                   stdout=subprocess.DEVNULL)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "TrianglePlans.lean", *plans], cwd=formal, check=True, timeout=60)

    # The standalone Lean checker reads the original LF predicate, not
    # just the plan. Replay its reconstructed answer in the production kernel.
    source_case = root / "relation.no"
    plan_case = root / "query.air"
    inputs_case = root / "query.values"
    cert_case = root / "answer.proof"
    links = 0
    def link(text, ir, witness, expected):
        global links
        source_case.write_text(text)
        plan_case.write_text(ir)
        inputs_case.write_text(witness)
        result = subprocess.run([lean, "--relation", source_case, plan_case, inputs_case],
                                text=True, capture_output=True, timeout=10)
        if expected is None:
            assert result.returncode==1 and not result.stdout, (text,ir,witness,result)
        else:
            assert result.returncode==0 and result.stdout==expected+"\n", (text,ir,witness,result)
            cert_case.write_text(result.stdout)
            subprocess.run([no,"--verify-proof",cert_case,source_case],check=True,
                           capture_output=True, timeout=10)
        links += 1

    core_graph = root/"ground.core"
    ground_source = root/"ground.no"
    graph_links=0
    def ground(text, answer):
        ground_source.write_text(text.split("%query")[0]+f"\nsolved : {answer} = decide\n")
        graph=subprocess.check_output([no,"--core","solved",ground_source],text=True,timeout=10)
        core_graph.write_text(graph)
        subprocess.run([lean,"--core",core_graph],check=True,stdout=subprocess.DEVNULL,timeout=10)
        return graph
    def compare_graph(graph, text, plan, record, good):
        global graph_links
        core_graph.write_text(graph)
        source_case.write_text(text)
        plan_case.write_text(plan)
        inputs_case.write_text(record)
        got=subprocess.run([lean,"--link-relation",core_graph,source_case,plan_case,inputs_case],
                           capture_output=True,text=True,timeout=10)
        assert got.returncode==(0 if good else 1),(graph,text,plan,record,got)
        assert got.stdout==("accept linked relation\n" if good else ""),got
        graph_links+=1

    original = source.read_text()
    first=ground(original,"triple 7 24 25")
    second=ground(original,"triple 15 20 25")
    assert "add\n" in first and "mul\n" in first
    for p in plans:
        plan = p.read_text()
        link(original,plan,"$values 7 24 625 49 576 625\n","%check decide : (triple 7 24 25)")
        link(original,plan,"$values 15 20 625 225 400 625\n","%check decide : (triple 15 20 25)")
        compare_graph(first,original,plan,"$values 7 24 625 49 576 625\n",True)
        compare_graph(second,original,plan,other,True)
    witness="$values 7 24 625 49 576 625\n"
    compare_graph(first,original,plan,other,False)
    compare_graph(second,original,plan,witness,False)
    compare_graph(first,original,plan,witness.replace(" 576 "," 575 "),False)
    compare_graph(first,original,plan,witness+other,False)
    for variant in [original.replace("mul a a","add 48 1"),
                    original.replace("add (mul a a) (mul b b)", "add (mul b b) (mul a a)")]:
        # Same comparison after evaluation, different LF expression DAG.
        altered=ground(variant,"triple 7 24 25")
        compare_graph(altered,original,plan,witness,False)
    # All these mutated plans still admit this assignment when checked
    # in isolation. They do not prove the requested relation.
    for wrong in [plan.replace("lt 0 1", "le 0 1"),
                  plan.replace("eq 8 5", "eq 8 8"),
                  plan.replace("k 24\n","k 26\n"),
                  plan.replace("mul 0 0 6\n","")]:
        assert wrong != plan
        trial(wrong,witness,True,1024)
        link(original,wrong,witness,None)
        compare_graph(first,original,wrong,witness,False)
    for wrong in [original.replace("lt a b", "lt b a"),
                  original.replace("_ _ 25", "_ _ 26"),
                  original.replace("mul b b", "mul a b"),
                  original.replace("_ _ 25","N N 25"),
                  original.replace("_ _ 25","?n ?n 25"),
                  original.replace("_ _ 25","x x 25"),
                  original+"bogus : void"]:
        assert wrong != original
        link(wrong,plan,witness,None)
    link(original,plan,witness.replace(" 576 "," 575 "),None)
    link(original,plan,witness+witness,None)
    for text, answer in [
        ("same : nat -> nat -> type = x y => not (ne (add (mul x x) (mul x x)) y)\n%query same 6 _",
         "same 6 72"),
        ("same : nat -> nat -> type = x y => not (ne x 3) & not (ne y x)\n%query same X X",
         "same 3 3"),
        ("pick : nat -> type = x => not (lt x 8) & lt x 10 & ne x 8\n%query pick _",
         "pick 9"),
        ("wide : nat -> nat -> type = x y => not (ne (add x 1) y)\n%query wide "+str(2**320)+" _",
         f"wide {2**320} {2**320+1}")]:
        source_case.write_text(text)
        ir=subprocess.check_output([no,"--air","512",source_case],text=True)
        witness=subprocess.check_output([no,"--air-witness","512",source_case],text=True)
        link(text,ir,witness,f"%check decide : ({answer})")
        compare_graph(ground(text,answer),text,ir,witness,True)
    # Some product terms can vanish. The full opening must link to
    # the same first LF answer, even with more terms than the total.
    for total in (0, 2, 600):
        text = ("dot : " + "nat -> "*7 + "type = a b c d e f n => "
                "not (ne (add (mul a b) (add (mul c d) (mul e f))) n)\n"
                f"%query dot A B C D E F {total}")
        source_case.write_text(text)
        answer = subprocess.check_output([no, source_case], text=True, timeout=10).strip()
        ir = subprocess.check_output([no, "--air", "16", source_case], text=True, timeout=10)
        witness = subprocess.check_output([no, "--air-witness", "16", source_case], text=True, timeout=10)
        link(text, ir, witness, f"%check decide : ({answer})")
        compare_graph(ground(text, answer), text, ir, witness, True)
    # A tentative assignment may solve the LF goal while a hidden
    # wire overflows. The 16-bit writer must leave the other split live.
    text = ("fit : nat -> nat -> nat -> nat -> type = a b x y => "
            "lt a 2 & lt b 2 & not (ne (add a b) 1) & ne (add b 65535) 0 "
            "& not (ne (mul x y) 0)\n%query fit A B X Y")
    source_case.write_text(text)
    ir = subprocess.check_output([no, "--air", "16", source_case], text=True, timeout=10)
    witness = subprocess.check_output([no, "--air-witness", "16", source_case], text=True, timeout=10)
    _, a, b, x, y, *_ = witness.split()
    assert (a, b) == ("1", "0") and int(x)*int(y) == 0
    link(text, ir, witness, f"%check decide : (fit 1 0 {x} {y})")
    print(f"Arithmetic link: {graph_links} graph, query, allocation and record checks")
    print(f"Source: {links} LF, plan and record checks, accepted answers replayed")

    for bits in range(16, 513, 16):
        bound = 1 << bits
        prefix = f"NO-NAT-1 {bits}\nv\nv\nv\n"
        a, b = (rng.getrandbits(bits//2) for _ in range(2))
        for op, z, exponent in [("add", a+b, bits+1), ("mul", a*b, bits*2)]:
            plan = prefix + f"{op} 0 1 2\n"
            trial(plan, f"$values {a} {b} {z}\n", True, exponent)
            trial(plan, f"$values {a} {b} {z^1}\n", False)
            # Reject low limbs of an overflowing result even if all inputs fit.
            bad = 2*(bound-1) if op == "mul" else bound+1
            trial(plan, f"$values {bound-1} 2 {bad%bound}\n", False)
        plan = prefix + "le 0 1\nlt 0 2\nne 1 2\n"
        trial(plan, f"$values 0 0 {bound-1}\n", True, 0)
        trial(plan, f"$values 0 0 {bound}\n", False)
        trial(plan, "$values 0 1 1\n", False)
        trial(prefix + "eq 0 1\n", "$values 004 4 0\n", True, bits)

    valid = "NO-NAT-1 16\nv\nk 5\neq 0 1\n"
    for bad in ["", "$values\n", "$values 5 5\n", "$values -5\n", "$values 5\n\n"]:
        trial(valid, bad, False)
    for bad in [valid.replace("16", "15"), valid.replace("k 5", "k 65536"),
                valid.replace("eq 0 1", "eq 0 2"), valid.replace("eq 0 1", "eq 0"),
                "NO-NAT-1 16\nv\neq 0 1\nk 5\n", "NO-NAT-1 16\nv\n"]:
        trial(bad, "$values 5\n", False)

    result = subprocess.run([lean, *files], capture_output=True, text=True, timeout=30)
    assert result.returncode == 1, (result.returncode, result.stderr)
    for i, (want, got) in enumerate(zip(verdicts, result.stdout.splitlines(), strict=True)):
        assert got == want, (i, want, got, files[i*2].read_text(), files[i*2+1].read_text())
    ok = verdicts.index("accept B=32")
    one = subprocess.check_output([lean, *files[2*ok:2*ok+2]], text=True)
    assert one.strip() == verdicts[ok]

print(f"Record: Lean and Rust agree on {len(verdicts)} plan and record pairs, "
      f"{verdicts.count('reject')} rejections across all 32 widths")
