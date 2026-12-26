"""Exercise public cases through both Goldilocks producers and the compiled Lean reader."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("usage: public_case.py NO NO_LEAN NO_GOLD NO_LEAN_PROJECTION")
no, lean, gold, cli = (Path(arg).resolve() for arg in sys.argv[1:])


def run(*args, reject=False, cwd=None):
    p = subprocess.run(args, cwd=cwd, stdin=subprocess.DEVNULL, env={"PATH": ""},
                       capture_output=True, text=True, timeout=120)
    if reject:
        assert p.returncode == 1 and not p.stdout, p
    else:
        assert p.returncode == 0 and not p.stderr, p
    if args[0] == cli:
        assert not any(word in p.stdout + p.stderr for word in ("%check", "%inputs", "$values")), p
    return p.stdout


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    public = work / "public"
    public.mkdir()
    source, plan, case, proof = (public / f for f in ("source", "plan", "case", "proof"))
    new, values, projected = (work / f for f in ("new", "values", "projected"))

    def publish(expected):
        output = run(cli, "--publish", *kind, source, plan, values, reject=expected is None)
        if expected is not None:
            assert output == expected + "\n", output
            return output.rstrip("\n")

    def issue(expected, mode="plain"):
        # The only new file is the proof. Never print a case on failure,
        # including when a valid assignment targets an occupied path.
        def snapshot():
            return {p: p.read_bytes() if p.is_file() else None for p in work.rglob("*")}

        before = snapshot()
        line = run(cli, "--prove-gold-public", mode, *kind, source, plan, values, proof,
                   cwd=public, reject=expected is None)
        after = snapshot()
        if expected is not None:
            assert line == expected + "\n", line
            assert proof not in before and after.pop(proof)
            if os.name == "posix":
                assert proof.stat().st_mode & 0o777 == 0o600
        assert before == after
        return line.rstrip("\n")

    def specialize(pins, *outputs, reject=False):
        case.write_text(pins + "\n")
        return run(cli, "--specialize", *kind, source, plan, case, *outputs, reject=reject)

    def gates():
        # Inspect the residual operations without naming any wire indices.
        operations = (row.split()[0] for row in new.read_text().splitlines()[1:])
        return [op for op in operations if op not in ("v", "k")]

    def verify(pins, *, reject=False):
        assert sorted(p.name for p in public.iterdir()) == ["case", "plan", "proof", "source"]
        args = []
        if pins is not None:
            case.write_text(pins + "\n")
            args = ["--public", "case"]
        status = run(cli, *reader, "source", "plan", *args, "proof", cwd=public, reject=reject)
        if not reject:
            assert "public inputs" in status, status

    # X has two displayed positions but one cell. The remaining input is Z.
    kind = ["natural"]
    reader = ["--verify-gold-relation", "plain"]
    source.write_text("pair : nat -> nat -> nat -> type = x y z => lt x z & lt y z\n"
                      "%query pair X X Z\n")
    plan.write_text(run(no, "--air", "16", source))
    values.write_text("$values 5 7\n")
    for bad in ("", "0=5", "4=5", "1=65536", "1=-1", "1=5 1=5", "1=5 2=5", "1=5 2=6",
                "1=5\n3=7", "2=5".ljust(256 * 1024)):
        specialize(bad, new, reject=True)
    specialize("2=6", new, values, projected, reject=True)
    specialize("2=5", new, values, str(work) + "/./new", reject=True)
    specialize("2=5", new, values, values, reject=True)
    assert values.read_text() == "$values 5 7\n"
    if os.name == "posix":
        projected.symlink_to("absent")
        specialize("2=5", new, values, projected, reject=True)
        assert projected.is_symlink() and not projected.exists()
        projected.unlink()
    assert not new.exists() and not projected.exists()
    # Mark the second occurrence only. The other alias identifies the
    # same wire, but claims about it do not match this source declaration.
    original = source.read_text()
    publish(None)  # Explicit publication requires a mark.
    issue(None)
    # A valid publication can settle every equation. This is an exact
    # check, with no residual assignment for a proof.
    source.write_text(original.replace("X X Z", "public X X public Z"))
    publish("1=5 3=7")
    issue(None, "padded")
    source.write_text(original.replace("X X Z", "public X public X Z"))
    publish(None)
    source.write_text(original.replace("X X Z", "X public X Z"))
    assert run(no, "--air", "16", source) == plan.read_text()
    specialize("1=5", new, reject=True)
    values.write_text("$values 5 4\n")
    publish(None)  # Well-shaped record with a false comparison.
    issue(None)
    values.write_text("$values 5 7\n")
    pins = publish("2=5")
    specialize(pins, new, values, projected)
    assert projected.read_text().split() == ["$values", "7"]
    specialize(pins, new, reject=True)
    run(cli, "--prove-gold", "plain", new, projected, proof)
    run(gold, "verify", "plain", new, proof)
    verify(pins)
    for bad in (None, "1=5", "2=6", "2=5 3=7"):
        verify(bad, reject=True)
    # Reconstruct this same public case from a literate source.
    lit = public / "pair.lno"
    lit.write_text("Public position №2\n\\begin{code}\n" + source.read_text() + "\\end{code}\n")
    assert run(no, "--air", "16", lit) == plan.read_text()
    assert run(lean, "--relation", lit, plan, values) == run(lean, "--relation", source, plan, values)
    case.write_text(run(cli, "--publish", *kind, lit, plan, values))
    assert case.read_text().split() == [pins]
    run(cli, "--specialize", *kind, lit, plan, case, work / "residual")
    assert (work / "residual").read_bytes() == new.read_bytes()
    run(cli, *reader, lit, plan, "--public", case, proof, cwd=public)
    lit.unlink()

    # A public local that aliases y identifies the same shared cell.
    # The proof still applies, but its source now requires the local name.
    source.write_text("pair : nat -> nat -> nat -> type\npair x y z = lt x z & lt chosen z\n"
                      "  where\n    public chosen = y\n%query pair X X Z\n")
    assert run(no, "--air", "16", source) == plan.read_text()
    verify(publish("chosen=5"))
    for bad in (None, "2=5", "chosen=6", "chosen=5 1=5"):
        verify(bad, reject=True)
    source.write_text(original)
    verify("1=5")

    # Reuse the specialized proof as a valid bare proof of a literal
    # query. Marking Z alone must block bare verification of that plan.
    source.write_text(original.replace("X X Z", "5 5 Z"))
    run(cli, *reader, source, new, proof)
    source.write_text(original.replace("X X Z", "5 5 public Z"))
    run(cli, *reader, source, new, proof, reject=True)
    source.write_text("pair : nat -> nat -> nat -> type\npair x y z = lt x z & lt y chosen\n"
                      "  where\n    public chosen = z\n%query pair 5 5 Z\n")
    assert run(cli, "--publish", *kind, source, new, projected) == "chosen=7\n"
    run(cli, *reader, source, new, proof, reject=True)
    source.write_text(original.replace("X X Z", "public 5 5 Z"))
    run(cli, "--publish", *kind, source, new, projected, reject=True)
    source.write_text(original.replace("X X Z", "X Z Z"))
    verify("1=5", reject=True)
    source.write_text(original)

    # Once every cell is literal, decide the instance without accepting a proof.
    new.unlink()
    projected.unlink()
    assert "exact" in specialize("3=7 1=5")
    specialize("1=7 3=5", reject=True)
    specialize("1=5 3=7", new, reject=True)
    specialize("1=5 3=7", new, values, projected, reject=True)
    source.write_text(source.read_text().replace("X X Z", "X X 9"))
    plan.write_text(run(no, "--air", "16", source))
    specialize("3=9", new, reject=True)
    assert not new.exists() and not projected.exists()

    # The equations run backwards through the gate list. Pinning X fixes
    # Y, Z and W = 3*X + 2. Only W < T remains, and U is unconstrained.
    source.write_text("chain : nat -> nat -> nat -> nat -> nat -> nat -> type = x y z w t u =>\n"
                      "  lt w t & not (ne w (add (mul 3 z) 2)) & not (ne y z) & not (ne y x)\n"
                      "%query chain X Y Z W T U\n")
    plan.write_text(run(no, "--air", "16", source))
    specialize("1=4", new)
    assert gates() == ["lt"]
    for t, u in ((15, 0), (15, 33), (14, 33)):
        projected.write_text(f"$values {t} {u}\n")
        run(lean, "--ring-values", new, projected, reject=(t <= 14))
    new.unlink()
    projected.unlink()
    assert "exact" in specialize("1=4 5=15")
    specialize("1=4 5=15", new, reject=True)
    verify("1=4 5=15", reject=True)
    specialize("1=4 5=14", reject=True)
    # Even a partial disclosure cannot contradict a derived wire or overflow it.
    for bad in ("1=4 4=15", "1=22000"):
        specialize(bad, new, reject=True)
    assert not new.exists()

    # Disclosing X determines X*X. Disclosing the square alone must retain
    # the multiplication but can discharge the public comparison.
    source.write_text("digit : nat -> nat -> type = x d => lt d 10\n%query digit X (X*X)\n")
    plan.write_text(run(no, "--air", "16", source))
    assert "exact" in specialize("1=2")
    specialize("2=10", new, reject=True)
    values.write_text("$values 2 4\n")
    result = run(no, source)
    source.write_text(source.read_text().replace("X (X*X)", "X public (X*X)"))
    assert result.startswith("digit ") and run(no, source) == result
    assert run(no, "--air", "16", source) == plan.read_text()
    specialize(publish("2=4"), new, values, projected)
    assert projected.read_text().split() == ["$values", "2"]
    assert gates() == ["mul"]
    run(lean, new, projected)

    # Naming the same product in a where clause should give the same
    # residual and retain the original private operand.
    body = "digit : nat -> type\ndigit x = lt square 10\n  where\n    "
    end = "square = mul x x\n%query digit X\n"
    source.write_text(body + end)
    result = run(no, source)
    named, private = work / "named", work / "private"
    for mark in ("public ", "public square : nat\n    "):
        source.write_text(body + mark + end)
        assert result.startswith("digit ") and run(no, source) == result
        assert run(no, "--air", "16", source) == plan.read_text()
        published = publish("square=4")
        specialize(published, named, values, private)
        assert named.read_bytes() == new.read_bytes()
        assert private.read_bytes() == projected.read_bytes()
        named.unlink()
        private.unlink()
    proof.unlink()
    verify(issue(published))
    run(gold, "verify", "plain", new, proof)
    issue(None)
    verify("square=9", reject=True)
    for bad in ("1=2", "2=4", "square=4 square=4", "missing=4"):
        specialize(bad, named, reject=True)
    projected.write_text("$values 3\n")
    run(lean, "--ring-values", new, projected, reject=True)
    new.unlink()
    projected.unlink()

    # Positions print before names. Neither decomposition is disclosed.
    source.write_text("below : nat -> nat -> nat -> type\nbelow x y bound = lt total bound\n"
                      "  where\n    public total = add x y\n%query below X Y public B\n")
    plan.write_text(run(no, "--air", "16", source))
    for x in (1, 3):
        values.write_text(f"$values {x} {7-x} 10 7\n")
        publish("3=10 total=7")
    for incomplete in ("3=10", "total=7"):
        specialize(incomplete, new, reject=True)

    # The same publication also works without a sum in the original plan.
    source.write_text(source.read_text().replace("lt total bound", "lt x bound & lt y bound"))
    plan.write_text(run(no, "--air", "16", source))
    values.write_text("$values 3 4 10\n")
    publish("3=10 total=7")

    # The sum is private. Both decompositions give one public squared sum.
    pair = "pair : nat -> nat -> type\npair x y = lt x 10 & lt y 10\n  where\n"
    source.write_text(pair + "    public score = mul total total\n    total = add x y\n"
                      "%query pair X Y\n")
    plan.write_text(run(no, "--air", "16", source))
    specialize("score=49", new)
    assert sorted(gates()) == ["add", "lt", "lt", "mul"]
    for x in (1, 2):
        values.write_text(f"$values {x} {7-x}\n")
        pins = publish("score=49")
        row = work / f"row{x}"
        specialize(pins, named, values, row)
        assert new.read_bytes() == named.read_bytes()
        named.unlink()
        run(lean, new, row)
    assert (work / "row1").read_bytes() != (work / "row2").read_bytes()
    specialize("score=36", named, values, private, reject=True)
    values.write_text("$values 2 5 7 49\n")  # The producer supplies only the original row.
    publish(None)
    proof.unlink()
    run(gold, "prove", "plain", new, work / "row1", proof)
    verify(pins)
    verify("score=36", reject=True)
    new.unlink()
    source.write_text(source.read_text().replace("X Y", "public X public Y"))
    assert "exact" in specialize("1=2 2=5 score=49")
    specialize("1=2 2=5 score=36", reject=True)

    # A named alias of a literal can only confirm that literal.
    source.write_text(pair + "    public fixed = x\n%query pair 5 Y\n")
    plan.write_text(run(no, "--air", "16", source))
    values.write_text("$values 3\n")
    specialize("fixed=4", new, reject=True)
    specialize(publish("fixed=5"), new, values, projected)
    run(lean, new, projected)
    new.unlink()
    projected.unlink()

    # The hidden square must fit even when the final product is zero.
    source.write_text("bound : nat -> type\nbound x = lt 0 x\n  where\n"
                      "    public result = mul 0 (mul x x)\n%query bound X\n")
    plan.write_text(run(no, "--air", "16", source))
    values.write_text("$values 255\n")
    publish("result=0")
    values.write_text("$values 256\n")
    run(lean, plan, values)
    publish(None)
    specialize("result=0", new, values, projected, reject=True)
    assert not new.exists() and not projected.exists()

    # Disclose the square and a negative argument. Neither pin selects the
    # sign of the hidden operand. Both rows specialize to the same plan.
    kind = ["signed", "8"]
    reader = ["--verify-gold-signed", "plain", "8"]
    source.write_text("digit : int -> int -> type = d y => lt 0 d & lt d 10 & lt y d & lt (-4) y\n"
                      "%query digit (X*X) Y\n")
    plan.write_text(run(lean, "--signed-air", "8", source))
    proof.unlink()
    pins = "2=-3 1=4"
    for bad in ("2=-0", "2=-129", "2=128", "3=-2"):
        specialize(bad, new, reject=True)
    specialize(pins, reject=True)
    specialize(pins, new)
    assert "mul" in gates() and "lt" not in gates()
    # Neither the sign of X nor the value of Y belongs in a one-mark
    # publication. Marking Y as well must print its signed value.
    result = run(no, source)
    square = source.read_text().replace("digit (X*X)", "digit public (X*X)")
    source.write_text(square)
    assert result.startswith("digit ") and run(no, source) == result
    assert run(lean, "--signed-air", "8", source) == plan.read_text()
    answer, check = work / "answer", work / "check"
    specialize("1=4 2=-3", check, reject=True)
    for y, x in ((3, -2), (-3, 2), (-3, -2)):
        source.write_text(square)
        answer.write_text(f"$values 4 {y} {x}\n")
        values.write_text(run(lean, "--signed-air-values", "8", source, answer))
        publish("1=4")
        if y == 3:
            continue
        source.write_text(square.replace("(X*X) Y", "(X*X) public Y"))
        pins = publish("1=4 2=-3")
        record = work / f"record{x}"
        specialize(pins, check, values, record)
        assert check.read_bytes() == new.read_bytes()
        check.unlink()
    assert (work / "record2").read_bytes() != (work / "record-2").read_bytes()
    run(lean, new, work / "record2", new, work / "record-2")
    specialize("1=4 2=3", check, values, projected, reject=True)
    assert not check.exists() and not projected.exists()
    verify(issue(pins))
    proof.unlink()
    values.write_text(values.read_text().rstrip() + " 0\n")
    publish(None)
    issue(None)
    reader = ["--verify-gold-signed", "padded", "8"]
    run(gold, "prove", "padded", new, work / "record-2", proof)
    verify(pins)
    for bad in (None, "1=4", "1=9 2=-3", "1=4 2=3"):
        verify(bad, reject=True)
    reader = ["--verify-gold-signed", "padded", "16"]
    verify(pins, reject=True)

    source.write_text("ord : int -> int -> type = x y => lt x y\n%query ord _ _\n")
    plan.write_text(run(lean, "--signed-air", "8", source))
    assert "exact" in specialize("1=-1 2=2")
    specialize("1=-1 2=-1", reject=True)

    # Both the original and specialized products need padded lowering.
    # The negative endpoint is representable, but negating it overflows.
    kind = ["signed", "128"]
    reader = ["--verify-gold-signed", "padded", "128"]
    product = ("product : int -> int -> int -> type = x y z => not (ne (mul x y) z)\n"
               "%query product X Y Z\n")
    source.write_text(product)
    plan.write_text(run(lean, "--signed-air", "128", source))
    minimum = -(2**127)
    answer.write_text(f"$values {minimum} -1 {minimum}\n")
    run(lean, "--signed-air-values", "128", source, answer, reject=True)
    answer.write_text(f"$values {-2**63} {2**64} {minimum}\n")
    values.write_text(run(lean, "--signed-air-values", "128", source, answer))
    proof.unlink()
    run(gold, "prove", "padded", plan, values, proof)
    assert "bounded source query" in run(cli, *reader, source, plan, proof, cwd=public)

    source.write_text(product.replace("X Y Z", "X Y public Z"))
    verify(None, reject=True)
    pins = publish(f"3={minimum}")
    proof.unlink()
    new.unlink()
    specialize(pins, new, values, projected)
    run(gold, "prove", "padded", new, projected, proof)
    verify(pins)
    verify(None, reject=True)
    verify(f"3={minimum + 1}", reject=True)

print("Public natural and signed cases checked with fresh plain and padded proofs")
