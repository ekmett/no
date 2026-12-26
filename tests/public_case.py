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
    specialize("2=5", new, values, projected)
    assert projected.read_text().split() == ["$values", "7"]
    specialize("3=7", new, reject=True)
    run(cli, "--prove-gold", "plain", new, projected, proof)
    run(gold, "verify", "plain", new, proof)
    verify("2=5")
    verify("1=5")
    for bad in (None, "1=6", "2=5 3=7"):
        verify(bad, reject=True)
    original = source.read_text()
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
    specialize("2=4", new, values, projected)
    assert projected.read_text().split() == ["$values", "2"]
    assert gates() == ["mul"]
    run(lean, new, projected)
    projected.write_text("$values 3\n")
    run(lean, "--ring-values", new, projected, reject=True)
    new.unlink()
    projected.unlink()

    # Disclose the square and a negative argument. Neither pin selects the
    # sign of the hidden operand. Both rows specialize to the same plan.
    kind = ["signed", "8"]
    reader = ["--verify-gold-signed", "padded", "8"]
    source.write_text("digit : int -> int -> type = d y => lt 0 d & lt d 10 & lt y d\n"
                      "%query digit (X*X) Y\n")
    plan.write_text(run(lean, "--signed-air", "8", source))
    proof.unlink()
    pins = "2=-3 1=4"
    for bad in ("2=-0", "2=-129", "2=128", "3=-2"):
        specialize(bad, new, reject=True)
    specialize(pins, reject=True)
    specialize(pins, new)
    assert "mul" in gates() and "lt" not in gates()
    answer, check = work / "answer", work / "check"
    for x in (2, -2):
        answer.write_text(f"$values 4 -3 {x}\n")
        values.write_text(run(lean, "--signed-air-values", "8", source, answer))
        record = work / f"record{x}"
        specialize(pins, check, values, record)
        assert check.read_bytes() == new.read_bytes()
        check.unlink()
    assert (work / "record2").read_bytes() != (work / "record-2").read_bytes()
    run(lean, new, work / "record2", new, work / "record-2")
    specialize("1=4 2=3", check, values, projected, reject=True)
    assert not check.exists() and not projected.exists()
    run(gold, "prove", "padded", new, work / "record-2", proof)
    verify("1=4 2=-3")
    for bad in (None, "1=4", "1=9 2=-3", "1=4 2=3"):
        verify(bad, reject=True)
    reader = ["--verify-gold-signed", "padded", "16"]
    verify(pins, reject=True)

    source.write_text("ord : int -> int -> type = x y => lt x y\n%query ord _ _\n")
    plan.write_text(run(lean, "--signed-air", "8", source))
    assert "exact" in specialize("1=-1 2=2")
    specialize("1=-1 2=-1", reject=True)

print("Public natural and signed cases checked with fresh plain and padded proofs")
