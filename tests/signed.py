"""Recover a signed LF judgment from the same opening the proof verifier reads."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/signed.py NO NO_REPLAY NO_LEAN NO_CHECK")
no, replay, lean, check = (Path(arg).resolve() for arg in sys.argv[1:])
example = Path(__file__).resolve().parents[1] / "examples" / "signed.no"


def run(*args, reject=False):
    p = subprocess.run(args, capture_output=True, text=True, timeout=30)
    if reject:
        assert p.returncode == (2 if args[0] in (no, check) else 1) and not p.stdout, p
    else:
        assert p.returncode == 0, p
    return p.stdout


def values(source, bits, answer, reject=False):
    candidate.write_text("$values " + " ".join(map(str, answer)) + "\n")
    return run(lean, "--signed-values", bits, source, candidate, reject=reject)


def prove(folder, source, bits, name, answer):
    folder.mkdir()
    plan, full, boundary, nonce, proof, cert = (
        folder / file for file in ("plan", "full", "boundary", "nonce", "proof", "cert"))
    plan.write_text(run(lean, "--signed-plan", bits, source))
    full.write_text(values(source, bits, answer))
    boundary.write_text(run(replay, "--boundary", plan, full))
    root = run(replay, "--commit", plan, boundary, nonce).strip()
    statement = run(replay, "--prove-fri", root, plan, full, nonce, proof).strip()
    for record in full, boundary:
        run(replay, "--verify-projection", root, plan, record, nonce, statement, proof)
        claim = run(lean, "--link-signed", bits, source, plan, record)
        assert claim.strip() == f"%check decide : ({name} {' '.join(map(str, answer))}).", claim
        cert.write_text(claim)
        for verifier in no, check:
            run(verifier, "--verify-proof", cert, source)
    return plan, boundary, (root, full, nonce, statement, proof)


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    candidate, source = work / "answer", work / "case.no"
    # The public inputs fix a center and scale factor. Either side of
    # zero is admissible, but only the selected record opens a given root.
    name, *args = run(no, example).split()
    chosen = tuple(int(s.strip("()")) for s in args)
    assert name == "scale" and chosen in {
        (-3, x, 2, -3 + 2*(x+3)) for x in range(-5, 3) if x != -3
    }
    external = (-3, -5, 2, -7) if chosen[1] >= 0 else (-3, 2, 2, 7)
    plan, short, first = prove(work / "solver", example, "8", name, chosen)
    other, second, _ = prove(work / "external", example, "8", name, external)
    assert plan.read_bytes() == other.read_bytes()
    root, full, nonce, statement, proof = first
    run(replay, "--verify-projection", root, plan, second, nonce, statement, proof, reject=True)
    run(lean, "--link-signed", "16", example, plan, short, reject=True)
    source.write_text(example.read_text().replace("(-3)", "(-4)"))
    run(lean, "--link-signed", "8", source, plan, short, reject=True)
    for bad in [(-3, -5, 2, 7), (-3, -3, 2, -3), (-3, -5, 1, -5),
                (-3, -6, 2, -9), (-3, -5, 2), (-3, -5, 2, -7, 0)]:
        values(example, "8", bad, reject=True)

    # A changed scratch value must fail the exact source link on its own.
    fields = full.read_text().split()
    fields[-1] = str(int(fields[-1]) ^ 1)
    full.write_text(" ".join(fields) + "\n")
    run(lean, "--link-signed", "8", example, plan, full, reject=True)

    product = "times : int -> int -> int -> type = x y z => not (ne (mul x y) z).\n"
    source.write_text(product + "%query times _ _ _.\n")
    for width in (8, 256):
        bits = str(width)
        b = 1 << (width - 1)
        prove(work / bits, source, bits, "times", (-b, 1, -b))
        values(source, bits, (-b + 1, -1, b - 1))
        values(source, bits, (b - 1, 1, b - 1))
        for bad in [(-b, -1, b), (-b, -1, -b), (-b - 1, 0, 0), (b, 0, 0)]:
            values(source, bits, bad, reject=True)

    source.write_text(product + "%query times A A _.\n")
    values(source, "8", (-7, -7, 49))
    values(source, "8", (7, -7, -49), reject=True)
    # The two additions share an address after identifying X. Both
    # wrong-coordinate tuples satisfy the formula in isolation.
    source.write_text("square : int -> int -> nat -> int -> type = x y n z => "
                      "not (lt x y) & lt (add x n) z & ne (add y n) z & "
                      "not (ne (mul (add x n) (add y n)) z). %query square X X 1 _.")
    prove(work / "shared", source, "8", "square", (2, 2, 1, 9))
    for bad in [(3, 2, 1, 12), (2, 2, 2, 16), (2, 2, 1, 8), (2, 2, 1, 9, 0)]:
        values(source, "8", bad, reject=True)

    source.write_text("same : nat -> int -> type = n i => not (ne (of_nat n) i). %query same _ _.\n")
    values(source, "8", (0, 0))
    values(source, "8", (-1, -1), reject=True)
    # An equal numerical value alone cannot identify different LF types.
    source.write_text(source.read_text().replace("same _ _", "same X X"))
    run(lean, "--signed-plan", "8", source, reject=True)
    source.write_text("bad : int -> type = x => ne (of_nat x) 0. %query bad 1.\n")
    run(lean, "--signed-plan", "8", source, reject=True)
    # The result fits but an intermediate does not.
    source.write_text("cancel : int -> type = x => not (ne (sub (add x 1) 1) x). %query cancel _.\n")
    values(source, "8", (126,))
    values(source, "8", (127,), reject=True)
    values(source, "16", (127,))
    for bits in ("0", "9", "264"):
        run(lean, "--signed-plan", bits, source, reject=True)

    # Both completions agree on a visible x. The first multiplies by
    # two before cancellation. The second has only a unit factor.
    source.write_text("times : nat -> nat -> type = x y => lt x 2 & lt y 2 & "
                      "not (ne (sub (mul (sub 2 y) 64) (mul (sub 2 y) 64)) 0). "
                      "%query times _ _.")
    for x in (0, 1):
        for y in (0, 1):
            values(source, "8", (x, y), reject=(y == 0))
            values(source, "16", (x, y))
    # An unused argument still crosses the signed boundary and must fit.
    source.write_text("extra : nat -> int -> type = n i => lt n 3. %query extra 0 (-129).")
    run(lean, "--signed-plan", "8", source, reject=True)
    values(source, "16", (0, -129))

print("Signed arithmetic: both endpoints, aliases, widening, overflow, full and compact proofs")
