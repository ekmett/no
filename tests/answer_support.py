"""Compare checked scalar draws with the whole bounded source denotation."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 4:
    raise SystemExit("Usage: python3 tests/answer_support.py NO NO_CHECK NO_LEAN")
no, check, lean = (Path(arg).resolve() for arg in sys.argv[1:])
triangle = Path(__file__).resolve().parents[1] / "examples" / "pythagoras.no"


def run(*args, reject=False):
    result = subprocess.run(args, text=True, capture_output=True, timeout=15)
    if reject:
        assert result.returncode == 1 and not result.stdout, result
    else:
        assert result.returncode == 0, result
    return result.stdout.splitlines()


with tempfile.TemporaryDirectory() as tmp:
    src, draws, proof = (Path(tmp) / name for name in ("source.no", "draws.no", "cert"))

    def compare(source):
        draws.write_text(source.read_text().replace("%query ", "%query all "))
        keys = run(lean, "--answer-support", draws)
        assert sorted(run(no, "--draw-answers", draws)) == sorted(keys)
        for key in keys:
            if key != "no_answer":
                proof.write_text(f"%check decide : ({key}).\n")
                run(check, "--verify-proof", proof, source)
        return keys

    assert len(compare(triangle)) == 2
    assert run(lean, "--answer-support", triangle) == run(lean, "--answer-support", draws)
    run(lean, "--signed-plan", "16", draws, reject=True)
    base = 1 << 270
    src.write_text(f"p : nat -> type = x => not (lt x {base}) & not (lt {base+1} x). "
                   "%query p _.")
    assert sorted(compare(src)) == [f"p {base}", f"p {base+1}"]
    src.write_text("p : int -> type = x => lt 1 x & lt x 2. %query p _.")
    assert compare(src) == ["no_answer"]

    # The transparent version exposes t, the opaque one hides it. Multiple
    # t values project to one key. An extra rule duplicates one such key.
    guards = ("lt -4 x & lt x 4 & lt n 4 & lt -3 t & lt t 3 & "
              "ne x c & lt (add x (mul t t)) n")
    src.write_text("walk : int -> int -> nat -> int -> int -> type = x y n c t => "
                   + guards + ". %query walk X X _ (-1) _.")
    rows = compare(src)
    expected = {row.rsplit(" ", 1)[0] for row in rows}
    assert len(rows) == 42 and len(expected) == 14
    draws.write_text("walk : int -> int -> nat -> int -> type. one = 1. same : walk 0 0 one (-1). "
                     "step : pi (0 x : int) (0 n : nat) (0 c : int) (0 t : int). "
                     + guards.replace(" & ", " -> ") + " -> walk x x n c. "
                     "%query all walk X X _ (-1).")
    for options in (["--weight", "same=9"], ["--weight", "step=3", "--cold", "--adaptive"]):
        assert sorted(run(no, "--draw-answers", *options, draws)) == sorted(expected)

    # The full box exceeds the budget. A repeated query variable and
    # an explicit equality each leave one axis.
    for ask, eq in (("X X", "lt y 256"), ("_ _", "not (ne y x)")):
        src.write_text(f"p : nat -> nat -> type = x y => lt x 256 & {eq}. %query p {ask}.")
        assert sorted(run(lean, "--answer-support", src)) == sorted(f"p {i} {i}" for i in range(256))

    # The finite bound comes last. The pin contributes a signed shift
    # and the sum reflects it. A second equation must still be checked.
    dependent = ("p : int -> int -> nat -> int -> type = x y z k => "
                 "not (ne (add x k) y) & not (ne (add y z) 63) & lt z 6")
    for offset in (63, 64):
        src.write_text(f"{dependent} & not (ne (add z y) {offset}). %query p _ _ _ (-7).")
        expected = [f"p {70-i} {63-i} {i} (-7)" for i in range(6)]
        assert sorted(compare(src)) == (sorted(expected) if offset == 63 else ["no_answer"])

    # The signed endpoints lie on different members of one group.
    src.write_text("p : int -> int -> type = x y => lt -2 x & lt -2 y & "
                   "not (ne (add x y) 0). %query p _ _.")
    assert sorted(run(lean, "--answer-support", src)) == sorted(["p (-1) 1", "p 0 0", "p 1 (-1)"])

    # Reindex every use of a repeated argument, including bounds
    # supplied only on its later occurrence or through a pin.
    src.write_text("p : int -> int -> int -> type = x y z => lt -3 y & "
                   "not (ne (sub z 4) y). %query p X X 3.")
    assert compare(src) == ["p (-1) (-1) 3"]

    # A missing bound or excessive product is never evidence of emptiness.
    # That includes unbounded components and an empty independent axis.
    for guards in ("not (ne (add x y) 1)", "lt 0 x & lt x 1 & lt 0 y & lt y 100000000000"):
        src.write_text(f"p : int -> int -> type = x y => {guards}. %query p _ _.")
        run(lean, "--answer-support", src, reject=True)
    for guards in ("lt x 3", "lt 0 x & lt x 100000000000"):
        src.write_text(f"p : int -> type = x => {guards}. %query p _.")
        run(lean, "--answer-support", src, reject=True)

print("Bounded scalar support: affine coordinates, exact keys and private witnesses")
