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

    # A missing bound or excessive product is never evidence of emptiness.
    for guards in ("lt x 3", "lt 0 x & lt x 100000000000"):
        src.write_text(f"p : int -> type = x => {guards}. %query p _.")
        run(lean, "--answer-support", src, reject=True)

print("Bounded scalar support: exact keys, aliases, mixed signs and private witnesses")
