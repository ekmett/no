"""Bounded falsification of the LF checker. No search failure is a proof."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
fixture = Path(__file__).parent / "reject" / "hurkens.no"


def check(source, evidence=None, *, errors=()):
    program.write_text(source)
    args = [binary]
    if evidence is not None:
        proof.write_text(evidence)
        args.extend(["--verify-proof", proof])
    result = subprocess.run([*args, program], text=True, cwd=program.parent,
                            capture_output=True, timeout=10)
    details = (source[-140:], evidence, result.returncode, result.stdout, result.stderr)
    if errors:
        assert result.returncode == 2 and not result.stdout, details
        assert any(e in result.stderr for e in errors), details
        if evidence is not None and source.startswith(closed):
            assert "replay at line" in result.stderr, details
    else:
        assert result.returncode == 0, details


# Every constant in the generated context has a checked definition.
closed = """yes : LT 0 1 = decide.
noLT : Not (LT 1 0) = decide.
nn : Not (Not nat) = 0.
copies : nat & LT 0 1 = <0, yes>.
sum : nat + LT 0 1 = inl 0.
pkg : Not (pi (w n : nat). LT n 1) = counter 1 decide.
ident : pi (0 a : type). a -o a = fn a x => x.
"""


def candidates():
    # Enumerate both orientations of cut. Replay checks conversion, polarity
    # and substitution. In particular no Python type filter discards a term.
    atoms = ["0", "yes", "noLT", "nn", "copies", "sum", "pkg",
             "fst copies", "snd copies", "ident nat 0", "ident (LT 0 1) yes"]
    for x, y in product(atoms, atoms + ["decide"]):
        yield f"cut ({x}) ({y})"
    for y in atoms:
        yield f"cases sum (fn x => cut x ({y})) (fn z => cut z ({y}))"
        yield f"unpack pkg (fn n h => cut ({y}) h)"
        yield f"unpack pkg (fn n h => cut n ({y}))"
    # A well-typed counterexample would have to refute the same instance.
    for n, m in product(range(3), repeat=2):
        yield f"unpack pkg (fn n h => cut (ident (LT {n} {m}) decide) h)"


def false_goals():
    # Two-valued interpretation of this closed propositional fragment.
    leaves = [("Void", False), ("nat", True), ("LT 1 0", False), ("LT 0 1", True)]
    for ty, truth in leaves:
        yield f"Not ({ty})" if truth else ty
    for (a, x), (b, y) in product(leaves, repeat=2):
        for op, true in [("&", x and y), ("+", x or y), ("-o", not x or y)]:
            expr = f"(({a}) {op} ({b}))"
            yield f"Not {expr}" if true else expr


with tempfile.TemporaryDirectory() as directory:
    program, proof = Path(directory)/"input.no", Path(directory)/"claim.proof"
    # Hurkens's construction and two alternative conclusions.
    for goal in ["LT 1 0", "Void", "NE 0 0"]:
        text = fixture.read_text().replace("LT 1 0", goal)
        before, rest = text.split(f"bad : {goal} =")
        assert rest.strip().startswith("R L.")
        large = ("expected an object type",)
        check(text, errors=large)
        check(before + f"%synth bad : {goal}.", "bad = R L.", errors=large)

    # Reject prerequisites of type-in-type and negative diagonalization.
    check("%check type : type.", errors=("expected type, inferred kind",))
    for field in ["(D -o Void)", "(Not D)"]:
        check(f"%data D : type where roll : {field} -o D. %end.",
              errors=("recursive occurrence must be a direct constructor field",))
    check(closed + "%synth ok : LT 0 1.", "ok = snd copies.")
    query = "%synth candidate : Void."
    check("A : type. x : A. y : Not A. " + query, "candidate = cut x y.")
    terms = list(candidates())
    for t in terms:
        check(closed + query, f"candidate = {t}.",
              errors=("type mismatch", "wrong polarity", "decide requires a closed"))
    goals = list(false_goals())
    for goal in goals:
        check(f"%synth impossible : {goal}.", errors=("unresolved: no inhabitant",))

print(f"Consistency: 6 Hurkens rejections, {len(terms)} closed Void candidates, "
      f"{len(goals)} bounded synthesis goals")
