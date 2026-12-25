"""Bounded falsification of the LF checker. No search failure is a proof.

With NO_CHECK, run every supplied candidate through both checkers.
"""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Usage: python3 tests/consistency.py NO [NO_CHECK] (without -O)")
binaries = [Path(arg).resolve() for arg in sys.argv[1:]]
fixture = Path(__file__).parent / "reject" / "hurkens.no"


def check(source, evidence=None, *, errors=()):
    program.write_text(source)
    args = []
    if evidence is not None:
        proof.write_text(evidence)
        args.extend(["--verify-proof", proof])
    for binary in (binaries if evidence is not None else binaries[:1]):
        result = subprocess.run([binary, *args, program], text=True, cwd=program.parent,
                                capture_output=True, timeout=10)
        details = (binary, source[-140:], evidence, result.returncode, result.stdout, result.stderr)
        if errors:
            assert result.returncode == 2 and not result.stdout, details
            assert any(e in result.stderr for e in errors), details
            if evidence is not None and source.startswith(closed):
                assert "replay at line" in result.stderr, details
        else:
            assert result.returncode == 0, details


# Every constant in the generated context has a checked definition.
closed = """yes : lt 0 1 = decide.
noLT : not (lt 1 0) = decide.
nn : not (not nat) = 0.
copies : nat & lt 0 1 = <0, yes>.
sum : nat + lt 0 1 = inl 0.
pkg : not (pi (w n : nat). lt n 1) = counter 1 decide.
ident : pi (0 a : type). a -o a = a x => x.
"""


def candidates():
    # Enumerate both orientations of cut. Replay checks conversion, polarity
    # and substitution. In particular no Python type filter discards a term.
    atoms = ["0", "yes", "noLT", "nn", "copies", "sum", "pkg",
             "fst copies", "snd copies", "ident nat 0", "ident (lt 0 1) yes"]
    for x, y in product(atoms, atoms + ["decide"]):
        yield f"cut ({x}) ({y})"
    for y in atoms:
        yield f"cases sum (x => cut x ({y})) (z => cut z ({y}))"
        yield f"unpack pkg (n h => cut ({y}) h)"
        yield f"unpack pkg (n h => cut n ({y}))"
    # A well-typed counterexample would have to refute the same instance.
    for n, m in product(range(3), repeat=2):
        yield f"unpack pkg (n h => cut (ident (lt {n} {m}) decide) h)"


def false_goals():
    # Two-valued interpretation of this closed propositional fragment.
    leaves = [("void", False), ("nat", True), ("lt 1 0", False), ("lt 0 1", True)]
    for ty, truth in leaves:
        yield f"not ({ty})" if truth else ty
    for (a, x), (b, y) in product(leaves, repeat=2):
        for op, true in [("&", x and y), ("+", x or y), ("-o", not x or y)]:
            expr = f"(({a}) {op} ({b}))"
            yield f"not {expr}" if true else expr


with tempfile.TemporaryDirectory() as directory:
    program, proof = Path(directory)/"input.no", Path(directory)/"claim.proof"
    # Hurkens's construction and two alternative conclusions.
    for goal in ["lt 1 0", "void", "ne 0 0"]:
        text = fixture.read_text().replace("lt 1 0", goal)
        before, rest = text.split(f"bad : {goal} =")
        assert rest.strip().startswith("r l.")
        large = ("expected an object type",)
        check(text, errors=large)
        check(before + f"%synth bad : {goal}.", "bad = r l.", errors=large)

    # Reject prerequisites of type-in-type and negative diagonalization.
    check("%check type : type.", errors=("expected type, inferred kind",))
    for field in ["(delta -o void)", "(not delta)"]:
        check(f"%data delta : type where roll : {field} -o delta. %end.",
              errors=("recursive occurrence must be a direct constructor field",))
    check(closed + "%synth ok : lt 0 1.", "ok = snd copies.")
    query = "%synth candidate : void."
    check("alpha : type. x : alpha. y : not alpha. " + query, "candidate = cut x y.")
    terms = list(candidates())
    for t in terms:
        check(closed + query, f"candidate = {t}.",
              errors=("type mismatch", "wrong polarity", "decide requires a closed"))
    goals = list(false_goals())
    for goal in goals:
        check(f"%synth impossible : {goal}.", errors=("unresolved: no inhabitant",))

print(f"Consistency: 6 Hurkens rejections, {len(terms)} closed void candidates, "
      f"{len(goals)} bounded synthesis goals")
