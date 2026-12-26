"""Check equation scope and resource use through search and standalone LF replay."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/equations.py NO NO_CHECK (without -O)")
no, checker = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    result = subprocess.run([tool, *args, source], cwd=root, text=True, capture_output=True,
                            timeout=15, env={"HOME": str(root), "PATH": "/nonexistent"})
    assert result.returncode == (2 if reject else 0), (
        tool, args, source.read_text(), result.stdout[:200], result.stderr[:300])
    if reject:
        assert result.stderr and not result.stdout
    return result.stdout


def replay(text, *, reject=False):
    proof.write_text(text)
    args = ("--verify-proof", proof)
    answer = run(checker, *args, reject=reject)
    assert run(no, *args, reject=reject) == answer
    if not reject:
        assert answer.startswith("verified 1"), answer


def compile_proof(text):
    replay(text)
    graph = run(checker, "--compile-proof", proof)
    assert graph.startswith("NO-LF-1\n")
    replay(graph)
    return graph


with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    source, proof = root / "problem.no", root / "evidence"

    # Where is outside the RHS lambda. Substituting saved under a new
    # binder called x must still refer to the x from the equation head.
    source.write_text("""saved = 11
first : nat -> nat -> nat
first x = x => saved
  where
    saved = x
second : nat -> nat -> nat
second x = y => let saved = y in saved
third : nat -> nat -> nat = x =>
  let
    saved = original
    original = x
  in (x => saved)
%norm first 3 7 : nat
%norm second 3 7 : nat
%norm third 3 7 : nat
%norm saved : nat
""")
    assert run(no).splitlines()[-4:] == [f"ok %norm = {n}" for n in (3, 7, 3, 11)]

    # Forward references occur in types as well as terms. A local lambda
    # in operator position is checked at its declared type.
    source.write_text("""%use foundation
proof : pi (0 x : nat). eq nat (add x 1) (add x 1)
proof x = r
  where
    r : eq nat y y = refl nat y
    y = add x 1
bump : nat -o nat
bump n = f n
  where
    f : nat -o nat = x => add x 1
%norm bump 8 : nat
""")
    assert run(no).splitlines()[-1] == "ok %norm = 9"

    goal = "%synth goal : nat -o nat\n"
    # The adjacent signature must never make a constant available to
    # its own definition. Nor may a local signature introduce an axiom.
    for invalid in (
        "f : nat\nf = f",
        "f : nat\ng = f\nf = 2",
        "f x = x",
        "f : nat\nf x = x",
        "f : nat -> nat -> nat\nf x x = x",
        "f : nat -> nat\nf x = nat",
        "f : nat -> nat -> nat\nf x = y => saved\n  where saved = y",
        "x = 3\nf = let x = x in x",
        "f = let x : nat in x",
        "f : nat\nf = x\n  where\n    x : nat = 1\n    x = 2",
        "f : nat\nf = x\n  where\n    x = y\n    y = x",
        "f : nat\nf = 1\n  where\n    x = y\n    y = x",
        "f : nat\nf = x\n  where x = 1\ng = x",
        "f : nat -o nat\nf x = 1",
        "f : pi (0 x : nat). nat\nf x = saved\n  where saved = x",
        "f : nat -o nat\nf x = add y y\n  where y = x",
        "f : nat -o nat\nf x = let y = x in add x y",
        "f : nat\nf = 1\n  where bad : nat -o nat = x => 1",
    ):
        source.write_text(invalid + "\n" + goal)
        replay("goal = x => x\n", reject=True)

    source.write_text(goal)
    compile_proof("goal = x => let y = x in y\n")
    compile_proof("goal = f\n  where f : nat -o nat = x => x\n")
    replay("goal = x => y\n  where y = x\n", reject=True)
    replay("goal = x => let y = x in add x y\n", reject=True)

    # Both the top-level and local identity have an implicit type
    # argument. Explicit and inferred applications elaborate alike.
    identity = """identity : {0 a : type} -> a -o a
identity a x = pass x
  where
    pass : {0 b : type} -> b -o b
    pass b y = y
"""
    source.write_text(identity + goal)
    inferred = compile_proof("goal = x => identity x\n")
    assert compile_proof("goal = x => identity {nat} x\n") == inferred
    replay("goal = x => identity {int} x\n", reject=True)
    source.write_text(identity.replace("pass x", "pass {a} x") + goal)
    replay(inferred)

    # An unknown function is still outside the arithmetic fragment.
    source.write_text("p : (nat -o nat) -> type\np f = lt (f 0) 2\n%query p _\n")
    run(no, "--air", "256", reject=True)

    # Compare the executable triangle query to its ordinary lambda form.
    # In particular the local names introduce no extra public inputs.
    source.write_text((examples / "pythagoras.no").read_text())
    expected = run(no, "--proof")
    plan = run(no, "--air", "256")
    alternate = "%check decide : (triple 15 20 25)\n"
    compile_proof(alternate)
    triangle = """triple : nat -> nat -> nat -> type
triple a b c =
  not (lt a 1) & not (lt 24 a) &
  not (lt b 1) & not (lt 24 b) &
  lt a b & not (ne sum (square c))
  where
    sum = let left = square a in add left (square b)
    square : nat -> nat
    square n = mul n n

%query triple _ _ 25
"""
    source.write_text(triangle)
    assert run(no, "--proof") == expected
    assert run(no, "--air", "256") == plan
    replay(expected)
    compile_proof(alternate)
    replay("%check decide : (triple 24 7 25)\n", reject=True)
    source.write_text(triangle.replace("%query", "%query all"))
    assert run(no).splitlines() == ["triple 7 24 25", "triple 15 20 25"]

print("Named equations, local scope, linear use and triangle replay passed")
