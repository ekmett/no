"""Every successful invocation must perform the one operation requested."""
from pathlib import Path
import subprocess
import sys
import tempfile

no = Path(sys.argv[1]).resolve()
examples = Path(__file__).resolve().parents[1] / "examples"
goal, clues = examples / "apply.no", examples / "sudoku.clues"


def run(*args, reject=False):
    p = subprocess.run([no, *args], text=True, capture_output=True,
                       stdin=subprocess.DEVNULL, cwd=root, timeout=10)
    if reject:
        assert p.returncode == 2 and not p.stdout and p.stderr, (args, p)
        return p.stderr
    assert p.returncode == 0, (args, p)
    return p.stdout


with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    for path, verify, produce in [
        (clues, "--verify-unique", "--unique"),
        (goal, "--verify-unique-term", "--unique-term"),
        (goal, "--term-witness", "--term-air"),
        (goal, "--verify-proof", "--proof"),
    ]:
        # Even if discovery could succeed, a missing or replaced certificate
        # must never disappear behind another operation or an early exit.
        for other in (produce, "--help", "--lsp"):
            for args in [(verify, "missing", other), (other, verify, "missing")]:
                error = run(*args, path, reject=True)
                assert "cannot read" not in error, error
        error = run(verify, "missing", verify, "replacement", path, reject=True)
        assert "cannot read" not in error, error

    for left, right in [
        (("--anf",), ("--witness",)),
        (("--proof-graph", "--draw"), ("--proof",)),
        (("--term-air",), ("--synth-trace",)),
        (("--core", "apply"), ("--no-jit",)),
        (("--steps", "0"), ("--steps", "10000")),
        (("--draw", "--seed", "1"), ("--seed", "2")),
        (("--bits", "-"), ("--cold",)),
        (("--cases", "absent"), ("--air", "16")),
    ]:
        for args in [(*left, *right), (*right, *left)]:
            error = run(*args, "absent", reject=True)
            assert "cannot read" not in error, error

    tape = root / "tape"
    tape.write_text("NO-COLUMNS-1 2 1 1 0 0 7 9 x")
    assert run(tape) == "NO-COLUMNS-1 1 2\n"
    for mode in ("--anf", "--witness", "--jit-proof"):
        run(mode, tape, reject=True)
    assert "cannot read" not in run("--verify-unique", "--unique", clues, reject=True)
    assert "unknown option" in run("--verfy-unique", reject=True)
    run("--cold", "--draw", goal, reject=True)
    assert "cannot read" not in run("--steps", "1", "--verify-unique", "absent", clues, reject=True)
    assert run("--proof", goal, "--bits", "-") == run(
        "--bits", "-", "--proof", goal) == "apply = f x => f x.\n"
    assert run("--proof-graph", goal, "--bits", "-") == run(
        "--bits", "-", "--proof-graph", goal) == run("--proof-graph", goal)

print("CLI: one operation, one certificate and valid modifiers in either order")
