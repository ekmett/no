"""Compare the Lean resource checker with both LF entry points."""
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
formal = Path(__file__).resolve().parents[1] / "formal"
if len(sys.argv) == 3 and sys.argv[2] == "--stdin":
    # A Lean host may supply the same corpus to a separate Rattle machine.
    corpus = sys.stdin.read().splitlines()
else:
    subprocess.run(["lake", "build", "Lexical"], cwd=formal, check=True,
                   stdout=subprocess.DEVNULL)
    corpus = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "UsageCases.lean"],
        cwd=formal, text=True).splitlines()

# Each combinator has a checked definition. All generated terms have the
# same simple type after forgetting usage. Only the resource check varies.
prelude = """bind : (nat -o nat) -o nat = fn k => k 0.
ghost : pi (0 n : nat). nat = fn x => 0.
reuse : nat -> nat = fn x => x.
mix : (pi (1 x : nat) (0 t : type) (w y : nat) (0 g : nat) (1 z : nat). nat) -o nat =
  fn k => k 0 nat 1 2 3.
"""
outcomes = Counter()
reasons = ["erased variable in live term", "unused at scope exit", "unavailable at this occurrence",
           "additive branches leave different resources"]


def check(args, verdict, term):
    result = subprocess.run([binary, *args], text=True, capture_output=True, timeout=10)
    observed = (term, verdict, args, result.returncode, result.stdout, result.stderr)
    if verdict == "accept":
        assert result.returncode == 0, observed
    else:
        assert verdict == "reject" and result.returncode == 2, observed
        assert any(reason in result.stderr for reason in reasons), observed
        if len(args) > 1:
            assert "replay at line" in result.stderr and not result.stdout, observed


with tempfile.TemporaryDirectory() as directory:
    d = Path(directory)
    claim, proof, source = d / "goal.no", d / "goal.proof", d / "direct.no"
    claim.write_text(prelude + "%synth goal : nat.")
    seen = set()
    for row in corpus:
        verdict, term = row.split(" ", 1)
        assert term not in seen
        seen.add(term)
        source.write_text(prelude + f"goal : nat = {term}.")
        check([source], verdict, term)
        proof.write_text(f"goal = {term}.")
        check(["--verify-proof", proof, claim], verdict, term)
        outcomes[verdict] += 1

assert outcomes == {"accept": 324, "reject": 2638}, outcomes
print(f"Lean usage: {outcomes['accept']} accepted, {outcomes['reject']} rejected "
      "in both checking and replay")
