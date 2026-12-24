"""Compare bounded counterexample search, evidence and replay with Lean."""
from pathlib import Path
import subprocess
import sys
import tempfile

no = Path(sys.argv[1]).resolve()
formal = Path(__file__).resolve().parents[1] / "formal"
if len(sys.argv) == 3 and sys.argv[2] == "--stdin":
    corpus = sys.stdin.read()
else:
    subprocess.run(["lake", "build", "Find"], cwd=formal, check=True, stdout=subprocess.DEVNULL)
    corpus = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "FindCases.lean"],
        cwd=formal, text=True)
found = exhausted = 0
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "find.no"
    proof = Path(tmp) / "evidence"
    for line in corpus.splitlines():
        expected, text = line.split("\t")
        source.write_text(text)
        p = subprocess.run([no, "--proof", source], capture_output=True, text=True, timeout=5)
        if expected == "-":
            assert p.returncode == 2 and "no counterexample through" in p.stderr, (line, p)
            assert not p.stdout
            exhausted += 1
        else:
            assert p.returncode == 0, (line, p.stderr)
            assert p.stdout == f"answer = counter {expected} decide.\n", (line, p.stdout)
            proof.write_text(p.stdout)
            result = subprocess.run([no, "--verify-proof", proof, source],
                                    capture_output=True, text=True, timeout=5)
            assert result.returncode == 0 and "verified 1" in result.stdout, (line, result)
            found += 1
assert found + exhausted == 432 and found and exhausted
print(f"Indexed: {found} least witnesses replayed, {exhausted} exhausted intervals agreed with Lean")
