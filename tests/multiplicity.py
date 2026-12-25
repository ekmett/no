"""Compare the executable LF kernel and replay with Lean grade specialization."""
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

no = Path(sys.argv[1]).resolve()
formal = Path(__file__).resolve().parents[1] / "formal"
if sys.argv[2:] == ["--stdin"]:
    corpus = sys.stdin.read()
else:
    subprocess.run(["lake", "build", "Multiplicity"], cwd=formal, check=True,
                   stdout=subprocess.DEVNULL)
    corpus = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "GradeCases.lean"],
        cwd=formal, text=True)
reasons = ["erased variable in live term", "unused at scope exit",
           "unavailable at this occurrence", "additive branches leave different resources"]
counts = Counter()
with tempfile.TemporaryDirectory() as root:
    source, proof = Path(root)/"program.no", Path(root)/"proof.no"
    seen = set()
    for row in corpus.splitlines():
        label, verdict, ty, body = row.split("\t")
        assert (label,ty) not in seen
        seen.add((label,ty))
        counts[label,verdict] += 1
        for replay in [False, True]:
            args = [no]
            if replay:
                source.write_text(f"%synth term : {ty}.")
                proof.write_text(f"term = {body}.")
                args.extend(["--verify-proof",proof])
            else:
                source.write_text(f"term : {ty} = {body}.")
            p = subprocess.run([*args,source],capture_output=True,text=True,timeout=10)
            if verdict == "accept":
                assert p.returncode == 0, (row,p)
            else:
                assert verdict == "reject" and p.returncode == 2, (row,p)
                assert any(reason in p.stderr for reason in reasons), (row,p)
                if replay:
                    assert "replay at line" in p.stderr and not p.stdout, (row,p)
for name, accepted, total in [("identity",2,3),("compose",26,81),("split",12,27),("offer",11,27)]:
    assert counts[name,"accept"] == accepted and counts[name,"reject"] == total-accepted, counts
assert len(seen) == 138
print("Multiplicity: 138 specializations agreed with Lean in checking and replay")
