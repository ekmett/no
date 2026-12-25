"""Replay closed higher-order semantics examples and compare to Lean."""
from pathlib import Path
import subprocess
import sys
import tempfile

no = Path(sys.argv[1]).resolve()
repo = Path(__file__).resolve().parents[1]
if sys.argv[2:] == ["--stdin"]:
    cases = sys.stdin.read()
else:
    subprocess.run(["lake", "build", "Adequacy"], cwd=repo/"formal", check=True,
                   stdout=subprocess.DEVNULL)
    cases = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "StlcCases.lean"],
        cwd=repo/"formal", text=True)

count = 0
with tempfile.TemporaryDirectory() as root:
    claim, proof = Path(root)/"program.no", Path(root)/"program.proof"
    for name in ["stlc", "linear-stlc"]:
        original = (repo/"examples"/(name+".no")).read_text()
        start, end = original.split("input : tm = ")
        rules = end.split(".",1)[1].split("%synth typed")[0]
        for row in cases.splitlines():
            expr, typing, ev, pres, result = row.split("\t")
            digit = int(result.removeprefix("ofLit {").removesuffix("}"))
            value = f"(lit {digit})"
            head = start + "input : tm = "+expr+"."+rules
            source = (head + "%synth typed : of input base.\n"
                      f"%synth result : eval input {value}.\n"
                      f"%query pres input {value} base result typed _.\n")
            claim.write_text(source)
            got = subprocess.check_output([no,"--proof",claim],text=True,timeout=15)
            lines = got.splitlines()
            assert len(lines) == 3 and lines[1] == f"result = {ev}.", (row,got)
            assert lines[0] == f"typed = {typing}.", (row,got)
            assert lines[2] == (f"%check {pres} : pres {{input}} {{lit {digit}}} {{base}} "
                                f"result typed ({result})."), (row,got)
            proof.write_text(got)
            checked = subprocess.check_output([no,"--verify-proof",proof,claim],text=True,timeout=15)
            assert "verified 3" in checked,checked
            # The output also needs to check as live typing evidence
            # independently of appearing in a type index.
            claim.write_text(head+f"%check {result} : of {value} base.")
            subprocess.run([no,claim],stdout=subprocess.DEVNULL,timeout=15,check=True)
            count += 1
assert count == 12, count
print("STLC: 12 evaluation and preservation trees matched Lean, replayed and checked live")
