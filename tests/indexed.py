"""Compare bounded counterexample search, evidence and replay with Lean."""
from pathlib import Path
import subprocess
import sys
import tempfile

no = Path(sys.argv[1]).resolve()
formal = Path(__file__).resolve().parents[1] / "formal"
if "--stdin" in sys.argv[2:]:
    corpus = sys.stdin.read()
else:
    subprocess.run(["lake", "build", "Find"], cwd=formal, check=True, stdout=subprocess.DEVNULL)
    corpus = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "FindCases.lean"],
        cwd=formal, text=True)
lean = Path(sys.argv[2]).resolve() if len(sys.argv)==3 and sys.argv[2]!="--stdin" else None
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
            assert p.stdout == f"answer = counter {expected} decide\n", (line, p.stdout)
            proof.write_text(p.stdout)
            result = subprocess.run([no, "--verify-proof", proof, source],
                                    capture_output=True, text=True, timeout=5)
            assert result.returncode == 0 and "verified 1" in result.stdout, (line, result)
            if lean:
                output = subprocess.check_output([lean,source,proof],text=True,timeout=5)
                assert output.strip()=="accept counterexample", (line,output)
            found += 1
    if lean:
        original="%find bad through 20 : not ((n : nat) -> lt (mul n n) 100)"
        source.write_text(original)
        for candidate,good in [(9,False),(10,True),(11,True),(20,True),(21,False)]:
            proof.write_text(f"bad = counter {candidate} decide")
            for cmd,fail in [([lean,source,proof],1),([no,"--verify-proof",proof,source],2)]:
                result=subprocess.run(cmd,capture_output=True,timeout=5)
                assert result.returncode == (0 if good else fail),(candidate,result)
        proof.write_text("bad = counter 10 decide")
        for binder in ["n", "w", "nat", "add", "end", "return"]:
            short = original.replace("n :",binder+" :").replace("mul n n",f"mul {binder} {binder}")
            source.write_text(short)
            for cmd in [[lean,source,proof],[no,"--verify-proof",proof,source]]:
                subprocess.run(cmd,check=True,capture_output=True,timeout=5)
        # A local named mul cannot invoke the multiplication primitive.
        source.write_text(original.replace("n :", "mul :").replace("mul n n", "mul mul mul"))
        for cmd,fail in [([lean,source,proof],1),([no,"--verify-proof",proof,source],2)]:
            assert subprocess.run(cmd,capture_output=True,timeout=5).returncode == fail
        for edit in [original+"\nx : nat", original.replace("bad","other"),
                     original.replace("100","101"), original.replace("mul n n","mul n t"),
                     original.replace("(mul n n)","mul n n"), original.replace("20","9")]:
            source.write_text(edit)
            assert subprocess.run([lean,source,proof],capture_output=True,timeout=5).returncode==1
        source.write_text(original)
        proof.write_text("bad = counter 10 decide\nextra : void")
        assert subprocess.run([lean,source,proof],capture_output=True,timeout=5).returncode==1

        # Only a source in the first position of a pair can be literate.
        # A title in prose can look like either kind of raw plan header.
        def pair_file(name, text):
            path = Path(tmp) / (name + ".lno")
            path.write_text(text)
            return path

        prose = pair_file("prose", original)
        bird = pair_file("bird", "NO-NAT-1 16\n\n>" + original)
        block = pair_file("block", "NO-TERM-1\n\\begin{code}\n" + original + "\n\\end{code}")
        bad = pair_file("adjacent", "Text\n>" + original)
        witness = pair_file("counter", "bad = counter 10 decide")
        plan = pair_file("plan", "NO-NAT-1 16\nv\neq 0 0\n")
        record = pair_file("record", "$values 3\n")
        term = pair_file("term", "NO-TERM-1\nsort a\narg x 1 1\ngoal use 1\n")
        code = pair_file("code", "push 1\n")
        batch = [lean, "--", prose, witness, bird, witness, plan, record, bad, witness,
                 term, code, plan, witness, term, witness, block, witness]
        result = subprocess.run(batch, capture_output=True, text=True, timeout=5)
        assert result.returncode == 1 and result.stdout.splitlines() == [
            "reject", "accept counterexample", "accept B=16", "reject", "accept term",
            "reject", "reject", "accept counterexample"], result
        assert subprocess.check_output([lean, bird, witness], text=True, timeout=5) == "accept counterexample\n"
        missing = subprocess.run([*batch, block, Path(tmp) / "absent"], capture_output=True, timeout=5)
        assert missing.returncode == 1 and not missing.stdout, missing
assert found + exhausted == 432 and found and exhausted
print(f"Indexed: {found} least witnesses replayed, {exhausted} exhausted intervals agreed with Lean")
