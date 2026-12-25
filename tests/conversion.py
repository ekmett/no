"""Compare conversion, implicit inference and LF replay on core families."""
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
    subprocess.run(["lake", "build", "Injectivity"], cwd=formal, check=True,
                   stdout=subprocess.DEVNULL)
    corpus = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "ConversionCases.lean"],
        cwd=formal, text=True)


def check(source, proof, error):
    claim.write_text(source)
    args = [no]
    if proof:
        evidence.write_text(proof)
        args.extend(["--verify-proof", evidence])
    p = subprocess.run([*args, claim], capture_output=True, text=True, timeout=10)
    if error:
        assert p.returncode == 2 and error in p.stderr, (source, proof, error, p)
        if proof:
            assert "replay at line" in p.stderr and not p.stdout, p
    else:
        assert p.returncode == 0, (source, proof, p)


counts = Counter()
with tempfile.TemporaryDirectory() as root:
    claim, evidence = Path(root)/"family.no", Path(root)/"proof.no"
    for row in corpus.splitlines():
        kind, body = row.split("\t")
        counts[kind] += 1
        family = f"family : type -> type = fn a => {body}. "
        # A constant family accepts the identity at different arguments.
        check(family+"eq : family nat -o family void = fn t => t.", None,
              "type mismatch" if kind == "injective" else None)
        # An index can be recovered exactly in the opposite cases.
        sig = family+"take : {0 a : type} -> family a -o nat. "
        expected = "cannot infer implicit" if kind == "constant" else None
        goal = "goal : family nat -o nat"
        check(sig+goal+" = fn t => take t.", None, expected)
        check(sig+"%synth "+goal+".", "goal = fn t => take t.", expected)
        check(sig+goal+" = fn t => take {nat} t.", None, None)
assert counts == {"constant":57, "injective":57}, counts
print("Conversion and index inference: 57 constant and 57 injective families, checked and replayed")
