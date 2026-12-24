"""Treat the proof file as untrusted. The verifier supplies the source file."""
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
examples = Path(__file__).resolve().parents[1] / "examples"
count = 0


def run(src, *opts, reject=False):
    global count
    count += 1
    claim.write_text(src)
    p = subprocess.run([binary, *opts, claim], cwd=claim.parent, text=True,
                       env={"HOME":str(claim.parent),"PATH":"/nonexistent"},
                       capture_output=True, timeout=20)
    assert p.returncode == (2 if reject else 0), (opts,p.stdout[:160],p.stderr[:220])
    if reject:
        assert not p.stdout
        return p.stderr
    return p.stdout


def verify(src, text, *opts, reject=False):
    proof.write_text(text)
    return run(src, "--verify-proof", proof, *opts, reject=reject)


with tempfile.TemporaryDirectory() as d:
    claim, proof = Path(d)/"original.clank", Path(d)/"evidence.txt"
    for name in ["transpose", "refute", "contra", "hypothetical", "sudoku", "vector-sudoku", "choose", "dependent", "evidence", "tensor"]:
        src = (examples/(name+".clank")).read_text()
        out = run(src,"--proof")
        assert verify(src,out).startswith("verified ")
        verify(src,"",reject=True)
        verify(src,out+out,reject=True)
        verify(src,"lie : nat.\n"+out,reject=True)
        verify(src,out+"%synth more : nat.",reject=True)
        if name=="transpose":
            # Enough fuel to recheck a term, too little for the enumerator.
            assert "budget" in run(src,"--steps","8000",reject=True)
            assert verify(src,out,"--steps","8000").startswith("verified")
            verify(src,out.replace("replicate m","replicate n"),reject=True)
            verify(src.replace("vec m (vec n a).","vec n (vec m a)."),out,reject=True)
            verify(src,out.replace("transpose =","other ="),reject=True)
        if name=="tensor":
            assert "unpack" in out
            verify(src,out.replace("counter (x') (witness)","counter (witness) (x')"),reject=True)
        if name=="evidence":
            verify(src,out.replace("counter (fifteen)", "counter (5)"),reject=True)
            verify(src,out.replace("inl (x)","inr (x)"),reject=True)
            verify(src,out.replace("cut (x') (x)","cut (x) (x)"),reject=True)
        if name=="refute":
            verify(src,out.replace("counter 10","counter 9"),reject=True)
            verify(src,out.replace("counter 10","counter 21"),reject=True)
            # This is proof of a bounded counterexample, not the first one.
            verify(src,out.replace("counter 10","counter 11"))
        if name=="contra":
            assert "cut equation" in verify(src.replace("A & B -o A","A & A -o A",1)
                .replace("reject : Not A -o Not A + Not B","reject : Not A -o Not A + Not A",1),
                out.replace("inl (negative)","inr (negative)",1),reject=True)
        if name=="sudoku":
            assert "source query" in verify(src.replace("_ _ _ _ _ 3 _ 8 5","_ _ _ _ _ 3 3 8 5"),out,reject=True)
        if name=="vector-sudoku":
            verify(src.replace("(digits 5 _ _", "(digits 4 _ _"),out,reject=True)
    src="p : nat -> nat -> type. a : p 1 1. b : p 1 2. %query p ?x ?x."
    verify(src,"%check a : p 1 1.")
    verify(src,"%check b : p 1 2.",reject=True)
    verify(src.replace("%query","%query all"),"%check a : p 1 1.",reject=True)
    verify("A : type. %synth id : A -o A.","id = fn x => x.")
    verify("A : type. %synth id : A -o A.","id : A -o A.",reject=True)
    verify("A : type. %synth id : A -o A.","id = id.",reject=True)
    mixed="A : type. %synth ident : A -o A. p : nat -> type. here : p 3. %query p _."
    assert verify(mixed,run(mixed,"--proof")).startswith("verified 2")
print(f"LF replay: {count} runs including search-free replay, changed claims and adversarial input")
