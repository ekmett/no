"""Treat the proof file as untrusted. The verifier supplies the source file."""
from pathlib import Path
import re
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
    claim, proof = Path(d)/"original.no", Path(d)/"evidence.txt"
    assert "cannot conclude LF name void" in verify(
        "%rule foo : void. %query void.", "%check foo : void.", reject=True)
    verify("%synth f : void -o nat.", "f = v => absurd v.")
    verify("%synth f : not nat -o nat -o nat.", "f = n x => contradict x n.")
    verify("%synth f : () -o nat.", "f = u => u nat 42.")
    verify("%synth f : () -o nat.", "f = u => 42.",reject=True)
    verify("%synth f : nat -o top.", "f = x => toTop x.")
    verify("%synth f : void.", "f = absurd 0.",reject=True)
    for body in ["absurd v","absurd {type} v","v type"]:
        bad="use : pi (0 p : void -o type). nat. %synth goal : nat."
        error=verify(bad,"goal = use (v => "+body+").",reject=True)
        assert "expected type, inferred kind" in error,error
    for name in ["stlc","linear-stlc","pythagoras", "list-sudoku", "transpose", "refute", "contra", "hypothetical", "sudoku", "vector-sudoku", "choose", "dependent", "evidence", "tensor"]:
        src = (examples/(name+".no")).read_text()
        out = run(src,"--proof")
        assert verify(src,out).startswith("verified ")
        verify(src,"",reject=True)
        verify(src,out+out,reject=True)
        verify(src,"lie : nat.\n"+out,reject=True)
        verify(src,out+"%synth more : nat.",reject=True)
        if name in ["stlc","linear-stlc"]:
            assert "presApp presLam" in out and "evApp evLam" in out
            assert "mode error in evApp" in verify(
                src.replace("%mode eval +M -V.", "%mode eval -M +V."), out, reject=True)
            verify(src,out.replace("presLam","presLit",1),reject=True)
            verify(src,out.replace("evApp","evLit",1),reject=True)
            verify(src,out.replace("(ofLit {","(ofLit {9",1),reject=True)
            assert "termination error in evApp" in verify(
                src.replace("%terminates E (pres E _ _).", "%terminates E (eval E _)."),
                out, reject=True)
            assert "world error in ofLam" in verify(
                src.replace("%worlds (bind)", "%worlds ()"), out, reject=True)
            assert "extends frozen family tm" in verify(src+"fresh : tm.",out,reject=True)
            # Narrow a clause to a single literal. Even the original
            # successful input cannot bypass checking the whole signature.
            digit="0" if name=="linear-stlc" else "42"
            narrowed=src.replace("{0 n : nat} -> pres (evLit {n}) (ofLit {n}) (ofLit {n}).",
                "pres (evLit {N}) (ofLit {N}) (ofLit {N}).".replace("{N}","{"+digit+"}"))
            assert "uncovered input" in verify(narrowed,out,reject=True)
            # Solve the two original queries without any supplied proof.
            isolated=src.split("# Synthesize")[0]+"%query eval input _. %query of input _."
            answer=run(isolated,"--proof")
            assert "evApp evLam" in answer and "ofApp" in answer
            assert verify(isolated,answer).startswith("verified 2"),answer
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
            assert "cut equation" in verify(src.replace("alpha & beta -o alpha","alpha & alpha -o alpha",1)
                .replace("reject : not alpha -o not alpha + not beta","reject : not alpha -o not alpha + not alpha",1),
                out.replace("inl (negative)","inr (negative)",1),reject=True)
        if name=="sudoku":
            assert "source query" in verify(src.replace("_ _ _ _ _ 3 _ 8 5","_ _ _ _ _ 3 3 8 5"),out,reject=True)
        if name=="pythagoras":
            verify(src,out.replace("7 24","15 20"))
            verify(src,out.replace("7 24","24 7"),reject=True)
            verify(src,out.replace("7 24","8 24"),reject=True)
            assert "source query" in verify(src.replace("_ _ 25.", "_ _ 26."),out,reject=True)
        if name=="list-sudoku":
            # No erased grid, predicate or digit arguments in the term.
            short = re.sub(r" \{[^}]*\}", "", out)
            assert "{" not in short and short.count("(perm9_intro decide)") == 27
            assert verify(src,short).startswith("verified ")
            verify(src,short.replace("9, 8", "8, 8", 1),reject=True)
            verify(src,short.replace("perm9_intro decide","perm9_intro 0",1),reject=True)
            assert "source query" in verify(src.replace("_,_,3,  _,8,5","_,_,3,  3,8,5"),out,reject=True)
            verify(src,out.replace("columnCons","columnNil",1),reject=True)
            verify(src,out.replace("bandCons","bandNil",1),reject=True)
            verify(src,out.replace("eachCons","eachNil",1),reject=True)
            verify(src,out.replace("decide","7",1),reject=True)
        if name=="vector-sudoku":
            verify(src.replace("(digits 5 _ _", "(digits 4 _ _"),out,reject=True)
    # An erased argument is still checked. The verifier must reject a
    # function projecting a type out of an impredicative package.
    hidden="gamma : type = not (pi (0 a : type). not nat). "
    target="test : pi (0 f : gamma -> type). nat. %synth t : nat."
    verify(hidden+target,"t = test (c => nat).")
    bad="t = test (c => unpack c (a n => a))."
    assert "expected an object type" in verify(hidden+target,bad,reject=True)
    assert "expected an object type" in verify(target.replace("gamma ->","(nat + nat) ->"),
        "t = test (s => cases s (x => nat) (x => void)).",reject=True)
    # Check generated eliminators as well as surface case syntax.
    data="%data box : type where boxIt : pi (0 a : type). nat -o box. %end. "
    goal=data+target.replace("gamma ->","box ->")
    verify(goal,"t = test (p => nat).")
    for elim in ["case p of boxIt a n => a end",
                 "case p return (x => type) of boxIt a n => a end",
                 "box_case {type} p (a n => a)",
                 "box_caseDep (x => type) p (a n => a)",
                 "box_ind (x => type) p (a n => a)"]:
        assert "type mismatch" in verify(goal,f"t = test (p => {elim}).",reject=True)
    src="p : nat -> nat -> type. a : p 1 1. b : p 1 2. %query p X X."
    verify(src,"%check a : p 1 1.")
    verify(src,"%check b : p 1 2.",reject=True)
    verify(src.replace("%query","%query all"),"%check a : p 1 1.",reject=True)
    verify("alpha : type. %synth id : alpha -o alpha.","id = x => x.")
    verify("alpha : type. %synth id : alpha -o alpha.","id : alpha -o alpha.",reject=True)
    verify("alpha : type. %synth id : alpha -o alpha.","id = id.",reject=True)
    mixed="alpha : type. %synth ident : alpha -o alpha. p : nat -> type. here : p 3. %query p _."
    assert verify(mixed,run(mixed,"--proof")).startswith("verified 2")
print(f"LF replay: {count} runs including search-free replay, changed claims and adversarial input")
