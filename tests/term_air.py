"""Witness-only proving, including assignments from outside the synthesizer."""
from pathlib import Path
import subprocess
import sys
import tempfile

c, prover = [Path(x).resolve() for x in sys.argv[1:]]
examples = Path(__file__).resolve().parents[1]/"examples"
cases = rejects = 0


def run(*argv, data=b"", reject=False):
    global rejects
    p = subprocess.run(argv, input=data, capture_output=True, timeout=60)
    if reject:
        rejects += 1
        assert p.returncode in [1,2] and not p.stdout,(argv,p.stdout,p.stderr[:300])
    else:
        assert p.returncode==0,(argv,p.stderr[:400])
    return p.stdout


def prove(s, witness):
    global cases
    cases += 1
    src.write_text(s)
    cert.write_text(witness)
    public = run(c,"--term-air",src)
    plan.write_bytes(public)
    raw = run(c,"--term-witness",cert,src)
    assert raw.startswith(b"push ")
    run(prover,"prove-term",plan,proof,data=raw)
    src.unlink()
    cert.unlink()
    print(run(prover,"verify-term",plan,proof).decode().strip())
    return public,raw


def bad(text):
    run(prover,"prove-term",plan,proof,data=text.encode(),reject=True)


with tempfile.TemporaryDirectory() as temp:
    src,cert,plan,proof=[Path(temp)/s for s in ["test.clank","certificate","term.air","term.stark"]]
    source=(examples/"apply.clank").read_text()
    ir,ops=prove(source,"apply = fn f a => f a.")
    assert ops==b"push 1\npush 2\napply\n"
    for text in ["", "push 1\n", "push 1\npush 2\n", "apply\n", "push 1\n"*13,
                 "push 2\npush 1\napply\n","push 1\npush 3\napply\n"]:
        bad(text)
    for new in [ir.replace(b"arrow 1",b"arrow 2"),ir.replace(b"goal apply 2",b"goal apply 1"),
                ir.replace(b"CLANK-TERM-1",b"CLANK-SEARCH-1")]:
        assert new!=ir
        plan.write_bytes(new)
        run(prover,"verify-term",plan,proof,reject=True)
    plan.write_bytes(ir)
    blob=proof.read_bytes()
    for v in [blob[:120],blob[:-1],blob[:100]+bytes([blob[100]^1])+blob[101:]]:
        proof.write_bytes(v)
        run(prover,"verify-term",plan,proof,reject=True)

    # Both choices prove the same statement. Only the first matches search order.
    choice="A : type. %synth choose : A -> A -> A."
    p,_=prove(choice,"choose = fn x y => x.")
    q,_=prove(choice,"choose = fn x y => y.")
    assert p==q
    # Search probabilities affect the selected assignment. Two different
    # outcomes must compile to one public statement with distinct traces.
    exchange=(examples/"exchange.clank").read_text()
    trials=[]
    for seed,suffix in [("0","f y x."),("1","f x y.")]:
        src.write_text(exchange)
        winner=run(c,"--luby","32","--weight","y=3","--seed",seed,"--proof",src).decode()
        assert winner.strip().endswith(suffix)
        trials.append(prove(exchange,winner))
    assert trials[0][0]==trials[1][0] and trials[0][1]!=trials[1][1]
    # Both type-correct wrong moves are caught by resource accounting.
    prove("A : type. dup : A -o A -o A. ignore : A -> A. %synth f : A -o A.",
          "f = fn x => x.")
    bad("push 1\npush 1\npush 2\napply\napply\n")
    bad("push 1\npush 3\napply\n")
    prove("A : type. c : A. %synth f : A -o A.","f = fn x => x.")
    bad("push 2\n")
    prove("A : type. step : A -o A. ignore : A -> A. %synth f : A -o A.",
          "f = fn x => step (step (step x)).")
    bad("push 1\npush 2\napply\npush 3\napply\n")
    # Deep composition exceeds the short search grammar. The witness comes
    # from three independently chosen applications, with no enumeration.
    chain="A : type. B : type. C : type. D : type. f : A -o B. g : B -o C. h : C -o D. %synth r : A -o D."
    prove(chain,"r = fn x => h (g (f x)).")
    src.write_text(chain)
    run(c,"--synth-trace",src,reject=True)
    cert.write_text("r = fn x => x.")
    run(c,"--term-witness",cert,src,reject=True)
    src.write_text((examples/"transpose.clank").read_text())
    run(c,"--term-air",src,reject=True)
print(f"Inhabitation: {cases} proofs and {rejects} rejection checks")
