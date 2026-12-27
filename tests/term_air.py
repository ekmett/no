"""Witness-only proving, including assignments from outside the synthesizer."""
from pathlib import Path
import subprocess
import sys
import tempfile

c, prover = [Path(x).resolve() for x in sys.argv[1:3]]
lean = Path(sys.argv[3]).resolve() if len(sys.argv)>3 else None
comparisons = 0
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


def compare(raw, accepted):
    global comparisons
    if lean is None:
        return
    code.write_bytes(raw)
    result = subprocess.run([lean,plan,code],capture_output=True,timeout=30)
    assert result.returncode == (0 if accepted else 1), (raw[:100],result.stderr[:240])
    assert result.stdout == (b"accept term\n" if accepted else b"reject\n")
    comparisons += 1


def prove(s, witness):
    global cases
    cases += 1
    src.write_text(s)
    cert.write_text(witness)
    public = run(c,"--term-air",src)
    plan.write_bytes(public)
    raw = run(c,"--term-witness",cert,src)
    assert raw.startswith(b"push ")
    compare(raw,True)
    run(prover,"prove-term",plan,proof,data=raw)
    src.unlink()
    cert.unlink()
    print(run(prover,"verify-term",plan,proof).decode().strip())
    return public,raw


def bad(text):
    compare(text.encode(),False)
    run(prover,"prove-term",plan,proof,data=text.encode(),reject=True)


with tempfile.TemporaryDirectory() as temp:
    code=Path(temp)/"instructions"
    src,cert,plan,proof=[Path(temp)/s for s in ["test.no","certificate","term.air","term.stark"]]
    source=(examples/"apply.no").read_text()
    ir,ops=prove(source,"apply = f a => f a")
    assert ops==b"push 1\npush 2\napply\n"
    for text in ["", "push 1\n", "push 1\npush 2\n", "apply\n", "push 1\n"*13,
                 "push 2\npush 1\napply\n","push 1\npush 3\napply\n"]:
        bad(text)
    for new in [ir.replace(b"arrow 1",b"arrow 2"),ir.replace(b"goal apply 2",b"goal apply 1"),
                ir.replace(b"NO-TERM-1",b"NO-SEARCH-1")]:
        assert new!=ir
        plan.write_bytes(new)
        compare(ops,False)
        run(prover,"verify-term",plan,proof,reject=True)
    plan.write_bytes(ir)
    blob=proof.read_bytes()
    for v in [blob[:120],blob[:-1],blob[:100]+bytes([blob[100]^1])+blob[101:]]:
        proof.write_bytes(v)
        run(prover,"verify-term",plan,proof,reject=True)

    # Both choices prove the same statement. Only the first matches search order.
    choice="alpha : type\n%synth choose : alpha -> alpha -> alpha"
    p,_=prove(choice,"choose = x y => x")
    q,_=prove(choice,"choose = x y => y")
    assert p==q
    exchange=(examples/"exchange.no").read_text()
    src.write_text(exchange)
    # A weighted draw may select any eta expansion. All replay as LF.
    weighted=["--weight","y=3","--proof"]
    cert.write_bytes(run(c,"--luby","32","--seed","5",*weighted,src))
    run(c,"--verify-proof",cert,src)
    for bits in ("0","10"):
        cert.write_bytes(run(c,"--bits",bits,*weighted,src))
        run(c,"--verify-proof",cert,src)
        run(c,"--term-witness",cert,src,reject=True)
    # The postfix reader needs all three lambdas. Both orders share
    # one statement and produce distinct instruction streams.
    trials=[]
    for bits in ("110","1111"):
        src.write_text(exchange)
        winner=run(c,"--bits",bits,*weighted,src).decode()
        trials.append(prove(exchange,winner))
    assert trials[0][0]==trials[1][0] and trials[0][1]!=trials[1][1]
    offer=(examples/"additive.no").read_text()
    src.write_text(offer)
    witness=run(c,"--proof","--luby","256",src).decode()
    assert "<f x, g x>" in witness
    run(c,"--synth-air",src,reject=True)
    run(c,"--synth-trace",src,reject=True)
    public,ops=prove(offer,witness)
    assert b"with 2 4" in public and ops.endswith(b"pair\n")
    plan.write_bytes(public.replace(b"with 2 4",b"with 4 2"))
    run(prover,"verify-term",plan,proof,reject=True)
    plan.write_bytes(public)
    bad(ops.decode().replace("push 2","push 3"))
    bad("push 1\nfst\n")
    bad("push 1\npair\n")
    swap=(examples/"swap.no").read_text()
    src.write_text(swap)
    solution=run(c,"--proof","--luby","1024",src).decode()
    assert "<snd (x), fst (x)>" in solution
    prove(swap,solution)
    bad("push 1\nfst\npush 1\nfst\npair\n")
    prove("alpha : type\n%synth nested : alpha -o (alpha & alpha) & alpha",
          "nested = x => <<x, x>, x>")
    prove("alpha : type\ncombine : alpha -o alpha -o alpha\n%synth split : alpha -o alpha -o alpha & alpha",
          "split = x y => <combine x y, combine y x>")
    # The two sides are each well typed but leave different residuals.
    bad("push 1\npush 2\npair\n")
    bad("push 1\npush 1\npush 3\napply\napply\npush 2\npair\n")
    prove("alpha : type\nuse : alpha & alpha -o alpha\nignore : alpha & alpha -> alpha\n%synth give : alpha -o alpha",
          "give = x => use <x,x>")
    bad("push 1\npush 1\npair\npush 3\napply\n")
    prove("alpha : type\na : alpha\n%synth free : alpha & alpha","free = <a,a>")
    src.write_text("alpha : type\n%synth large : "+"alpha -o "*18+"alpha & alpha")
    run(c,"--term-air",src,reject=True)
    # Both type-correct wrong moves are caught by resource accounting.
    prove("alpha : type\ndup : alpha -o alpha -o alpha\nignore : alpha -> alpha\n%synth f : alpha -o alpha",
          "f = x => x")
    bad("push 1\npush 1\npush 2\napply\napply\n")
    bad("push 1\npush 3\napply\n")
    prove("alpha : type\nc : alpha\n%synth f : alpha -o alpha","f = x => x")
    bad("push 2\n")
    prove("alpha : type\nstep : alpha -o alpha\nignore : alpha -> alpha\n%synth f : alpha -o alpha",
          "f = x => step (step (step x))")
    bad("push 1\npush 2\napply\npush 3\napply\n")
    # Deep composition exceeds the short search grammar. The witness comes
    # from three independently chosen applications, with no enumeration.
    chain="alpha : type\nbeta : type\ngamma : type\ndelta : type\nf : alpha -o beta\ng : beta -o gamma\nh : gamma -o delta\n%synth r : alpha -o delta"
    prove(chain,"r = x => h (g (f x))")
    src.write_text(chain)
    run(c,"--synth-trace",src,reject=True)
    cert.write_text("r = x => x")
    run(c,"--term-witness",cert,src,reject=True)
    src.write_text((examples/"transpose.no").read_text())
    run(c,"--term-air",src,reject=True)
print(f"Inhabitation: {cases} proofs and {rejects} rejection checks")

if lean:
    print(f"Postfix: {comparisons} validated Lean verdicts")
