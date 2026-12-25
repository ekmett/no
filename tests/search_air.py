"""Check the short-search STARK against ordinary LF elaboration and replay."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

c, prover = [Path(x).resolve() for x in sys.argv[1:]]
examples = Path(__file__).resolve().parents[1] / "examples"
cases = 0
rejects = 0


def run(*argv, data=b"", reject=False):
    global rejects
    p = subprocess.run(argv, input=data, capture_output=True, timeout=40)
    if reject:
        rejects += 1
        assert p.returncode in [1, 2] and not p.stdout, (argv,p.stdout,p.stderr[:300])
    else:
        assert p.returncode == 0, (argv,p.returncode,p.stderr[:400])
    return p.stdout


def check(program):
    global cases
    cases += 1
    src.write_text(program)
    ir = run(c, "--synth-air", src)
    plan.write_bytes(ir)
    trace = run(c, "--synth-trace", src)
    actual = run(c, "--proof", src)
    generated = run(prover, "prove-search", plan, proof, data=trace)
    assert generated==actual, (generated,actual)
    result = run(prover, "verify-search", plan, proof)
    assert result==actual
    text.write_bytes(result)
    run(c,"--verify-proof",text,src)
    blob = proof.read_bytes()
    assert int.from_bytes(blob[:4],"little")+1==len(trace.splitlines())
    return ir, trace, blob


with tempfile.TemporaryDirectory() as d:
    src,plan,proof,text = [Path(d)/s for s in ("goal.no","goal.air","run.stark","proposal")]
    goal=(examples/"apply.no").read_text()
    ir,trace,blob=check(goal)
    assert trace==b"1 0 0 0\n2 0 0 0\n1 1 0 0\n1 2 0 0\n2 1 0 1\n"
    print("application",len(blob),"bytes,",len(trace.splitlines()),"attempts")
    lines=trace.splitlines(keepends=True)
    for bad in [trace[8:], trace[:-8], trace.replace(b"1 1 0 0",b"1 0 1 0"),
                trace.replace(b"2 0 0 0",b"1 0 0 0"),trace.replace(b"1 2 0 0",b"1 2 0 1"),
                b"".join([lines[0],lines[2],lines[1],*lines[3:]]),trace[:-2]+b"0\n",
                b"2 1 0 1\n",trace+lines[-1]]:
        run(prover,"prove-search",plan,Path(d)/"invalid",data=bad,reject=True)
    for bad in [ir.replace(b"arg x 1",b"arg x 2"),ir.replace(b"goal apply",b"goal changed"),
                ir.replace(b"arrow 1",b"arrow 2"),ir.replace(b"arg x 1 1",b"arg x 1 2")]:
        assert bad!=ir
        plan.write_bytes(bad)
        run(prover,"verify-search",plan,proof,reject=True)
    plan.write_bytes(ir)
    for bad in [blob[:-1], (3).to_bytes(4,"little")+blob[4:],blob[:100]+bytes([blob[100]^1])+blob[101:]]:
        proof.write_bytes(bad)
        run(prover,"verify-search",plan,proof,reject=True)

    _,tr,_=check("alpha : type. %synth choose : alpha -> alpha -> alpha.")
    assert tr==b"1 0 0 1\n"
    # Both x and y typecheck, so claiming that the second one was first must fail.
    run(prover,"prove-search",plan,proof,data=b"1 0 0 0\n2 0 0 1\n",reject=True)
    _,tr,_=check("alpha : type. %synth mustUse : alpha -o alpha -> alpha.")
    assert tr==b"1 0 0 0\n2 0 0 1\n"
    _,tr,_=check("alpha : type. beta : type. %synth combine : (alpha -o alpha -o beta) -o alpha -o alpha -o beta.")
    assert tr.endswith(b"3 1 1 0\n3 1 2 1\n")
    print("two arguments",len(tr.splitlines()),"attempts")
    check("alpha : type. beta : type. z : alpha. f : alpha -o beta. %synth app : beta.")
    check("alpha : type. a : alpha. %synth ex : alpha.")
    check("alpha : type. beta : type. take : alpha -> beta. use : alpha -o beta. %synth f : alpha -o beta.")
    for q,r in product(("->","-o"),repeat=2):
        check(f"alpha : type. beta : type. f : alpha {q} beta {r} alpha. %synth s : alpha {q} beta {r} alpha.")
    for invalid in [(examples/"transpose.no").read_text(),
                    "alpha : type. a : alpha. x = a. %synth f : alpha.",
                    "alpha : type. %synth f : alpha -o alpha & alpha.",
                    "alpha : type. %synth f : alpha -o alpha. %synth g : alpha -o alpha.",
                    "alpha : type. beta : alpha -> type. %synth f : pi (1 x : alpha). beta x."]:
        src.write_text(invalid)
        run(c,"--synth-air",src,reject=True)
    src.write_text("alpha : type. beta : type. %synth f : alpha -o beta.")
    run(c,"--synth-air",src)
    run(c,"--synth-trace",src,reject=True)
print(f"Search: {cases} verified runs and {rejects} negative controls")
