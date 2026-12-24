"""Cross-revision replay, independent tiles, and adversarial joins."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

no, prover = [Path(x).resolve() for x in sys.argv[1:]]
examples = Path(__file__).resolve().parents[1]/"examples"
runs = 0


def call(*args, data=b"", jobs=4, reject=False):
    global runs
    runs += 1
    p = subprocess.run(args, input=data, capture_output=True, timeout=60,
                       env={**os.environ, "NO_JOBS":str(jobs)})
    if reject:
        assert p.returncode in (1,2) and not p.stdout, (args,p.returncode,p.stderr[:200])
    else:
        assert p.returncode == 0, (args,p.stderr[:200])
    return p.stdout


def split(data, count):
    assert data.startswith(b"NO-TILES-1\n")
    end = len(b"NO-TILES-1\n")
    for _ in range(count):
        end += data[end]+1
    header = data[:end]
    parts = []
    while end < len(data):
        size = int.from_bytes(data[end:end+4],"little")
        parts.append(data[end:end+4+size])
        end += 4+size
    assert end == len(data)
    return header,parts


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    plan, rows, proof = work/"public.air",work/"record",work/"tiles"
    source=examples/"pythagoras.no"
    air=call(no,"--air","256",source)
    one=call(no,"--air-witness","256",source)
    two=b"$values 15 20 625 225 400 625\n"
    plan.write_bytes(air)
    rows.write_bytes(one+two+two)
    check=call(prover,"replay-air",plan,rows).decode().splitlines()
    assert [line.split("exact_reused=")[1].split()[0] for line in check]==["0","2","10"]
    qs=[int(line.split("q=")[1].split()[0],0) for line in check]
    assert qs[0]!=qs[1]==qs[2] and all(q.bit_length()==254 and q%(1<<128)==1 for q in qs)
    serial=call(prover,"replay-air",plan,rows,jobs=1).decode().splitlines()
    assert [s.split(" chunks=")[0] for s in serial]==[s.split(" chunks=")[0] for s in check]
    for bad in (one.replace(b" 49 ",b" 51 "),one.replace(b" 7 ",b" -7 "),b"$values 1",one+b" 1"):
        rows.write_bytes(bad)
        call(prover,"replay-air",plan,rows,reject=True)
        call(prover,"prove-tiles",plan,proof,data=bad,reject=True)
    rows.write_bytes(one)
    call(prover,"replay-air",plan,rows,jobs=0,reject=True)
    call(prover,"prove-air",plan,proof,data=one,reject=True)
    info=call(prover,"prove-tiles",plan,proof,data=one)
    assert b"10 tiles, 6 public links, max width 94/126" in info,info
    original=proof.read_bytes()
    rows.unlink()
    assert call(prover,"verify-tiles",plan,proof,jobs=1)==info
    call(prover,"prove-tiles",plan,proof,data=two)
    h,a=split(original,6)
    h2,b=split(proof.read_bytes(),6)
    assert h!=h2 and a[0]!=b[0] and len(a)==len(b)==10
    # Both full bundles are valid. Splicing a valid child at the wrong
    # interface must still fail, independent of task scheduling.
    for invalid in (h+b[0]+b"".join(a[1:]), h2+b"".join(a), h+b"".join(reversed(a)),
                    original[:-1],original+b"!",h+b"".join(a[:-1]),b"garbage"):
        proof.write_bytes(invalid)
        call(prover,"verify-tiles",plan,proof,reject=True)
    proof.write_bytes(original)
    plan.write_bytes(air.replace(b"k 24",b"k 26"))
    call(prover,"verify-tiles",plan,proof,reject=True)
    for width in (16,64,128,256,512):
        # A 130-gate dependency chain. A carrying value changes at each
        # gate, so every cut has to transmit the precise shared integer.
        lines=[f"CLANK-NAT-1 {width}","k 1","v"]
        for i in range(1,131):
            lines.extend(["v",f"add {i} 0 {i+1}"])
        plan.write_text("\n".join(lines)+"\n")
        values=("$values "+" ".join(str(i) for i in range(1,132))+"\n").encode()
        rows.write_bytes(values)
        call(prover,"replay-air",plan,rows)
        if width in (16,64):
            call(prover,"prove-tiles",plan,proof,data=values)
            call(prover,"verify-tiles",plan,proof)
    plan.write_text("CLANK-NAT-1 512\nv\nv\nv\nmul 0 1 2\n")
    x=2**255+9
    data=f"$values {x} {x} {x*x}\n".encode()
    assert b"max width 254/254" in call(prover,"prove-tiles",plan,proof,data=data)
    rows.write_bytes(data)
    call(prover,"replay-air",plan,rows)
    rows.write_text(f"$values {2**256} {2**256} 0\n")
    call(prover,"replay-air",plan,rows,reject=True)
    call(prover,"prove-tiles",plan,proof,data=rows.read_bytes(),reject=True)
print(f"Tiles: {runs} checks including parallel replay, cache reuse and rejected proof splices")
