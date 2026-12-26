"""Independent big-integer oracle for the public, late-field replay command."""
from hashlib import shake_256
from pathlib import Path
import os
import random
import subprocess
import sys
import tempfile

no, replay = [Path(arg).resolve() for arg in sys.argv[1:3]]
lean = Path(sys.argv[3]).resolve() if len(sys.argv)==4 else None
streams=0
sample = Path(__file__).resolve().parents[1]/"examples"/"pythagoras.no"
rng = random.Random(0x5151)


def run(path, records, jobs=1, bad=False):
    p = subprocess.run([replay,path,records],env={**os.environ,"NO_JOBS":str(jobs)},
                       capture_output=True, text=True, timeout=45)
    if bad:
        assert p.returncode == 1 and not p.stdout, (p.returncode,p.stdout,p.stderr)
    else:
        assert p.returncode == 0,p.stderr
        assert p.stdout.startswith("exact replay")
    return [dict(x.split("=",1) for x in line.split() if "=" in x)
            for line in p.stdout.splitlines()]


def check(row, wires):
    global streams
    pairs=[]
    root=bytes.fromhex(row["root"])
    nonce=int(row["attempts"])
    for index in range(nonce):
        data=shake_256(b"No/projection/254/v1"+root+index.to_bytes(4,"little")).digest(32)
        k=(int.from_bytes(data[:16],"little")&((1<<126)-1)) | (1<<125) | 1
        q=(k<<128)+1
        a=int.from_bytes(data[16:],"little")
        pairs.append(data.hex()+'\n')
        passes=a>=2 and pow(a,(q-1)//2,q)==q-1
        assert passes==(index==nonce-1)
    assert int(row["q"],0)==q and q.bit_length()==254
    if lean:
        path=Path(tmp)/"candidates"
        def validate(text,accept):
            path.write_text(text)
            check=subprocess.run([lean,"--candidates",path],capture_output=True,text=True,timeout=30)
            assert check.returncode==(0 if accept else 1),(check.returncode,check.stderr)
            if not accept:
                assert not check.stdout
            return check.stdout
        text="".join(pairs)
        expected=f"attempts={nonce} q={q} root={pow(a,k,q)}\n"
        assert validate(text,True)==expected
        if streams==0:
            assert validate(text+pairs[-1],True)==expected
            assert validate(pairs[-1]*2,True)==expected.replace(f"attempts={nonce}","attempts=1")
            validate("".join(pairs[:-1]),False)
            for invalid in ["", "xx"*32, "0"*63, "0"*65, "0"*64,
                            k.to_bytes(16,"little").hex()+"01"+"00"*15]:
                validate(invalid+"\n",False)
            validate(("0"*64+"\n")*100001,False)
            # Every choice of the four forgotten bits gives the same modulus.
            for high in range(8):
                for low in range(2):
                    w=(k & ((1<<125)-2)) | (high<<125) | low
                    candidate=w.to_bytes(16,"little")+a.to_bytes(16,"little")
                    assert validate(candidate.hex()+"\n",True)==expected.replace(
                        f"attempts={nonce}","attempts=1")
        streams+=1
    # Compute the first nonconstant coefficient by the definition of
    # interpolation, independently of the Rust butterfly implementation.
    n=1<<max(1,(len(wires)-1).bit_length())
    inverse=pow(a,-((q-1)//n),q)
    coeff=sum(x*pow(inverse,i,q) for i,x in enumerate(wires))*pow(n,-1,q)%q
    assert int(row["coeff1"],0)==coeff
    z=int(row["z"],0)
    stream=shake_256(b"No/column-link/v1"+root+bytes.fromhex(row["column"]))
    for pos in range(1,100):
        candidate=int.from_bytes(stream.digest(32*pos)[-32:],"little") & ((1<<254)-1)
        if 0<candidate<q and pow(candidate,n,q)!=1:
            assert z==candidate
            break
    else:
        raise AssertionError("link challenge was not found")
    # Direct multilinear basis at the derived coordinates. The Rust
    # implementation uses repeated folds over adjacent pairs.
    coords=[]
    scale=1
    for j in range(n.bit_length()-1):
        power=pow(z,1<<j,q)
        scale=scale*(1+power)%q
        coords.append(power*pow(1+power,-1,q)%q)
    mle=0
    for i,x in enumerate(wires):
        basis=1
        for j,r in enumerate(coords):
            basis=basis*(r if i>>j&1 else 1-r)%q
        mle=(mle+x*basis)%q
    assert scale==int(row["scale"],0) and mle==int(row["mle"],0)
    fingerprint=sum(x*pow(z,i,q) for i,x in enumerate(wires))%q
    assert fingerprint==scale*mle%q==int(row["fingerprint"],0)


with tempfile.TemporaryDirectory() as tmp:
    plan=Path(tmp)/"plan"
    records=Path(tmp)/"input"
    plan.write_bytes(subprocess.check_output([no,"--air","256",sample]))
    first=subprocess.check_output([no,"--air-witness","256",sample])
    other=b"$values 15 20 625 225 400 625\n"
    records.write_bytes(first+other+other)
    rows=run(plan,records)
    parallel=run(plan,records,jobs=4)
    for a,b in zip(rows,parallel,strict=True):
        a.pop("chunks")
        b.pop("chunks")
        assert a==b
    check(rows[0],[7,24,25,1,24,625,49,576,625])
    check(rows[1],[15,20,25,1,24,625,225,400,625])
    assert rows[0]["q"]!=rows[1]["q"]==rows[2]["q"]
    assert [x["exact_reused"] for x in rows]==["0","2","10"]
    records.write_bytes(first+other.replace(b" 225 ",b" 224 "))
    run(plan,records,bad=True)

    # The verifier supplies the prior root. The prover supplies an opening
    # and column independently. A matched pair from another run must fail.
    nonce, nonce2, trace = (Path(tmp)/name for name in ["nonce", "nonce2", "trace"])

    def command(*args, error=None):
        r=subprocess.run([replay,*args],capture_output=True,text=True,timeout=20)
        if error:
            allowed=(error,) if isinstance(error,str) else error
            assert r.returncode==1 and not r.stdout and any(e in r.stderr for e in allowed),(r.stderr,r.stdout)
        else:
            assert r.returncode==0,r.stderr
        return r.stdout

    records.write_bytes(first)
    root=command("--commit",plan,records,nonce).strip()
    assert len(root)==64 and nonce.stat().st_size==32 and nonce.stat().st_mode & 0o077 == 0
    command("--commit",plan,records,nonce,error="cannot create fresh")

    # Public integer verification needs only the pinned opening. Neither
    # a field column nor a proof exists yet.
    boundary=Path(tmp)/"exact-boundary"
    boundary.write_text(command("--boundary",plan,records))
    for record in [records,boundary]:
        report=command("--verify-exact",root,plan,record,nonce)
        assert report=="verified pinned integer opening, all integer gates checked exactly\n"
        command("--verify-exact","0"*64,plan,record,nonce,error="commitment mismatch")
    command("--verify-exact","A"*64,plan,records,nonce,error="noncanonical integer commitment")
    boundary.write_text("$boundary 07 24\n")
    command("--verify-exact",root,plan,boundary,nonce,error="noncanonical boundary value")
    short_nonce=Path(tmp)/"short-nonce"
    short_nonce.write_bytes(nonce.read_bytes()[:-1])
    command("--verify-exact",root,plan,records,short_nonce,error="expected 32 nonce bytes")

    def export(secret):
        data=command("--trace",plan,records,secret)
        trace.write_text(data)
        return data
    def verify(error=None):
        return command("--verify-link",root,plan,records,nonce,trace,error=error)

    # The FRI sub-verifier receives no plan, nonce, trace or witness.
    # Run in a fresh directory and remove all the prover inputs first.
    with tempfile.TemporaryDirectory() as empty:
        fri=Path(empty)/"fri"
        public=command("--prove-fri",root,plan,records,nonce,fri).strip()
        # The two witness squares and the final equality remain. The
        # constant square and sum can be replayed from their inputs.
        assert public.startswith("NO-FRI-5:3:16:512:"), public
        linked=command("--verify-projection",root,plan,records,nonce,public,fri)
        assert "linked projection with full integer opening" in linked
        # Both plans accept the same assignment and have identical ring rows.
        # Only the linked check receives the plan whose bytes must match ROOT.
        alternate=Path(tmp)/"alternate-plan"
        alternate.write_text(plan.read_text().replace("lt 0 1","le 0 1"))
        run(alternate,records)
        command("--verify-exact",root,alternate,records,nonce,error="commitment mismatch")
        command("--verify-projection",root,alternate,records,nonce,public,fri,
                error="integer commitment mismatch")
        # Four live rows fit exactly the same padded domain as three.
        wrong_count=public.replace(":3:",":4:")
        command("--verify-projection",root,plan,records,nonce,wrong_count,fri,
                error="wrong public trace length")
        # Modify one canonical out-of-domain opening and keep the roots.
        raw=fri.read_bytes()
        changed_cell=int(raw[:32]==bytes(32)).to_bytes(32,"little")
        fri.write_bytes(changed_cell+raw[32:])
        command("--verify-projection",root,plan,records,nonce,public,fri,
                error="out-of-domain opening disagrees")
        fri.write_bytes(raw)
        # Reseal a different valid record, then try to reuse the first proof.
        records.write_bytes(other)
        other_nonce=Path(tmp)/"other-nonce"
        pin=command("--commit",plan,records,other_nonce).strip()
        command("--verify-projection",root,plan,records,other_nonce,public,fri,
                error="integer commitment mismatch")
        # The second root also selects a different field. An old opening
        # can exceed its modulus and fail canonical decoding even earlier.
        command("--verify-projection",pin,plan,records,other_nonce,public,fri,
                error=("noncanonical field cell","out-of-domain opening disagrees"))
        records.write_bytes(first)
        witness=[(f,f.read_bytes()) for f in [plan,records,nonce]]
        for f,_ in witness:
            f.unlink()
        def sampled(statement,expected,digest=root):
            r=subprocess.run([replay,"--verify-fri",digest,statement,fri],
                             capture_output=True,cwd=empty,timeout=10)
            assert r.returncode==expected,(r.stdout,r.stderr)
            if expected==0:
                assert b"FRI transcript only" in r.stdout
                assert b"no plan or integer opening" in r.stdout
            else:
                assert not r.stdout
        sampled(public,0)
        sampled(public,1,pin)  # The supplied root still matters to the transcript.
        for changed in [wrong_count, public.replace(":3:",":03:"), public.replace("NO-FRI-5:3","NO-FRI-4"),
                        public.replace(":512:",":64:"),public.replace(":16:",":12:"),
                        public.replace(":16:",":016:"),public+"0",public[:-64]+"0"*64]:
            sampled(changed,1)
        payload=fri.read_bytes()
        for bad in [payload[:-1],payload+b"x",b"",bytes([255])*len(payload),
                    payload[:64]+bytes([payload[64]^1])+payload[65:],
                    payload[:-32]+bytes([255])*32]:
            fri.write_bytes(bad)
            sampled(public,1)
        for f,bytes_ in witness:
            f.write_bytes(bytes_)
    data=export(nonce)
    header,*cells=data.splitlines()
    tag,pin,q,count=header.split()
    assert tag=="NO-TRACE-1" and pin==root and count=="9"
    assert [int(x,16) for x in cells]==[7,24,25,1,24,625,49,576,625]
    assert f"q={q}" in verify()
    records.write_bytes(first.replace(b" 7 ", b" 0007 "))
    verify()
    records.write_bytes(first)
    for changed in [data.replace(q,"0x01"), data.replace(root,"0"*64),
                    data[:-1],data+"0\n",data.replace(cells[0],cells[1]),
                    data.replace(cells[0],f"{int(q,0)+7:064x}")]:
        trace.write_text(changed)
        verify("mismatched wire column")
    root2=command("--commit",plan,records,nonce2).strip()
    assert root!=root2
    assert export(nonce2)!=data
    verify("mismatched wire column")
    command("--verify-exact",root,plan,records,nonce2,error="commitment mismatch")
    command("--verify-link",root,plan,records,nonce2,trace,error="commitment mismatch")
    command("--verify-link",root2,plan,records,nonce2,trace)
    records.write_bytes(other)
    export(nonce)
    verify("commitment mismatch")
    records.write_bytes(first+other)
    command("--verify-exact",root,plan,records,nonce,error="exactly one revision")
    command("--trace",plan,records,nonce,error="exactly one revision")
    records.write_bytes(first)
    trace.write_text(data)
    plan.write_text(plan.read_text().replace("lt 0 1","le 0 1"))
    verify("commitment mismatch")

    # Matching commitments are insufficient if the frozen equations fail.
    for op in ["lt 0 1", "ne 0 1", "mul 0 1 2"]:
        plan.write_text(f"NO-NAT-1 512\nv\nv\nv\n{op}\n")
        records.write_text("$values 4 4 17\n")
        fresh=Path(tmp)/op[:2]
        bad=command("--commit",plan,records,fresh).strip()
        command("--verify-exact",bad,plan,records,fresh,error="incorrect "+op.split()[0])
        export(fresh)
        command("--verify-link",bad,plan,records,fresh,trace,error="incorrect")
    # The combined verifier checks comparisons separately from ring rows.
    plan.write_text("NO-NAT-1 256\nv\nk 1\nlt 1 0\neq 1 1\n")
    records.write_text("$values 1\n")
    side=Path(tmp)/"side-nonce"
    pin=command("--commit",plan,records,side).strip()
    empty_proof=Path(tmp)/"empty-fri"
    empty_proof.write_bytes(b"")
    command("--verify-projection",pin,plan,records,side,public,empty_proof,error="incorrect lt")

    # The same equations in two orders have different legal cuts. A
    # comparison reads a wire even though it emits no arithmetic row.
    header="NO-NAT-1 16\nv\nk 3\nv\nv\n"
    definitions="add 0 0 2\nmul 1 2 3\n"
    comparison="lt 2 3\n"
    records.write_text("$values 2 4 12\n")
    for case, (order, rows) in enumerate([(definitions+comparison, 0),
                                         (comparison+definitions, 2),
                                         (definitions+comparison+definitions, 2)]):
        plan.write_text(header+order)
        secret,proof=Path(tmp)/f"order-nonce{case}",Path(tmp)/f"order-fri{case}"
        pin=command("--commit",plan,records,secret).strip()
        opening=(pin,plan,records,secret)
        statement=command("--prove-fri",*opening,proof).strip()
        assert statement.startswith(f"NO-FRI-5:{rows}:8:512:"),statement
        command("--verify-projection",*opening,statement,proof)
        command("--verify-fri",pin,statement,proof)
        if rows == 0:
            empty_statement = statement

    # Recompute the commitment after changing just one omitted definition.
    # A verifier must check it exactly, before inspecting the sampled proof.
    plan.write_text(header+definitions+comparison)
    for bad_values,op in [("2 5 15","add"),("2 4 13","mul")]:
        records.write_text(f"$values {bad_values}\n")
        secret=Path(tmp)/f"bad-{op}"
        pin=command("--commit",plan,records,secret).strip()
        command("--verify-projection",pin,plan,records,secret,empty_statement,empty_proof,
                error=f"incorrect {op}")

    # A comparison-only plan has no original ring trace to reduce.
    plan.write_text(header+comparison)
    records.write_text("$values 2 4 12\n")
    secret,proof=Path(tmp)/"compare-nonce",Path(tmp)/"compare-fri"
    pin=command("--commit",plan,records,secret).strip()
    command("--prove-fri",pin,plan,records,secret,proof,error="at least one ring gate")
    assert not proof.exists()

    # Exercise actual sampling on a larger extension domain. Both the
    # source table and the mixed column have nontrivial authentication paths.
    plan.write_text("NO-NAT-1 512\nv\nv\nv\n"+"mul 0 1 2\nadd 0 1 2\n"*128)
    records.write_text("$values 2 2 4\n")
    big_secret=Path(tmp)/"big-secret"
    big_proof=Path(tmp)/"big-fri"
    pin=command("--commit",plan,records,big_secret).strip()
    stmt=command("--prove-fri",pin,plan,records,big_secret,big_proof).strip()
    # A nonlinear definition cuts the affine region. Later uses cannot
    # redefine its destination, even when they happen to compute the same value.
    assert stmt.startswith("NO-FRI-5:256:1024:512:"),stmt
    command("--verify-projection",pin,plan,records,big_secret,stmt,big_proof)
    # Even when no rows are omitted the layout belongs to the public claim.
    # Replacing only its designation must fail on both checking paths.
    relabeled=stmt.replace("NO-FRI-5:256","NO-FRI-4")
    for verify in (("--verify-fri",pin),("--verify-projection",pin,plan,records,big_secret)):
        bad=subprocess.run([replay,*verify,relabeled,big_proof],capture_output=True,timeout=20)
        assert bad.returncode==1 and not bad.stdout,bad
    raw=big_proof.read_bytes()
    big_proof.write_bytes(raw[:-1]+bytes([raw[-1]^1]))
    command("--verify-projection",pin,plan,records,big_secret,stmt,big_proof,
            error="Merkle authentication failed")
    # Reconstruct a wide reduction from the emitted modulus independently.
    plan.write_text("NO-NAT-1 512\nv\nv\nlt 0 1\n")
    records.write_text(f"$values 0 {2**512-1}\n")
    wide=Path(tmp)/"wide"
    pin=command("--commit",plan,records,wide).strip()
    header,zero,reduced=export(wide).splitlines()
    assert int(zero,16)==0 and int(reduced,16)==(2**512-1)%int(header.split()[2],0)
    command("--verify-link",pin,plan,records,wide,trace)
    records.write_text(f"$values 0 {2**512}\n")
    command("--commit",plan,records,Path(tmp)/"too-big",error="exceeds statement width")

    for width,op,b in [(512,"mul 0 1 2",1024),(256,"mul 0 1 2",512),
                       (112,"mul 0 1 2",224),(256,"add 0 1 2",257),
                       (256,"eq 0 1",256),(512,"lt 0 1",0)]:
        plan.write_text(f"NO-NAT-1 {width}\nv\nv\nv\n{op}\n")
        for t in [1,2**20,2**64-1]:
            result=command("--bounds",plan,str(t))
            d=max(0,(b-1)//253)
            assert f"B={b} bad_primes={d} roots={t} " in result
            assert f"upper={t*100000*d}/{2**124}\n" in result
    command("--bounds",plan,"0",error="positive")

    # A retained product alone does not constrain its square. An exact
    # literal comparison can narrow subsequent uses of that same product.
    plan.write_text("NO-NAT-1 512\n"+"v\n"*5+"k 256\n"
                    "mul 0 1 2\nmul 2 2 3\nlt 2 5\nmul 2 2 4\n")
    lines=command("--magnitudes",plan).splitlines()
    assert lines[0]=="exact_dag assumes=bounded_inputs,exact_definitions,prior_literal_comparisons"
    square=(2**512-1)**2
    assert lines[3]==f"wire=2 source=ProductCut bits={square.bit_length()} limit_bits=8 limit_gate=2"
    assert lines[4]==f"wire=3 source=ProductCut bits={(square**2).bit_length()}"
    assert lines[5]==f"wire=4 source=ProductCut bits={(255**2).bit_length()}"
    records.write_text(f"$boundary {2**512-1} {2**512-1}\n")
    command("--commit",plan,records,Path(tmp)/"too-wide",error="overflow reconstructing wire")
    plan.write_text("NO-NAT-1 512\nv\n"+"".join(f"v\nmul {i} {i} {i+1}\n" for i in range(23)))
    command("--magnitudes",plan,error="magnitude exponent overflow")

    plan.write_text("NO-NAT-1 512\nv\nv\nv\nv\nv\nmul 0 1 2\nadd 2 3 4\n")
    vectors=[]
    for size in [1,32,63,64,127,128,129,191,192,253,254,255,256]:
        for i in range(2):
            a=(1<<size)-1 if i==0 else rng.getrandbits(size)
            b=rng.getrandbits(size)
            c=rng.getrandbits(253)
            vectors.append([a,b,a*b,c,a*b+c])
    records.write_text("".join("$values "+" ".join(map(str,v))+"\n" for v in vectors))
    results=run(plan,records)
    for row,values in zip(results,vectors,strict=True):
        check(row,values)
    changed=plan.read_text().replace("mul 0 1","mul 1 0")
    plan.write_text(changed)
    assert run(plan,records)[0]["root"]!=results[0]["root"]
    # A completely full trace cannot donate blinding rows. Reserve
    # independently of radix-two alignment and keep query inputs fixed.
    plan.write_text("NO-NAT-1 64\nv\nk 0\n"+"add 0 1 0\n"*8)
    records.write_text("$values 7\n")
    def audit(n):
        raw=subprocess.check_output([replay,"--audit-padding",str(n),plan,records],text=True)
        return dict(item.split("=",1) for item in raw.split() if "=" in item)
    ordinary=audit(0)
    assert ordinary==audit(0) and ordinary["domain"]=="8" and ordinary["folds"]=="4"
    a,b=audit(1),audit(1)
    assert a["domain"]=="16" and a["alignment_rows"]=="7" and a["random_rows"]=="1"
    assert a["q"]==b["q"] and a["root"]==b["root"] and a["quotient"]!=b["quotient"]
    assert a["root"]!=ordinary["root"]
    assert a["folds"]=="5" and a["fold_digest"]!=b["fold_digest"]
    for n in (2,3,7,8,11,16,31,32,43):
        plan.write_text("NO-NAT-1 64\nv\nk 0\n"+"add 0 1 0\n"*n)
        row=audit(2)
        size=int(row["domain"])
        assert size==1<<(n+1).bit_length()
        assert int(row["folds"])==(2*size-3).bit_length()
    assert subprocess.run([replay,"--audit-padding","4097",plan,records],capture_output=True).returncode==1
if lean:
    assert streams==28,streams
    print("Lean selection: 28 first-witness streams, rejection controls, moduli and roots agreed")
print("Late field: 28 independent prime, Fourier and column-link checks, exact rejection, parallel replay, root binding, trace mutations, projection bounds and linked FRI")
