"""Prove, verify and mutate statements. Pass no and no-proof executables."""
from pathlib import Path
import subprocess
import sys
import tempfile

no, bridge = map(lambda s: Path(s).resolve(), sys.argv[1:])
examples = Path(__file__).resolve().parents[1]/"examples"
proofs = 0
negatives = 0


def command(*args, data=b"", reject=False):
    global negatives
    p = subprocess.run(args, input=data, capture_output=True, timeout=30)
    if reject:
        negatives += 1
        assert p.returncode in (1, 2), (args, p.returncode, p.stdout[:120], p.stderr[:120])
    else:
        assert p.returncode == 0, (args, p.stderr[:400])
    return p.stdout


def prove(source, bits):
    global proofs
    proofs += 1
    src.write_text(source)
    public = command(no, "--air", str(bits), src)
    public_path.write_bytes(public)
    witness = command(no, "--air-witness", str(bits), src)
    assert witness.startswith(b"$values ") and b"$values" not in public
    command(bridge, "prove-air", public_path, proof_path, data=witness)
    src.unlink()
    # Verification uses only the public relation and proof.
    command(bridge, "verify-air", public_path, proof_path)
    return public, witness, proof_path.read_bytes()


with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp)/"test.no"
    public_path = Path(tmp)/"public.air"
    proof_path = Path(tmp)/"test.stark"
    py = (examples/"pythagoras.no").read_text()
    plan, assignment, proof = prove(py, 32)
    print("Pythagoras",len(proof),"bytes",assignment.decode().strip())
    assert assignment.split()[1:3] == [b"7",b"24"]
    src.write_text(py.replace("25.", "26."))
    altered = command(no, "--air", "32", src)
    assert altered != plan
    public_path.write_bytes(altered)
    command(bridge, "verify-air", public_path, proof_path, reject=True)
    # A wider bound still contains the assignment but changes the statement.
    public_path.write_bytes(plan.replace(b"k 24\n",b"k 26\n"))
    command(bridge, "verify-air", public_path, proof_path, reject=True)
    public_path.write_bytes(plan)
    for bad in [proof[:-1], b"invalid", proof[:50] + bytes([proof[50]^1]) + proof[51:]]:
        proof_path.write_bytes(bad)
        command(bridge, "verify-air", public_path, proof_path, reject=True)
    for bad in [b"$values 7",assignment+b" 0",assignment.replace(b" 7 ",b" 8 "),
                assignment.replace(b" 625",b" 626"),assignment.replace(b" 7 ",b" -1 ")]:
        command(bridge, "prove-air", public_path, proof_path, data=bad, reject=True)

    for width in [16,32,64,128,256,512]:
        n = (1 << (width//2))-1
        _, values, blob = prove(f"%rule sq : X * X = Y -> square X Y. %query square _ {n*n}.",width)
        assert int(values.split()[1])==n
        print(width,"bits, square proof",len(blob),"bytes")

    n=2**160-1
    prove(f"%rule gap_step : X - 1 = Z -> gap X Z. %query gap {n+1} _.", 176)
    prove(f"%rule inc : X + 1 = Z -> step X Z. %query step {n} _.", 176)
    prove("%rule r : X != 3 -> X <= 5 -> between 3 6 X -> ok X. %query ok _.",16)
    prove("%rule dup : X = 9 -> same X X. %query same _ 9.",16)
    prove("%rule m : X = 7 -> X**2 = Y -> sq X Y. %query sq _ _.",16)
    prove("%rule s : N = X+1 -> next X N. %rule t : next X Y -> next Y Z -> twice X Z. %query twice 8 _.",16)

    # User-defined typed predicates lower from their original conjunction.
    perm = (examples/"sudoku.no").read_text().split("row :")[0]
    prove(perm+"%query perm9 9 8 7 6 5 4 3 2 _.",16)
    prove("inside : nat -> type = x => lt 6 x & lt x 12 & ne x 7. %query inside _.",16)

    # Projection may reject a candidate even when the visible answer fits.
    # A hidden overflow must leave later branches available.
    _, record, _ = prove("%rule step : between 0 1 X -> (65535 + (1-X)) - (1-X) = Y -> step X Y."
                         " %query step _ _.",16)
    assert record.split()[1:3] == [b"1", b"65535"]

    for body in [
        "%rule inv : X / 2 = Y -> half X Y. %query half 4 _.",
        "%rule r : cycle X -> cycle X. %query cycle _.",
        "%rule r : step 1. %rule s : step 2. %query step _.",
        "%query all between 0 3 _.",
        "%query between 0 65536 _.",
        "%query length [_,_] _.",
        "%query unknown _.",
    ]:
        src.write_text(body)
        command(no,"--air","16",src,reject=True)
    for body in [
        "%rule r : X + 1 = Y -> f X Y. %query f 65535 _.",
        "%rule r : X - 1 = Y -> f X Y. %query f 0 _.",
        "%rule r : X * X = 10 -> f X. %query f _.",
    ]:
        src.write_text(body)
        command(no,"--air-witness","16",src,reject=True)

    # Check the actual limb equations at the two distinct wrap boundaries.
    for spec, values in [
        ("32\nv\nv\nv\nmul 0 1 2","65536 65536 0"),
        ("64\nv\nv\nv\nmul 0 1 2","4294967296 4294967296 4294967295"),
        ("64\nv\nv\nv\nadd 0 1 2","18446744073709551615 1 0"),
        ("16\nv\nv\nlt 0 1","5 5"),
        ("32\nv\nv\nle 1 0","0 65536"),
        ("16\nv\nv\nne 0 1","2 2"),
        ("16\nv\nv\nadd 0 1 7","1 1"),
    ]:
        public_path.write_text("NO-NAT-1 "+spec+"\n")
        command(bridge,"prove-air",public_path,proof_path,data=("$values "+values).encode(),reject=True)
print(f"PASS: {proofs} proofs and {negatives} negative controls")
