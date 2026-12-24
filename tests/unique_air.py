"""Exercise both the certificate and the public STARK binding."""
from pathlib import Path
import subprocess
import sys
import tempfile

c, bridge = [Path(x).resolve() for x in sys.argv[1:]]
example=Path(__file__).resolve().parents[1]/"examples"/"sudoku.clues"
puzzle="".join(example.read_text().split())
count=0


def run(*argv, data=b"", reject=False):
    global count
    count+=1
    p=subprocess.run(argv,input=data,capture_output=True,timeout=60)
    if reject:
        assert p.returncode in (1,2) and not p.stdout,(p.stdout,p.stderr)
    else:
        assert p.returncode==0,(argv,p.stderr)
    return p.stdout


with tempfile.TemporaryDirectory() as d:
    proof=Path(d)/"uniqueness.stark"
    clues=Path(d)/"input"
    cert=run(c,"--unique",example)
    run(bridge,"prove-unique",example,proof,data=cert)
    original=proof.read_bytes()
    assert len(original)>81
    assert run(bridge,"verify-unique",example,proof).startswith(b"verified unique solution")
    solved=cert.split()[1].decode()
    # Removing a clue preserves the witness grid, but changes the statement.
    for changed in [puzzle.replace("3","0",1),solved,"0"*81]:
        clues.write_text(changed)
        run(bridge,"verify-unique",clues,proof,reject=True)
    for bad in [original[:-10],bytes(81)+original[81:],original[:200]+bytes([original[200]^1])+original[201:]]:
        proof.write_bytes(bad)
        run(bridge,"verify-unique",example,proof,reject=True)
    lines=cert.splitlines()
    for bad in [b"\n".join([lines[0],*reversed(lines[1:-1]),lines[-1]]),
                cert.replace(b"force",b"split",1),cert.replace(lines[1],b"force 500",1),
                cert.replace(lines[1],lines[2],1),b"\n".join(lines[:-2]+[b"done"]),
                cert+b"extra"]:
        run(bridge,"prove-unique",example,proof,data=bad,reject=True)
    for grid in ["0"*81, "000004320200100080051020000000007600004892050700001032000000403072009508000040000"]:
        clues.write_text(grid)
        body=run(c,"--unique",clues)
        run(bridge,"prove-unique",clues,proof,data=body,reject=True)
    # Boundary conditions and short traces.
    for blanks in (0,1,7,8):
        clues.write_text("0"*blanks+solved[blanks:])
        body=run(c,"--unique",clues)
        run(bridge,"prove-unique",clues,proof,data=body)
        run(bridge,"verify-unique",clues,proof)
print(f"Uniqueness AIR: {count} checks, {len(original)} bytes vs {len(cert)} bytes for direct replay")
