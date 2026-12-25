"""Give the compiled Lean verifier fresh native proofs, then cross the inputs."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("usage: lean_projection.py NO_REPLAY NO_LEAN_PROJECTION")

replay, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def produce(*args):
    return subprocess.check_output([replay, *args], text=True, timeout=30).strip()


def verify(*args, reject=False):
    # No producer or verification utility is available on the search path.
    p = subprocess.run([lean, "--verify-projection", *args], env={"PATH": ""},
                       capture_output=True, text=True, timeout=30)
    if reject:
        assert p.returncode == 1 and not p.stdout, p
    else:
        assert p.returncode == 0 and "linked projection" in p.stdout, p


with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    plan, full, compact, nonce, other, damaged = (
        folder / name for name in ["plan", "full", "compact", "nonce", "other", "damaged"])
    # One retained product, one fresh sum and one exact side comparison.
    source = "NO-NAT-1 16\nv\nv\nv\nmul 0 0 1\nadd 1 1 2\nlt 0 2\n"
    plan.write_text(source)
    full.write_text("$values 2 4 8\n")
    compact.write_text(produce("--boundary", plan, full) + "\n")
    pin = produce("--commit", plan, full, nonce)
    claims = []
    for name, flags in [("residual", []), ("expanded", ["--expanded"])]:
        proof = folder / name
        public = produce("--prove-fri", *flags, pin, plan, full, nonce, proof)
        claims.append((public, proof))
        for opening in [full, compact]:
            verify(pin, plan, opening, nonce, public, proof)
        data = proof.read_bytes()
        for bad in [data[:-1], data + b"\0", data[:-1] + bytes([data[-1] ^ 1])]:
            damaged.write_bytes(bad)
            verify(pin, plan, full, nonce, public, damaged, reject=True)

    # The two layouts here share the same padded size.
    (public, proof), (expanded, control) = claims
    verify(pin, plan, full, nonce, public, control, reject=True)
    verify(pin, plan, full, nonce, expanded, proof, reject=True)
    verify(pin, plan, full, nonce, public + "0", proof, reject=True)
    verify(("1" if pin[0] == "0" else "0") + pin[1:], plan, full, nonce, public, proof,
           reject=True)
    # Keep the assignment legal under both plans, and the next assignment legal
    # under this plan. The integer commitment still distinguishes them.
    other.write_text(source.replace("lt", "le"))
    verify(pin, other, full, nonce, public, proof, reject=True)
    other.write_text("$values 3 9 18\n")
    verify(pin, plan, other, nonce, public, proof, reject=True)
    other.write_bytes(nonce.read_bytes() + b"\0")
    verify(pin, plan, full, other, public, proof, reject=True)

print("Lean accepted both native layouts and openings and rejected changed inputs and proofs")
