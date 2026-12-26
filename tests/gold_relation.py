"""Cross-check Rust and Lean Goldilocks writers using only public files at verification."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


if not __debug__ or len(sys.argv) != 4:
    raise SystemExit("usage: gold_relation.py NO NO_GOLD NO_LEAN_PROJECTION")

no, gold, lean = (Path(arg).resolve() for arg in sys.argv[1:])
repo = Path(__file__).resolve().parents[1]
triangle = (repo / "examples/pythagoras.no").read_text()
local = (repo / "tests/fixtures/triangle-locals.no").read_text()


def prove(folder, mode, query, values):
    source, plan, record, proof = (folder / name for name in ("source", "plan", "values", "proof"))
    source.write_text(query)
    plan.write_bytes(subprocess.check_output([no, "--air", "256", source], timeout=30))
    record.write_text(values)
    subprocess.run([gold, "prove", mode, plan, record, proof], check=True, timeout=120)
    record.unlink()
    return source, plan, proof


def issue(folder, mode, proof, *, reject=False):
    # Only a successful padded attempt needs to build all five tables.
    timeout = 240 if mode == "padded" else 120
    run = subprocess.run([lean, "--prove-gold", mode, "plan", "values", proof.name],
                         cwd=folder, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                         capture_output=True, text=True, timeout=30 if reject else timeout, umask=0)
    if reject:
        assert run.returncode == 1 and not run.stdout, run
    else:
        assert run.returncode == 0 and not run.stderr, run
    assert "$values" not in run.stdout + run.stderr, run


def prove_in_lean(folder, mode, proof):
    # A valid second witness must never replace the first proof.
    record = folder / "values"
    witness = "$values 15 20 625 225 400 625\n"
    record.write_text(witness)
    original = proof.read_bytes()
    issue(folder, mode, proof, reject=True)
    assert proof.read_bytes() == original
    proof.unlink()
    if os.name == "posix":
        proof.symlink_to("absent")
        issue(folder, mode, proof, reject=True)
        assert proof.is_symlink() and not proof.exists()
        proof.unlink()
    # Refusals must leave the destination free for a valid proof.
    for path, limit in [(folder / "plan", 256*1024), (record, 1024*1024)]:
        valid = path.read_bytes()
        for bad in (b"\xff", valid.ljust(limit + 1, b" ")):
            path.write_bytes(bad)
            issue(folder, mode, proof, reject=True)
            assert not proof.exists()
        path.write_bytes(valid)
    record.write_text("$boundary 15 20\n")
    issue(folder, mode, proof, reject=True)
    assert not proof.exists()
    record.write_text("$values 15 20 625 225 400 624\n")
    issue(folder, mode, proof, reject=True)
    assert not proof.exists() and not proof.is_symlink()
    record.write_text(witness)
    issue(folder, mode, proof)
    if os.name == "posix":
        assert proof.stat().st_mode & 0o777 == 0o600
    # Remove the witness before checking the new proof in either reader.
    record.unlink()
    subprocess.run([gold, "verify", mode, "plan", "proof"], cwd=folder, check=True,
                   stdin=subprocess.DEVNULL, timeout=120)


def verify(folder, mode, *, reject=False, linked=True):
    files = ["plan", "proof", "source"] if linked else ["plan", "proof"]
    assert sorted(p.name for p in folder.iterdir()) == files
    args = ["--verify-gold-relation", mode, "source"] if linked else ["--verify-gold", mode]
    run = subprocess.run([lean, *args, "plan", "proof"],
                         cwd=folder, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                         capture_output=True, text=True, timeout=120)
    if reject:
        assert run.returncode == 1 and not run.stdout, run
    else:
        assert run.returncode == 0 and not run.stderr, run
        if linked:
            assert "some assignment" in run.stdout and "bounded source query" in run.stdout, run
        else:
            assert "assignment existence proof" in run.stdout and "source query" not in run.stdout, run
        assert "%check" not in run.stdout and "$values" not in run.stdout, run
        return run.stdout


for mode in ("plain", "padded"):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        source, plan, proof = prove(folder, mode, local, "$values 7 24 625 49 576 625\n")
        status = verify(folder, mode)
        verify(folder, "padded" if mode == "plain" else "plain", reject=True)
        # The verifier reports the same claim for either pair of legs.
        prove_in_lean(folder, mode, proof)
        assert verify(folder, mode) == status
        if mode == "plain":
            # Same plan after expanding where and let. Literal and helper changes
            # must be rejected even with a valid proof of the supplied plan.
            source.write_text(triangle)
            verify(folder, mode)
            for changed in (triangle.replace("_ _ 25", "_ _ 26"),
                            local.replace("mul n n", "add n n"), "%query triple _ _ 25\n"):
                source.write_text(changed)
                verify(folder, mode, reject=True)
            for malformed in (b"\xff", local.encode() + b" " * (256 * 1024)):
                source.write_bytes(malformed)
                verify(folder, mode, reject=True)
            source.write_text(local)
            # The same query can have a different bit bound. The proof pins it.
            raw = plan.read_text()
            plan.write_text(raw.replace("NO-NAT-1 256", "NO-NAT-1 128"))
            verify(folder, mode, reject=True)
            plan.write_text(raw)
            # Only the plan and proof remain. Bounded input checks still apply.
            source.unlink()
            verify(folder, mode, linked=False)
            for bad in (b"\xff", raw.encode().ljust(256 * 1024 + 1, b" ")):
                plan.write_bytes(bad)
                verify(folder, mode, linked=False, reject=True)
            plan.write_text(raw)
            with proof.open("r+b") as out:
                original = out.seek(0, os.SEEK_END)
                out.truncate(8 * 1024 * 1024 + 1)
            verify(folder, mode, linked=False, reject=True)
            with proof.open("r+b") as out:
                out.truncate(original)
            source.write_text(local)
        proof.write_bytes(proof.read_bytes()[:-1])
        verify(folder, mode, reject=True)

# An unrestricted 256-bit product needs multiple primes. Both aliases
# hold at 1 * 1 = 1, but they compare the product with different wires.
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    query = """product : nat -> nat -> nat -> type = a b c => not (ne (mul a b) c)
%query product X Y X
"""
    source, plan, proof = prove(folder, "plain", query, "$values 1 1 1\n")
    verify(folder, "plain")
    verify(folder, "padded", reject=True)
    # This assignment is valid, but the positive-cap plan requires plain CRT.
    record, padded = folder / "values", folder / "padded"
    record.write_text("$values 1 1 1\n")
    issue(folder, "padded", padded, reject=True)
    assert not padded.exists() and not padded.is_symlink()
    record.unlink()
    source.write_text(query.replace("X Y X", "X Y Y"))
    verify(folder, "plain", reject=True)
    source.write_text(query)
    batch = proof.read_bytes()
    first = 4 + int.from_bytes(batch[:4], "little")
    assert 4 < first < len(batch)
    oversized = (8 * 1024 * 1024 + 1).to_bytes(4, "little")
    for changed in (batch[:3], bytes(4), oversized, batch[:first-1], batch[:first], batch + b"\0"):
        proof.write_bytes(changed)
        verify(folder, "plain", reject=True)

print("Lean checked bounded source queries against plain, CRT and padded assignment proofs")
