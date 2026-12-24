"""Exercise the proved gate checker and compiled replay on identical files."""
from pathlib import Path
import random
import subprocess
import sys
import tempfile

no, replay, lean = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"
rng = random.Random(23017)
files = []
verdicts = []


def trial(plan, record, accept, bound=None):
    p, r = (root / f"{len(verdicts)}.{ext}" for ext in ("air", "values"))
    p.write_text(plan)
    r.write_text(record)
    files.extend([p, r])
    result = subprocess.run([replay, p, r], capture_output=True, timeout=10)
    assert result.returncode == (0 if accept else 1), (plan, record, result.stderr)
    if not accept:
        assert not result.stdout
        verdicts.append("reject")
    else:
        assert bound is not None
        budget = subprocess.check_output([replay, "--bounds", p], text=True, timeout=10)
        assert f" B={bound} " in budget, budget
        verdicts.append(f"accept B={bound}")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source = examples / "pythagoras.no"
    formal=examples.parent/"formal"
    plans=[]
    for bits in range(16, 513, 16):
        plan = subprocess.check_output([no, "--air", str(bits), source], text=True)
        witness = subprocess.check_output([no, "--air-witness", str(bits), source], text=True)
        other = "$values 15 20 625 225 400 625\n"
        trial(plan, witness + other + other, True, 2*bits)
        plans.append(files[-2])
        if bits not in (16, 64, 256, 512):
            continue
        for pos in range(1, len(witness.split())):
            cells = witness.split()
            cells[pos] = str(int(cells[pos]) + 1)
            trial(plan, other + " ".join(cells) + "\n", False)
        trial(plan.replace("k 25\n", "k 26\n"), witness, False)
        trial(plan.replace("lt 0 1", "lt 1 0"), witness, False)
        trial(plan, witness + "$values 0\n", False)

    subprocess.run(["lake", "build", "Judgment"], cwd=formal, check=True,
                   stdout=subprocess.DEVNULL)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "TrianglePlans.lean", *plans], cwd=formal, check=True, timeout=60)

    for bits in range(16, 513, 16):
        bound = 1 << bits
        prefix = f"NO-NAT-1 {bits}\nv\nv\nv\n"
        a, b = (rng.getrandbits(bits//2) for _ in range(2))
        for op, z, exponent in [("add", a+b, bits+1), ("mul", a*b, bits*2)]:
            plan = prefix + f"{op} 0 1 2\n"
            trial(plan, f"$values {a} {b} {z}\n", True, exponent)
            trial(plan, f"$values {a} {b} {z^1}\n", False)
            # Reject low limbs of an overflowing result even if all inputs fit.
            bad = 2*(bound-1) if op == "mul" else bound+1
            trial(plan, f"$values {bound-1} 2 {bad%bound}\n", False)
        plan = prefix + "le 0 1\nlt 0 2\nne 1 2\n"
        trial(plan, f"$values 0 0 {bound-1}\n", True, 0)
        trial(plan, f"$values 0 0 {bound}\n", False)
        trial(plan, "$values 0 1 1\n", False)
        trial(prefix + "eq 0 1\n", "$values 004 4 0\n", True, bits)

    valid = "NO-NAT-1 16\nv\nk 5\neq 0 1\n"
    for bad in ["", "$values\n", "$values 5 5\n", "$values -5\n", "$values 5\n\n"]:
        trial(valid, bad, False)
    for bad in [valid.replace("16", "15"), valid.replace("k 5", "k 65536"),
                valid.replace("eq 0 1", "eq 0 2"), valid.replace("eq 0 1", "eq 0"),
                "NO-NAT-1 16\nv\neq 0 1\nk 5\n", "NO-NAT-1 16\nv\n"]:
        trial(bad, "$values 5\n", False)

    result = subprocess.run([lean, *files], capture_output=True, text=True, timeout=30)
    assert result.returncode == 1, (result.returncode, result.stderr)
    for i, (want, got) in enumerate(zip(verdicts, result.stdout.splitlines(), strict=True)):
        assert got == want, (i, want, got, files[i*2].read_text(), files[i*2+1].read_text())
    ok = verdicts.index("accept B=32")
    one = subprocess.check_output([lean, *files[2*ok:2*ok+2]], text=True)
    assert one.strip() == verdicts[ok]

print(f"Record: Lean and Rust agree on {len(verdicts)} plan and record pairs, "
      f"{verdicts.count('reject')} rejections across all 32 widths")
