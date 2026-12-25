"""Run the isolated signed destination-order comparison from the repository root."""
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
lean = root / "formal/.lake/build/bin/no-lean"
check = root / "target/release/no-check"
replay = root / "proof/target/release/no-replay"


def run(*args, reject=False):
    result = subprocess.run(args, cwd=root, capture_output=True, text=True, check=not reject)
    if reject and (result.returncode != 1 or result.stdout):
        raise RuntimeError(f"unexpected success or failure mode: {result}")
    return result.stdout


def examples():
    scale = (root / "examples/signed.no").read_text()
    # Repeated coordinate and natural pin. Both additions share a destination.
    square = """square : int -> int -> nat -> int -> type = x y n z =>
  not (lt x y) & lt (add x n) z & ne (add y n) z &
  not (ne (mul (add x n) (add y n)) z).
%query square X X 1 _.
"""
    for bits, x in [(8, 2), (256, (1 << 125) + 193)]:
        yield f"scale-{bits}", bits, scale, [-3, -5, 2, -7]
        yield f"square-{bits}", bits, square, [x, x, 1, (x + 1)**2]

    # Comparison temporaries precede the final square in gate order.
    # Increasing the guard count delays more of their declaration visits.
    for count in [3, 24, 96]:
        terms = " & ".join(f"ne (add x {i}) y" for i in range(1, count + 1))
        source = f"""guards : int -> int -> int -> type = x y z =>
  {terms} & ne (add x y) 0 & not (ne (mul (add x y) (add x y)) z).
%query guards _ _ _.
"""
        x = (1 << 124) + 8
        yield f"guards-{count}", 256, source, [x, -1, (x - 1)**2]


def process_peak(p, plan):
    # Separate process-level measurements include parsing the plan and
    # storing the proof. Fresh commitments make these unpaired observations.
    time = Path("/usr/bin/time")
    if not (sys.platform.startswith("linux") and time.exists()):
        return ""
    if "GNU" not in subprocess.run([time, "--version"], capture_output=True, text=True).stdout:
        return ""
    samples = []
    for i in range(9):
        tag = f"{plan.name}-{i}"
        nonce = p.parent / (tag + ".nonce")
        proof = p.parent / (tag + ".fri")
        rss = p.parent / (tag + ".rss")
        data = p.with_suffix(".boundary")
        pin = run(replay, "--commit", plan, data, nonce).strip()
        statement = run(time, "-f", "%M", "-o", rss, replay, "--prove-fri",
                        pin, plan, data, nonce, proof).strip()
        run(replay, "--verify-projection", pin, plan, data, nonce, statement, proof)
        samples.append(int(rss.read_text()))
    return statistics.median(samples)


def edited(directory):
    source = root / "examples/pythagoras.no"
    plan = directory / "edit.air"
    plan.write_text(run(lean, "--signed-plan", "16", source))
    answer = directory / "edit.answer"
    full = directory / "edit.full"
    endpoints = []
    for name, values in [("old", "7 24 25"), ("new", "15 20 25")]:
        answer.write_text(f"$values {values}\n")
        full.write_text(run(lean, "--signed-values", "16", source, answer))
        compact = run(replay, "--boundary", plan, full)
        (directory / f"edit.{name}").write_text(compact)
        endpoints.append(compact.split())

    # Neither a mixed tuple nor a partially applied record edit can
    # supply the current checked endpoint used by the correction stack.
    answer.write_text("$values 7 20 25\n")
    run(lean, "--signed-values", "16", source, answer, reject=True)
    old, new = endpoints
    changed = next(i for i, value in enumerate(new) if old[i] != value)
    old[changed] = new[changed]
    (directory / "edit.mixed").write_text(" ".join(old) + "\n")


def experiment(directory):
    edited(directory)
    cases = list(examples())
    (directory / "names.txt").write_text("".join(name + "\n" for name, *_ in cases))
    for name, bits, source, answer in cases:
        p = directory / name
        p.with_suffix(".bits").write_text(str(bits))
        p.with_suffix(".no").write_text(source)
        p.with_suffix(".answer").write_text("$values " + " ".join(map(str, answer)) + "\n")
        air = run(lean, "--signed-plan", str(bits), p.with_suffix(".no"))
        p.with_suffix(".air").write_text(air)
        full = run(lean, "--signed-values", str(bits), p.with_suffix(".no"), p.with_suffix(".answer"))
        p.with_suffix(".values").write_text(full)
        compact = run(replay, "--boundary", p.with_suffix(".air"), p.with_suffix(".values"))
        p.with_suffix(".boundary").write_text(compact)

    subprocess.run(["cargo", "test", "--locked", "--release", "--manifest-path", "proof/Cargo.toml",
                    "--features", "bench", "--lib", "tape::slot_tests::destination_cost",
                    "--", "--exact", "--ignored", "--nocapture"],
                   env=dict(os.environ, NO_DESTINATIONS=str(directory)), cwd=root, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "RelabelCases.lean", directory], cwd=root / "formal", check=True)

    print("case,order,exact_words,exact_bytes,relabel_ns,commit_ns,total_ns,field_attempts,proof_bytes,rss_kib")
    for name, bits, _, _ in cases:
        p = directory / name
        if p.with_suffix(".values").read_bytes() != p.with_suffix(".restored").read_bytes():
            raise RuntimeError(f"inverse assignment changed for {name}")
        link = (lean, "--link-signed", str(bits), p.with_suffix(".no"))
        if p.with_suffix(".air").read_bytes() != p.with_suffix(".candidate").read_bytes():
            run(*link, p.with_suffix(".candidate"), p.with_suffix(".boundary"), reject=True)
        cert = run(*link, p.with_suffix(".air"), p.with_suffix(".restored"))
        p.with_suffix(".proof").write_text(cert)
        run(check, "--verify-proof", p.with_suffix(".proof"), p.with_suffix(".no"))
        with p.with_suffix(".csv").open() as data:
            for row in csv.DictReader(data):
                words = int(row["exact_words"])
                size = words * 8 * (int(row["wire_bits"]) // 16)
                plan = p.with_suffix(".air" if row["plan"] == "source" else ".candidate")
                print(name, row["plan"], words, size, row["relabel_ns"], row["commit_ns"],
                      row["total_ns"], row["field_attempts"], row["proof_bytes"],
                      process_peak(p, plan), sep=",")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        experiment(Path(tmp))
