"""Measure No's arithmetic export, Goldilocks prover and proof-only verifier."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from cases import ROOT
import reviewer
from solve import pinned


def schedule(n):
    """Scalar encoding of reviewer.booking(n, True), including the review."""
    regular, windows = reviewer.availability(n)
    workers = [f"d{i}" for i in range(n)]
    slots = workers + ["demo", "test"]
    args = slots + ["review"]
    checks = []
    for slot, days in zip(slots, windows):
        last = n + 1 if slot in workers else n + 3
        checks += [f"lt 0 {slot}", f"not (lt {last} {slot})", f"ne {slot} 2"]
        checks.extend(f"ne {slot} {day}" for day in regular if day not in days)
    # The review can share a lab date. Only the other appointments conflict.
    checks += ["lt demo review", f"not (lt {n+3} review)"]
    checks.extend(f"ne {x} {y}" for x, y in combinations(slots, 2))
    return ("plan : " + "nat -> " * len(args) + "type = " + " ".join(args) +
            " =>\n  " + " &\n  ".join(checks) + "\n%query plan" + " _" * len(args) + "\n")


def cases():
    triangle = ROOT / "tests/fixtures/triangle-locals.no"
    overlap = ROOT / "examples/overlap.no"
    return {
        "triangle": (256, triangle),
        "overlap128": (128, overlap),
        "overlap256": (256, overlap),
        "review12": (128, 12),
        "review24": (128, 24),
    }


def check(name, answer, record):
    """These queries put distinct holes first in the variable wire order."""
    family, *fields = answer.decode().split()
    tag, *words = record.decode().split()
    args, values = list(map(int, fields)), list(map(int, words))
    if name == "triangle":
        x, y, c = args
        valid = family == "triple" and c == 25 and 1 <= x < y <= 24 and x*x + y*y == c*c
        holes = [x, y]
    elif name.startswith("overlap"):
        k, s, i, u, j, v, w = args
        valid = (family == "overlap" and k == 3 and all(0 <= a <= 3 for a in (i, u, j, v, w))
                 and v + w == 3 and 8*i + u == s == 8*j + w + k)
        holes = args[1:]
    else:
        booking = reviewer.booking(int(name.removeprefix("review")), True)
        valid = family == "plan" and booking.validate("plan " + json.dumps(args))
        holes = args
    if not valid or tag != "$values" or values[:len(holes)] != holes:
        raise ValueError(f"{name}: invalid answer or inconsistent witness")


def packets(proof, mode):
    """Count packets after successful verification. Only multi-prime files have lengths."""
    magic = b"NO-GOLD-EXPERIMENT-1" if mode == "plain" else b"NO-GOLD-EXPERIMENT-3"
    if proof.startswith(magic):
        return 1
    count = offset = 0
    while offset < len(proof):
        size = int.from_bytes(proof[offset:offset+4], "little")
        offset += 4
        if size < len(magic) or not proof.startswith(magic, offset):
            raise ValueError("bad packet framing")
        count += 1
        offset += size
    if mode != "plain" or count < 2 or offset != len(proof):
        raise ValueError("bad batch length")
    return count


def run(args, *cmd):
    start = perf_counter_ns()
    proc = subprocess.run(cmd, capture_output=True, timeout=args.timeout)
    elapsed = (perf_counter_ns() - start) / 1e6
    if proc.returncode:
        raise RuntimeError(f"{cmd}: {proc.stderr[:400]!r}")
    return elapsed, proc.stdout


def child_ms():
    import resource
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000 * (usage.ru_utime + usage.ru_stime)


def phase(args, row, name, *cmd):
    if args.projection:
        before = child_ms()
    row[name + "_ms"], data = run(args, *cmd)
    if args.projection:
        row[name + "_cpu_ms"] = child_ms() - before
    return data


def lower(args, plan, values, record, ring):
    """Compile and check both full assignments once, outside proof timing."""
    values.write_bytes(record)
    ring.write_bytes(run(args, args.lean, "--ring-plan", plan)[1])
    expanded = run(args, args.lean, "--ring-values", plan, values)[1]
    if not expanded.startswith(b"$values "):
        raise ValueError("expected full ring assignment")
    lowered = ring.with_suffix(".values")
    lowered.write_bytes(expanded)
    run(args, args.lean, plan, values, ring, lowered)
    lowered.unlink()
    values.unlink()
    return expanded


def projection(args, ring, expanded, proof):
    values = ring.with_suffix(".values")
    nonce = ring.with_suffix(".nonce")
    values.write_bytes(expanded)
    row = {}
    root = phase(args, row, "commit", args.replay, "--commit", ring, values, nonce).strip()
    opening = (root, ring, values, nonce)
    statement = phase(args, row, "prove", args.replay, "--prove-fri", *opening, proof).strip()
    phase(args, row, "verify", args.replay, "--verify-projection", *opening, statement, proof)
    for suffix in ("_ms", "_cpu_ms"):
        row["total" + suffix] = row["commit" + suffix] + row["prove" + suffix]
    side = dict(root_hex=len(root), statement=len(statement), nonce=nonce.stat().st_size,
                values=len(expanded))
    row.update(proof_bytes=proof.stat().st_size, side_bytes=sum(side.values()), side=side)
    for file in (nonce, values, proof):
        file.unlink()
    return row


def measure(args, name, bits, source, work):
    if isinstance(source, int):
        description = f"reviewer overtime, {source} workers, generated scalar encoding"
        path = work / "appointments.no"
        path.write_text(schedule(source))
    else:
        description = str(source.relative_to(ROOT))
        path = source
    plan, values, proof = (work / f for f in ("plan", "values", "proof"))
    samples = []
    count = None
    ring = work / "ring"
    for i in range(args.warmups + args.samples):
        row = {}
        answer = phase(args, row, "solve", args.no, path)
        public = phase(args, row, "plan", args.no, "--air", str(bits), path)
        record = phase(args, row, "witness", args.no, "--air-witness", str(bits), path)
        check(name, answer, record)
        if not i:
            plan.write_bytes(public)
            expected = record
            if not public.startswith(f"NO-NAT-1 {bits}\n".encode()):
                raise ValueError(f"{name}: wrong plan width")
            shape = Counter(line.split()[0] for line in public.decode().splitlines()[1:])
            if args.projection:
                expanded = lower(args, plan, values, record, ring)
        elif public != plan.read_bytes() or record != expected:
            raise ValueError(f"{name}: input changed across rounds")
        # First run plain to discover the packet count. A multi-prime
        # proof means the public plan is ineligible for padded mode.
        order = ("padded", "plain") if i % 2 else ("plain", "padded")
        if args.projection:
            order = (*order, "ring") if i % 2 else ("ring", *order)
        for mode in order:
            if mode == "ring":
                row[mode] = projection(args, ring, expanded, proof)
                continue
            if mode == "padded" and count != 1:
                continue
            values.write_bytes(record)
            timings = {}
            phase(args, timings, "prove", args.gold, "prove", mode, plan, values, proof)
            values.unlink()
            phase(args, timings, "verify", args.gold, "verify", mode, plan, proof)
            data = proof.read_bytes()
            proof.unlink()
            n = packets(data, mode)
            if count is None:
                count = n
            if n != count:
                raise ValueError(f"{name}: inconsistent packet count")
            if args.projection:
                timings.update(total_ms=timings["prove_ms"], total_cpu_ms=timings["prove_cpu_ms"],
                               side_bytes=0)
            row[mode] = dict(timings, proof_bytes=len(data))
        if i >= args.warmups:
            samples.append(row)
    result = dict(source=description, source_sha256=sha256(path.read_bytes()).hexdigest(),
                  plan_sha256=sha256(public).hexdigest(), plan_bytes=len(public),
                  witness_sha256=sha256(record).hexdigest(), witness_bytes=len(record),
                  bits=bits, instructions=shape, packets=count, samples=samples)
    if args.projection:
        result["ring"] = dict(plan_sha256=sha256(ring.read_bytes()).hexdigest(),
                              plan_bytes=ring.stat().st_size, witness_bytes=len(expanded),
                              witness_sha256=sha256(expanded).hexdigest())
        medians = result["medians"] = {
            mode: {k: median(run[mode][k] for run in samples)
                   for k in samples[0][mode] if k != "side"}
            for mode in ("ring", "plain", "padded") if mode in samples[0]}
        result["relative_to_ring"] = {
            mode: {k: row[k] / medians["ring"][k]
                   for k in ("total_ms", "total_cpu_ms", "verify_ms", "verify_cpu_ms", "proof_bytes")
                   if medians["ring"][k]}
            for mode, row in medians.items() if mode != "ring"}
    return result


def display(name, result):
    if "medians" in result:
        for mode, row in result["medians"].items():
            packet_count = "-" if mode == "ring" else result["packets"]
            for clock, suffix in (("wall", "_ms"), ("cpu", "_cpu_ms")):
                times = " ".join(f"{row[k + suffix]:9.3f}" if k + suffix in row else "        -"
                                 for k in ("commit", "prove", "total", "verify"))
                print(f"{name:12} {mode:6} {packet_count:7} {clock:4} {times} "
                      f"{row['proof_bytes']:10} {row['side_bytes']:8}")
        return
    runs = result["samples"]
    shape = result["instructions"]
    wires = shape["k"] + shape["v"]
    common = " ".join(f"{median(s[k] for s in runs):9.3f}" for k in
                      ("solve_ms", "plan_ms", "witness_ms"))
    for mode in ("plain", "padded"):
        if mode not in runs[0]:
            continue
        timings = [s[mode] for s in runs]
        prove, verify, size = (median(t[k] for t in timings)
                               for k in ("prove_ms", "verify_ms", "proof_bytes"))
        print(f"{name:12} {mode:6} {result['bits']:4} {wires:5} {shape.total()-wires:5} "
              f"{result['packets']:7} {common} {prove:9.3f} {verify:9.3f} {size:>10}")


def binary(path, name, project, *flags):
    if path:
        return path.resolve(strict=True)
    subprocess.run(["cargo", "build", "--release", "--locked", "--bin", name, *flags],
                   cwd=project, check=True)
    return (project / os.getenv("CARGO_TARGET_DIR", "target") / "release" / name).resolve(strict=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no", type=Path, help="use an existing no binary")
    parser.add_argument("--gold", type=Path, help="use an existing no-gold binary")
    parser.add_argument("--projection", action="store_true",
                        help="compare disclosed projection after lowering comparisons to ring gates")
    parser.add_argument("--lean", type=Path, help="no-lean executable for --projection")
    parser.add_argument("--replay", type=Path, help="existing no-replay executable for --projection")
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--cpu", type=int, help="pin all timed processes to one CPU on Linux")
    parser.add_argument("--timeout", type=float, default=30)
    catalog = cases()
    parser.add_argument("--case", choices=catalog, action="append")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.samples < 1 or args.warmups < 0 or not 0 < args.timeout < math.inf:
        parser.error("need positive samples and timeout, nonnegative warmups")
    if hasattr(os, "sched_getaffinity"):
        available = os.sched_getaffinity(0)
        if args.cpu is None:
            args.cpu = min(available)
        if args.cpu not in available:
            parser.error("choose an available CPU")
    elif args.cpu is not None:
        parser.error("--cpu requires CPU affinity support")
    if args.projection:
        if os.name != "posix":
            parser.error("--projection needs POSIX child CPU accounting")
        args.lean = (args.lean or ROOT / "formal/.lake/build/bin/no-lean").resolve()
        if not args.lean.is_file():
            parser.error("supply --lean or run (cd formal && lake build no-lean)")
        args.replay = binary(args.replay, "no-replay", ROOT / "proof")
    elif args.lean or args.replay:
        parser.error("--lean and --replay require --projection")
    args.no = binary(args.no, "no", ROOT)
    args.gold = binary(args.gold, "no-gold", ROOT / "proof", "--features", "experimental-gold")
    report = dict(version=1, host=platform.platform(), config=vars(args).copy(), cases={},
                  clock="perf_counter_ns", order="alternate plain and padded by round",
                  sha256={k: sha256(p.read_bytes()).hexdigest()
                          for k, p in (("no", args.no), ("gold", args.gold))})
    if args.projection:
        os.environ["NO_JOBS"] = "1"
        report.update(version=2, cpu_clock="RUSAGE_CHILDREN user + system", no_jobs=1,
                      order="ring, plain, padded then reverse on alternate rounds")
        for name in ("lean", "replay"):
            report["sha256"][name] = sha256(getattr(args, name).read_bytes()).hexdigest()
        print("Median ms including startup. Total includes commitment. Gold combines both stages.")
        print("Ring verifies one projection with a disclosed record. Gold verifies all its packets.")
        print("Side bytes count the full record, nonce, hex root and statement. Public plans excluded.")
        print("case         mode   packets time    commit     prove     total    verify      proof     side")
    else:
        for option in ("projection", "lean", "replay"):
            del report["config"][option]
        print("Median wall milliseconds including startup. Witness includes solving.")
        print("Bytes cover the full proof file. Multi-packet plans support plain only.")
        print("case         mode   bits wires gates packets     solve      plan   witness"
              "     prove    verify      bytes")
    with pinned(None if args.cpu is None else {args.cpu}), TemporaryDirectory() as tmp:
        for name in dict.fromkeys(args.case or catalog):
            result = measure(args, name, *catalog[name], Path(tmp))
            report["cases"][name] = result
            display(name, result)
    if args.json:
        args.json.write_text(json.dumps(report, default=str, indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(str(exc)) from exc
