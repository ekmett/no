"""Compare Rust Gold proofs before and after fixing displayed query arguments."""
import argparse
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

import gold


# One-based displayed positions. The first overlap argument is a literal.
CASES = {
    "review24": {"workers12": range(1, 13), "workers24": range(1, 25)},
    "overlap256": {"address": [2]},
    "product256": {"factor": [1]},
}


def inputs(args, name):
    bits, source = gold.cases()[name]
    with TemporaryDirectory() as tmp:
        if isinstance(source, int):
            workers = source
            source = Path(tmp) / "schedule.no"
            source.write_text(gold.schedule(workers))
        answer = gold.run(args, args.no, source)
        plan = gold.run(args, args.no, "--air", str(bits), source)
        record = gold.run(args, args.no, "--air-witness", str(bits), source)
        gold.check(name, answer, record)
        claims = {"original": b""}
        fields = answer.decode().split()
        for label, positions in CASES[name].items():
            claims[label] = (" ".join(f"{i}={fields[i]}" for i in positions) + "\n").encode()
        return bits, source.read_bytes(), plan, record, claims


def stamp():
    return perf_counter_ns(), gold.child_ms()


def sample(args, source, plan, record, claim, mode, check):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        prepared = work / "prepared"
        prepared.mkdir()
        (work / "source").write_bytes(source)
        (work / "plan").write_bytes(plan)
        (work / "values").write_bytes(record)
        if claim:
            (work / "case").write_bytes(claim)
        else:
            (prepared / "plan").write_bytes(plan)

        def run(folder, *cmd):
            proc = subprocess.run(cmd, cwd=folder, capture_output=True, stdin=subprocess.DEVNULL,
                                  timeout=args.timeout)
            if proc.returncode:
                raise RuntimeError(f"{cmd}: {proc.stderr[:400]!r}")

        times = {}

        def interval(key, start, end):
            times[key + "_ms"] = (end[0] - start[0]) / 1e6
            times[key + "_cpu_ms"] = end[1] - start[1]

        start = ready = stamp()
        if claim:
            run(work, args.lean_gold, "--specialize", "natural", "source", "plan", "case",
                prepared / "plan", "values", "projected")
            ready = stamp()
        values = work / ("projected" if claim else "values")
        run(work, args.gold, "prove", mode, prepared / "plan", values, prepared / "proof")
        written = stamp()
        run(prepared, args.gold, "verify", mode, "plan", "proof")
        done = stamp()
        interval("specialize", start, ready)
        interval("prove", ready, written)
        interval("publish", start, written)
        interval("rust_verify", written, done)
        interval("round_trip", start, done)

        proof = (prepared / "proof").read_bytes()
        count = gold.packets(proof, mode)
        residual = (prepared / "plan").read_bytes()
        values_text = values.read_bytes()
        meta = dict(plan_sha256=sha256(residual).hexdigest(), plan_bytes=len(residual),
                    values_sha256=sha256(values_text).hexdigest(), values_bytes=len(values_text),
                    values=len(values_text.split()) - 1)
        times.update(packets=count, proof_bytes=len(proof), proof_sha256=sha256(proof).hexdigest())
        if check:
            public = work / "public"
            public.mkdir()
            (public / "source").write_bytes(source)
            (public / "plan").write_bytes(plan)
            (public / "proof").write_bytes(proof)
            option = ()
            if claim:
                (public / "case").write_bytes(claim)
                option = ("--public", "case")
            before = stamp()
            run(public, args.lean_gold, "--verify-gold-relation", mode,
                "source", "plan", *option, "proof")
            interval("lean_source", before, stamp())
        return meta, times


def measure(args, name):
    bits, source, plan, record, claims = inputs(args, name)
    results = {}
    jobs = [(label, mode) for label in claims for mode in ("plain", "padded")]
    # The first verified plain file reveals the cap for this exact plan.
    for i in range(args.warmups + args.samples):
        for label, mode in (reversed(jobs) if i % 2 else jobs):
            verify_source = 0 <= i - args.warmups < args.source_checks
            claim = claims[label]
            meta, row = sample(args, source, plan, record, claim, mode, verify_source)
            if label not in results:
                results[label] = dict(**meta, packets=row["packets"], cap=row["packets"] - 1, samples={},
                                      case_sha256=sha256(claim).hexdigest() if claim else None,
                                      public_arguments=list(CASES[name].get(label, ())))
            data = results[label]
            expected = data["packets"] if mode == "plain" else 1
            if row["packets"] != expected or any(meta[k] != data[k] for k in meta):
                raise ValueError(f"{name}/{label}: projection or packet count changed")
            if i >= args.warmups:
                data["samples"].setdefault(mode, []).append(row)

    for label, data in results.items():
        data["padded"] = "padded" in data["samples"]
        for mode, runs in data["samples"].items():
            for suffix, clock in (("_ms", "wall"), ("_cpu_ms", "cpu")):
                times = " ".join(f"{median(r[k + suffix] for r in runs):9.3f}"
                                 for k in ("specialize", "prove", "publish", "rust_verify", "round_trip"))
                reader = median(r["lean_source" + suffix] for r in runs if "lean_source" + suffix in r)
                size = median(r["proof_bytes"] for r in runs)
                print(f"{name:10} {label:10} {mode:6} {data['cap']:3} {runs[0]['packets']:7} {data['values']:6} "
                      f"{clock:4} {times} {reader:10.3f} {size:>10}", flush=True)
    return dict(bits=bits, source_sha256=sha256(source).hexdigest(), variants=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no", type=Path, help="existing no binary")
    parser.add_argument("--gold", type=Path, help="existing no-gold binary")
    parser.add_argument("--lean-gold", type=Path, default=gold.ROOT / "proof/lean/.lake/build/bin/no-lean-projection",
                        help="compiled Lean projection driver")
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--source-checks", type=int, default=1,
                        help="number of measured proofs per row checked against the source in Lean")
    parser.add_argument("--case", choices=CASES, action="append", help="repeat for several cases")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--timeout", type=float, default=300, help="seconds per command")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.warmups < 0 or not 1 <= args.source_checks <= args.samples or not 0 < args.timeout < math.inf:
        parser.error("need 1 <= source checks <= samples, nonnegative warmups and a positive timeout")
    if os.name != "posix":
        parser.error("child CPU accounting needs POSIX")
    if hasattr(os, "sched_getaffinity"):
        available = os.sched_getaffinity(0)
        if args.cpu is None:
            args.cpu = min(available)
        if args.cpu not in available:
            parser.error("choose an available CPU")
    elif args.cpu is not None:
        parser.error("--cpu requires CPU affinity support")
    args.lean_gold = args.lean_gold.resolve()
    if not args.lean_gold.is_file():
        parser.error("supply --lean-gold PATH or run proof/lean/build.sh")
    args.no = gold.binary(args.no, "no", gold.ROOT)
    args.gold = gold.binary(args.gold, "no-gold", gold.ROOT / "proof", "--features", "experimental-gold")
    report = dict(version=1, host=platform.platform(), config=vars(args), cases={},
                  clock="perf_counter_ns", cpu_clock="RUSAGE_CHILDREN user + system",
                  order="original then specialized, plain then padded, reversed on alternate rounds",
                  sha256={k: sha256(getattr(args, k).read_bytes()).hexdigest()
                          for k in ("no", "gold", "lean_gold")})
    print("Median ms including startup. Publish includes specialization. Total adds Rust verification.")
    print("Lean checks the original source and public inputs separately. The cap comes from plain verification.")
    print("case       disclosure mode   cap packets values time      prep     prove   publish   rust-vfy     total"
          "   lean-src      bytes")
    with gold.pinned(None if args.cpu is None else {args.cpu}):
        for name in dict.fromkeys(args.case or CASES):
            report["cases"][name] = measure(args, name)
    if args.json:
        args.json.write_text(json.dumps(report, default=str, indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(str(exc)) from exc
