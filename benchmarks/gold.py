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


def affine(leaves, fresh=False):
    """One residual equality after a balanced tree of 64-bit additions."""
    if not 16 <= leaves <= 2048 or leaves & (leaves - 1):
        raise ValueError("expected a power of two from 16 through 2048 leaves")
    # The final literal bounds every leaf. Reading one wire twice in
    # each bottom pair tightens that bound by one bit for the shared case.
    count = leaves if fresh else 1
    words = [23 if fresh else 33] * count
    plan = ["NO-NAT-1 64"] + ["v"] * count
    layer = list(range(leaves)) if fresh else [0] * leaves
    while len(layer) > 1:
        parents = []
        for x, y in zip(layer[::2], layer[1::2]):
            parents.append(len(words))
            plan.extend(["v", f"add {x} {y} {len(words)}"])
            words.append(words[x] + words[y])
        layer = parents
    plan.extend([f"k {words[-1]}", f"eq {layer[0]} {len(words)}"])
    record = "$values " + " ".join(map(str, words)) + "\n"
    return ("\n".join(plan) + "\n").encode(), record.encode()


def cases():
    triangle = ROOT / "tests/fixtures/triangle-locals.no"
    overlap = ROOT / "examples/overlap.no"
    return {
        "triangle": (256, triangle),
        "product256": (256, Path(__file__).resolve().with_name("product256.no")),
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
    elif name == "product256":
        x, y, z = args
        valid = (family == "product" and all(2**128 - 12 <= v < 2**128 for v in (x, y))
                 and x * y == z)
        holes = args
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
    proc = subprocess.run(cmd, capture_output=True, timeout=args.timeout)
    if proc.returncode:
        raise RuntimeError(f"{cmd}: {proc.stderr[:400]!r}")
    return proc.stdout


def child_ms():
    import resource
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000 * (usage.ru_utime + usage.ru_stime)


def verify_affine(readers, leaves, fresh=False, samples=7):
    """Median CLI CPU milliseconds per reader on the same packet, POSIX only."""
    if os.name != "posix":
        raise ValueError("verifier timing needs POSIX child CPU accounting")
    if not readers or len(set(readers)) != len(readers) or samples < 1:
        raise ValueError("supply distinct readers and a positive sample count")
    public, record = affine(leaves, fresh)
    args = argparse.Namespace(timeout=30)
    result = {}
    with TemporaryDirectory() as tmp:
        plan, values = (Path(tmp) / p for p in ("plan", "values"))
        plan.write_bytes(public)
        for mode in ("plain", "padded"):
            proof = Path(tmp) / mode
            values.write_bytes(record)
            run(args, readers[0], "prove", mode, plan, values, proof)
            values.unlink()
            times = {exe: [] for exe in readers}
            for i in range(samples + 1):
                order = readers if i % 2 == 0 else reversed(readers)
                for exe in order:
                    start = child_ms()
                    run(args, exe, "verify", mode, plan, proof)
                    times[exe].append(child_ms() - start)
            result[mode] = {exe: round(median(t[1:]), 3) for exe, t in times.items()}
    return result


def phase(args, row, name, *cmd):
    if args.projection:
        before = child_ms()
    start = perf_counter_ns()
    data = run(args, *cmd)
    row[name + "_ms"] = (perf_counter_ns() - start) / 1e6
    if args.projection:
        row[name + "_cpu_ms"] = child_ms() - before
    return data


def lower(args, plan, values, record, ring):
    """Compile and check both full assignments once, outside proof timing."""
    values.write_bytes(record)
    ring.write_bytes(run(args, args.lean, "--ring-plan", plan))
    expanded = run(args, args.lean, "--ring-values", plan, values)
    if not expanded.startswith(b"$values "):
        raise ValueError("expected full ring assignment")
    lowered = ring.with_suffix(".values")
    lowered.write_bytes(expanded)
    run(args, args.lean, plan, values, ring, lowered)
    lowered.unlink()
    values.unlink()
    return expanded


def disclosed(args, plan, record, proof, *, compact, fri):
    """Check a fresh pin and disclosed opening, optionally with a linked proof."""
    data = plan.with_suffix(".record")
    nonce = plan.with_suffix(".nonce")
    data.write_bytes(record)
    row = {}
    if compact:
        boundary = phase(args, row, "extract", args.replay, "--boundary", plan, data)
        data.write_bytes(boundary)
    root = phase(args, row, "commit", args.replay, "--commit", plan, data, nonce).strip()
    opening = (root, plan, data, nonce)
    side = dict(root_hex=len(root), nonce=nonce.stat().st_size)
    side["boundary" if compact else "values"] = data.stat().st_size
    if fri:
        statement = phase(args, row, "prove", args.replay, "--prove-fri", *opening, proof).strip()
        phase(args, row, "verify", args.replay, "--verify-projection", *opening, statement, proof)
        side["statement"] = len(statement)
        row["proof_bytes"] = proof.stat().st_size
        proof.unlink()
    else:
        phase(args, row, "verify", args.replay, "--verify-exact", *opening)
        row["proof_bytes"] = 0
    for unit in ("_ms", "_cpu_ms"):
        row["total" + unit] = row["commit" + unit] + row.get("prove" + unit, 0)
        row["from_full" + unit] = row["total" + unit] + row.get("extract" + unit, 0)
    row.update(side_bytes=sum(side.values()), side=side)
    data.unlink()
    nonce.unlink()
    return row


GOLD_ROWS = ("plain", "lean-plain", "padded", "lean-padded")


def gold_command(args, lean, action, mode, *files):
    if lean:
        return args.lean_gold, f"--{action}-gold", mode, *files
    return args.gold, action, mode, *files


def readback(args, source, plan, record, *, local=False):
    """Elaborate the displayed caller independently and link it to this exact record."""
    with TemporaryDirectory(dir=plan.parent) as tmp:
        values, term, graph = (Path(tmp) / f for f in ("values", "term", "graph"))
        values.write_bytes(record)
        term.write_bytes(run(args, args.lean, "--spine-proof", values, source))
        graph.write_bytes(run(args, args.check, "--compile-proof", term, source))
        run(args, args.lean, "--link-spine", source, plan, values, graph)
        if run(args, args.lean, "--spine-values", graph, source) != record:
            raise ValueError(f"{source}: caller produced a different assignment")
        result = dict(graph_sha256=sha256(graph.read_bytes()).hexdigest())
        if local:
            result["term_sha256"] = sha256(term.read_bytes()).hexdigest()
        else:
            result["term"] = term.read_text().strip()
        return result


def measure(args, name, bits, source, work, *, spine=None, local=False):
    if isinstance(source, int):
        description = f"reviewer overtime, {source} workers, generated scalar encoding"
        path = work / "appointments.no"
        path.write_text(schedule(source))
    else:
        description = str(source if local else source.relative_to(ROOT))
        path = source
    plan, values, proof = (work / f for f in ("plan", "values", "proof"))
    samples = []
    counts = {}
    ring = work / "ring"
    modes = GOLD_ROWS if args.lean_gold else ("plain", "padded")
    for i in range(args.warmups + args.samples):
        row = {}
        if spine:
            public = phase(args, row, "plan", args.lean, "--spine-plan", path)
            record = phase(args, row, "witness", args.lean, "--spine-values", path)
        else:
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
            if spine:
                caller = readback(args, path, plan, record, local=local)
            if args.projection:
                expanded = lower(args, plan, values, record, ring)
                # Comparison-only plans support exact replay but have no FRI rows.
                baselines = {
                    "exact": (plan, record, dict(compact=False, fri=False)),
                    "exact-compact": (plan, record, dict(compact=True, fri=False)),
                }
                if any(shape[op] for op in ("add", "mul", "eq")):
                    baselines["fri-compact"] = (plan, record, dict(compact=True, fri=True))
                baselines["ring"] = (ring, expanded, dict(compact=False, fri=True))
                baselines["ring-compact"] = (ring, expanded, dict(compact=True, fri=True))
        elif public != plan.read_bytes() or record != expected:
            raise ValueError(f"{name}: input changed across rounds")
        order = (*baselines, *modes) if args.projection else modes
        checks = []
        for label in (reversed(order) if i % 2 else order):
            if args.projection and label in baselines:
                statement, assignment, options = baselines[label]
                row[label] = disclosed(args, statement, assignment, proof, **options)
                continue
            lean = label.startswith("lean-")
            mode = label.removeprefix("lean-")
            values.write_bytes(record)
            timings = {}
            output = proof.with_suffix("." + label) if args.lean_gold else proof
            phase(args, timings, "prove", *gold_command(args, lean, "prove", mode, plan, values, output))
            values.unlink()
            phase(args, timings, "verify", *gold_command(args, lean, "verify", mode, plan, output))
            data = output.read_bytes()
            if spine:
                timings["proof_sha256"] = sha256(data).hexdigest()
                if not lean:
                    plan.unlink()
                    verdict = phase(args, timings, "source_verify", spine,
                                    "--verify-gold-spine", mode, path, output)
                    timings["source_verdict"] = verdict.decode().strip()
                    plan.write_bytes(public)
            if args.lean_gold:
                checks.append((not lean, mode, output))
            else:
                output.unlink()
            n = packets(data, mode)
            if n != counts.setdefault(mode, n):
                raise ValueError(f"{name}/{mode}: inconsistent packet count")
            if args.projection:
                timings.update(total_ms=timings["prove_ms"], total_cpu_ms=timings["prove_cpu_ms"],
                               from_full_ms=timings["prove_ms"], from_full_cpu_ms=timings["prove_cpu_ms"],
                               side_bytes=0)
            row[label] = dict(timings, packets=n, proof_bytes=len(data))
        # Both readers must accept each fresh file. Run the other reader
        # only after the round's timed work, including during warmups.
        for lean, mode, output in checks:
            run(args, *gold_command(args, lean, "verify", mode, plan, output))
            output.unlink()
        if i >= args.warmups:
            samples.append(row)
    result = dict(source=description, source_sha256=sha256(path.read_bytes()).hexdigest(),
                  plan_sha256=sha256(public).hexdigest(), plan_bytes=len(public),
                  witness_sha256=sha256(record).hexdigest(), witness_bytes=len(record),
                  bits=bits, instructions=shape, packets=counts["plain"], samples=samples)
    if spine:
        result.update(caller)
    if args.projection:
        result["ring"] = dict(plan_sha256=sha256(ring.read_bytes()).hexdigest(),
                              plan_bytes=ring.stat().st_size, witness_bytes=len(expanded),
                              witness_sha256=sha256(expanded).hexdigest())
        medians = result["medians"] = {
            mode: {k: median(run[mode][k] for run in samples)
                   for k in samples[0][mode] if k != "side"}
            for mode in (*baselines, *modes) if mode in samples[0]}
        result["relative_to_ring"] = {
            mode: {k: row[k] / medians["ring"][k]
                   for k in ("total_ms", "total_cpu_ms", "verify_ms", "verify_cpu_ms", "proof_bytes")
                   if medians["ring"][k]}
            for mode, row in medians.items() if mode in modes}
    return result


def display(name, result):
    if "medians" in result:
        for mode, row in result["medians"].items():
            packet_count = int(row["packets"]) if mode in GOLD_ROWS else "-"
            for clock, suffix in (("wall", "_ms"), ("cpu", "_cpu_ms")):
                times = " ".join(f"{row[k + suffix]:9.3f}" if k + suffix in row else "        -"
                                 for k in ("extract", "commit", "prove", "total", "from_full", "verify"))
                print(f"{name:12} {mode:13} {packet_count:7} {clock:4} {times} "
                      f"{row['proof_bytes']:10} {row['side_bytes']:8}")
        return
    runs = result["samples"]
    shape = result["instructions"]
    wires = shape["k"] + shape["v"]
    if "term" in result:
        print(f"{name}: {result['term']}")
    common = " ".join(f"{median(s[k] for s in runs):9.3f}"
                      for k in ("solve_ms", "plan_ms", "witness_ms") if k in runs[0])
    width = 11 if "lean-plain" in runs[0] else 6
    for mode in GOLD_ROWS:
        if mode not in runs[0]:
            continue
        timings = [s[mode] for s in runs]
        prove, verify, size = (median(t[k] for t in timings)
                               for k in ("prove_ms", "verify_ms", "proof_bytes"))
        source = ""
        if "graph_sha256" in result:
            source = (f" {median(t['source_verify_ms'] for t in timings):9.3f}"
                      if "source_verify_ms" in timings[0] else "         -")
        print(f"{name:12} {mode:{width}} {result['bits']:4} {wires:5} {shape.total()-wires:5} "
              f"{timings[0]['packets']:7} {common} {prove:9.3f} {verify:9.3f}{source} {size:>10}")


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
    parser.add_argument("--lean-gold", nargs="?", type=Path, metavar="PATH",
                        const=ROOT / "proof/lean/.lake/build/bin/no-lean-projection",
                        help="compare Rust with the compiled Lean Gold prover and verifier")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--spine", nargs="?", type=Path, metavar="READER",
                       const=ROOT / "proof/lean/.lake/build/bin/no-lean-projection",
                       help="solve LF applications and verify Rust proofs from source in Lean")
    parser.add_argument("--spine-source", type=Path, action="append", metavar="FILE",
                        default=argparse.SUPPRESS,
                        help="benchmark a public LF source in place with --spine (repeatable)")
    parser.add_argument("--check", type=Path, help="existing no-check executable for --spine")
    group.add_argument("--projection", action="store_true",
                        help="compare disclosed exact replay and linked FRI checks")
    parser.add_argument("--lean", type=Path, help="no-lean executable for --projection or --spine")
    parser.add_argument("--replay", type=Path, help="existing no-replay executable for --projection")
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--cpu", type=int, help="pin all timed processes to one CPU on Linux")
    parser.add_argument("--timeout", type=float,
                        help="seconds per command (30 by default, 300 with --lean-gold)")
    applications = {Path(file).stem: (256, ROOT / "examples" / file)
                    for file in ("winch.lno", "dispenser.lno", "relays.lno", "purchase.no")}
    parser.add_argument("--case", choices=cases() | applications, action="append",
                        help="run this case only (repeat to select several)")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    catalog = applications if args.spine else cases()
    if any(name not in catalog for name in args.case or []):
        parser.error("use --spine for application cases only")
    selected = dict.fromkeys(args.case or [])
    for path in getattr(args, "spine_source", []):
        if not args.spine:
            parser.error("--spine-source requires --spine")
        if not path.is_file():
            parser.error(f"expected a source file: {path}")
        if path.stem in selected:
            parser.error(f"duplicate benchmark name: {path.stem}")
        if args.json and args.json.exists() and args.json.samefile(path):
            parser.error("--json would overwrite a source file")
        # Keep this filename and its sibling directory, including through symlinks.
        selected[path.stem] = path.absolute()
    if (args.replay and not args.projection) or (args.check and not args.spine):
        parser.error("--replay requires --projection and --check requires --spine")
    if args.timeout is None:
        args.timeout = 300 if args.lean_gold else 30
    if args.lean_gold:
        args.lean_gold = args.lean_gold.resolve()
        if not args.lean_gold.is_file():
            parser.error("supply --lean-gold PATH or run proof/lean/build.sh")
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
    if args.projection and os.name != "posix":
        parser.error("--projection needs POSIX child CPU accounting")
    if args.projection or args.spine:
        args.lean = (args.lean or ROOT / "formal/.lake/build/bin/no-lean").resolve()
        if not args.lean.is_file():
            parser.error("supply --lean or run (cd formal && lake build no-lean)")
    elif args.lean:
        parser.error("--lean requires --projection or --spine")
    if args.projection:
        args.replay = binary(args.replay, "no-replay", ROOT / "proof")
    if args.spine:
        if args.no:
            parser.error("--spine uses --check instead of --no")
        args.spine = args.spine.resolve(strict=True)
        args.check = binary(args.check, "no-check", ROOT)
        tools = dict(lean=args.lean, check=args.check, spine=args.spine)
    else:
        args.no = binary(args.no, "no", ROOT)
        tools = dict(no=args.no)
    args.gold = binary(args.gold, "no-gold", ROOT / "proof", "--features", "experimental-gold")
    report = dict(version=1, host=platform.platform(), config=vars(args).copy(), cases={},
                  clock="perf_counter_ns", order="alternate plain and padded by round",
                  sha256={k: sha256(p.read_bytes()).hexdigest()
                          for k, p in dict(tools, gold=args.gold).items()})
    if not args.spine:
        for option in ("spine", "check"):
            del report["config"][option]
    if args.lean_gold:
        print("plain/padded use Rust. lean-* uses Lean. Both readers check each proof.")
        print("Plan timings use the producing tool's reader." if args.spine else
              "Only the producing tool's reader is timed.")
        report["sha256"]["lean_gold"] = sha256(args.lean_gold.read_bytes()).hexdigest()
    else:
        del report["config"]["lean_gold"]
    if args.spine:
        print("Median wall ms including startup. Solve includes planning. Source checks the Rust file in Lean.")
        width = 11 if args.lean_gold else 6
        print(f"case         {'mode':{width}} bits wires gates packets      plan     solve"
              "     prove  plan-ver   src-ver      bytes")
    elif args.projection:
        os.environ["NO_JOBS"] = "1"
        report.update(version=3, cpu_clock="RUSAGE_CHILDREN user + system", no_jobs=1,
                      order="disclosed baselines, plain, padded then reverse on alternate rounds")
        for name in ("lean", "replay"):
            report["sha256"][name] = sha256(getattr(args, name).read_bytes()).hexdigest()
        print("Median ms including startup. Total includes commit and prove. From-full adds extraction.")
        print("Exact and compact checks verify every integer gate. Ring modes use a lowered plan.")
        print("Side bytes count opening, nonce, hex root and any statement. Public plans excluded.")
        print("case         mode          packets time   extract    commit     prove     total from-full"
              "    verify      proof     side")
    else:
        for option in ("projection", "lean", "replay"):
            del report["config"][option]
        print("Median wall milliseconds including startup. Witness includes solving.")
        print("Packets and bytes describe each verified proof in its own mode.")
        width = 11 if args.lean_gold else 6
        print(f"case         {'mode':{width}} bits wires gates packets     solve      plan   witness"
              "     prove    verify      bytes")
    if args.lean_gold:
        base = "disclosed baselines, " if args.projection else ""
        report.update(version=4, order=base + ", ".join(GOLD_ROWS) + " then reverse on alternate rounds",
                      cross_checks="other Gold reader, untimed after each round")
    if args.spine:
        report.update(version=5, no_jobs=os.getenv("NO_JOBS"),
                      source_check="Lean --verify-gold-spine after each Rust plan verification")
    with pinned(None if args.cpu is None else {args.cpu}), TemporaryDirectory() as tmp:
        for name, path in (selected or dict.fromkeys(catalog)).items():
            bits, source = catalog[name] if path is None else (256, path)
            result = measure(args, name, bits, source, Path(tmp), spine=args.spine,
                             local=path is not None)
            report["cases"][name] = result
            display(name, result)
    if args.json:
        args.json.write_text(json.dumps(report, default=str, indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(str(exc)) from exc
