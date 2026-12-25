"""Measure and verify first answers from an existing release executable."""

import argparse
from contextlib import contextmanager
from hashlib import sha256
import importlib
import json
import math
import os
from pathlib import Path
import platform
import signal
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from threading import Timer
from time import perf_counter_ns

from cases import ROOT, corpus


@contextmanager
def pinned(cpus):
    if cpus is None:
        yield
        return
    before = os.sched_getaffinity(0)
    os.sched_setaffinity(0, cpus)
    try:
        yield
    finally:
        os.sched_setaffinity(0, before)


class ResourceLimit(RuntimeError):
    """An explicit solver limit, distinct from a wrong or absent answer."""


def observe(binary, source, case, warmups, timeout, cpus=None):
    """Measure one cold query or a warm block. Verify every line and EOF."""
    valid = {a.encode() + b"\n" for a in case.answers}
    size = 4096 if case.validate else max(map(len, valid))
    size = max(size, len(b"budget_exhausted\n"))
    skip = warmups * case.batch
    count = skip + case.batch if warmups else 1
    with TemporaryFile() as errors:
        # Pin the solver at launch, then time stdout from a different
        # CPU. A reader sharing the solver's time slice can drain an entire
        # block of queued lines without observing any intervening work.
        start = perf_counter_ns()
        with subprocess.Popen([binary, source], stdout=subprocess.PIPE, stderr=errors) as p:
            if cpus:
                os.sched_setaffinity(p.pid, cpus)
            killed = False

            def expire():
                nonlocal killed
                if p.poll() is None:
                    p.kill()
                    killed = True

            timer = Timer(timeout, expire)
            timer.start()
            try:
                data = bytearray()
                lines = 0
                first = ready = last = None
                while True:
                    chunk = os.read(p.stdout.fileno(), 65536)
                    now = perf_counter_ns()
                    if not chunk:
                        break
                    data.extend(chunk)
                    lines += chunk.count(b"\n")
                    if lines and first is None:
                        first = now
                    if lines >= skip and ready is None:
                        ready = now
                        remaining = count - lines
                    if lines >= count:
                        last = now
                    if lines > count or len(data) > size * count:
                        p.kill()
                        break
                status = p.wait()
                end = perf_counter_ns()
            finally:
                timer.cancel()
                timer.join()
            limit = None
            if status:
                errors.seek(0)
                message = errors.read(300)
                if status == 2 and lines < count and message in (
                    b"no: LF answer budget exhausted\n", b"no: LF step budget exhausted\n"
                ):
                    limit = message.decode().removeprefix("no: ").strip()
                elif not (killed and status == -signal.SIGKILL and not message):
                    raise RuntimeError(f"exit {status}, {message!r}")
    # Even an incomplete run must have produced only valid complete lines.
    # A bad prefix takes precedence over a later limit.
    if (lines > count or (lines < count and not status)
            or len(data) > size * count or (data and not data.endswith(b"\n"))):
        raise ValueError(f"expected {count} complete answer lines, got {lines}")
    for i, line in enumerate(bytes(data).split(b"\n")[:-1]):
        if line == b"budget_exhausted":
            limit = "search budget exhausted"
        elif not (case.validate(line.decode()) if case.validate else line + b"\n" in valid):
            raise ValueError(f"unexpected answer {i + 1}: {line[:200]!r}")
    if limit:
        raise ResourceLimit(limit)
    if killed or end - start > timeout * 1e9:
        raise TimeoutError(f"no completion within {timeout} seconds")
    if warmups:
        # A delayed reader may see warmups and the entire measured block
        # together. Keep the verified answer but never score that interval.
        if last == ready:
            return {"warm_ms": None, "warm_answers": 0}
        return {"warm_ms": (last - ready) / (remaining * 1e6), "warm_answers": remaining}
    return {"first_ms": (first - start) / 1e6, "total_ms": (end - start) / 1e6}


def measure(args, selected, results, cpus):
    binaries = {"no": args.no.resolve()}
    if args.baseline:
        binaries["baseline"] = args.baseline.resolve()
    for name, binary in binaries.items():
        results[name] = {"backend": name, "cases": {}, "metadata": {
            "binary": str(binary), "sha256": sha256(binary.read_bytes()).hexdigest(),
            "first_ms": "spawn to first complete stdout line including parse and JIT",
            "total_ms": "spawn to process completion for one query",
            "warm_ms": "per answer in a repeated query block after parse and JIT",
        }}
    with TemporaryDirectory() as tmp:
        single = Path(tmp) / "single.no"
        repeated = Path(tmp) / "repeated.no"
        control = Path(tmp) / "control.no"
        for key, case in selected.items():
            if case.control:
                control.write_text(case.control.program + case.control.query)
            if not case.path:
                single.write_text(case.program + case.query)
            repeated.write_text(case.program + case.query * ((args.warmups + 1) * case.batch))
            # Alternate the order of a pair to distribute drift across binaries.
            for i in range(args.warmups + args.samples):
                for name in (reversed(binaries) if i % 2 else binaries):
                    cases = results[name]["cases"]
                    if "limit" in cases.get(key, {}):
                        continue
                    binary = binaries[name]
                    phase = "control"
                    try:
                        # A bounded engine can miss both a true and a false goal.
                        if i == 0 and case.control:
                            observe(binary, control, case.control, 0, args.timeout, cpus)
                        phase = "cold"
                        row = observe(binary, case.path or single, case, 0, args.timeout, cpus)
                        if i < args.warmups:
                            continue
                        phase = "warm"
                        row.update(observe(binary, repeated, case, args.warmups, args.timeout, cpus))
                    except (ResourceLimit, TimeoutError) as exc:
                        # A limit invalidates this entire series, including earlier rounds.
                        cases[key] = {"limit": f"{phase} round {i+1}: {exc}"}
                        continue
                    except (ValueError, OSError, RuntimeError) as exc:
                        raise RuntimeError(f"{key} on {name}, {phase} round {i+1}: {exc}") from exc
                    data = cases.setdefault(key, {})
                    for metric, value in row.items():
                        data.setdefault(metric, []).append(value)
    for name, binary in binaries.items():
        if sha256(binary.read_bytes()).hexdigest() != results[name]["metadata"]["sha256"]:
            raise RuntimeError(f"{name} changed during measurement")


def compare(args, selected, results):
    for name in args.compare:
        adapter = importlib.import_module(name)
        result = adapter.run(list(selected), samples=args.samples, warmups=args.warmups,
                             timeout=args.timeout)
        if not result["cases"]:
            raise ValueError(f"no matching cases for {name}")
        for key, row in result["cases"].items():
            if key not in selected:
                raise ValueError(f"unexpected {name} case {key}")
            if "limit" in row:
                if set(row) != {"limit"} or not isinstance(row["limit"], str) or not row["limit"]:
                    raise ValueError(f"invalid {name} limit for {key}")
                continue
            for metric in ("first_ms", "warm_ms"):
                times = row[metric]
                if (len(times) != args.samples
                        or not all(math.isfinite(x) and x > 0 for x in times)):
                    raise ValueError(f"bad {name} samples for {key}")
        results[name] = result


def summary(report):
    if report["error"] is not None and report["status"] != "limited":
        return "**Failed.** See the JSON or stderr for the failing measurement.\n"
    lines = ["Median wall times in ms for verified answers. Ratios are No / baseline.",
             "", "| Case | Backend | First | Total | Warm | Setup | First ratio | Warm ratio |",
             "|---|---|---:|---:|---:|---:|---:|---:|"]
    runs = report["backends"]
    for key in runs["no"]["cases"]:
        for name, backend in runs.items():
            if key not in backend["cases"]:
                continue
            row = backend["cases"][key]
            scores = ["n/a" if None in row.get(k, ()) else f"{median(row[k]):.5f}" if k in row else "—"
                      for k in ("first_ms", "total_ms", "warm_ms", "setup_ms")]
            ratios = ["—", "—"]
            base = runs["baseline"]["cases"][key] if "baseline" in runs else None
            if "limit" in row:
                scores[0] = "**limit**"
            elif name == "no" and base and "limit" not in base:
                ratios = ["n/a" if None in row[k] + base[k] else f"{median(row[k]) / median(base[k]):.3f}"
                          for k in ("first_ms", "warm_ms")]
            lines.append("| " + " | ".join([key, name, *scores, *ratios]) + " |")
    if report["error"]:
        lines[:0] = ["**Incomplete.** Resource limits left these rows unscored.", "",
                     *[f"- {msg}" for msg in report["error"].splitlines()], ""]
    if any(None in r.get("warm_ms", ()) for b in runs.values() for r in b["cases"].values()):
        lines += ["", "n/a means the reader received a whole measured block with warmups."]
    if report["config"]["compare"]:
        lines += ["", "Reference backends use their own setup boundaries. See JSON metadata."]
    return "\n".join(lines) + "\n"


def main():
    cases = corpus(extended=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no", type=Path, default=ROOT / "target/release/no")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--compare", choices=("zkfol", "twelf"), action="append", default=[])
    parser.add_argument("--case", choices=cases, action="append")
    parser.add_argument("--cpu", type=int, help="pin solver processes to one CPU on Linux")
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--markdown", type=Path)
    args = parser.parse_args()
    if min(args.samples, args.warmups) < 1 or not 0 < args.timeout < math.inf:
        parser.error("samples, warmups and timeout must be positive and finite")
    selected = {name: cases[name] for name in (args.case or corpus())}
    report = {
        "version": 1, "status": "complete", "error": None, "backends": {},
        "config": {**vars(args), "host": platform.platform(), "python": platform.python_version(),
                   "clock": "perf_counter_ns", "order": "alternating by round",
                   "cases": {k: {"batch": c.batch,
                                 "sha256": sha256((c.program+c.query).encode()).hexdigest()}
                             for k, c in selected.items()}},
    }
    try:
        solver = observer = None
        if hasattr(os, "sched_getaffinity"):
            available = os.sched_getaffinity(0)
            cpu = min(available) if args.cpu is None else args.cpu
            if cpu not in available:
                raise ValueError("choose an available CPU")
            solver = {cpu}
            observer = available - solver or None
            report["config"]["cpu"] = cpu
        elif args.cpu is not None:
            raise ValueError("--cpu requires CPU affinity support")
        with pinned(observer):
            measure(args, selected, report["backends"], solver)
        with pinned(solver):
            compare(args, selected, report["backends"])
        limits = [f"{key} on {name}: {row['limit']}"
                  for name, backend in report["backends"].items()
                  for key, row in backend["cases"].items() if "limit" in row]
        if limits:
            report.update(status="limited", error="\n".join(limits))
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, ImportError, KeyError) as exc:
        report.update(status="failed", error=str(exc))
    if report["error"]:
        print(report["error"], file=sys.stderr)
    text = summary(report)
    print(text, end="")
    if args.json:
        args.json.write_text(json.dumps(report, default=str, indent=2) + "\n")
    if args.markdown:
        args.markdown.write_text(text)
    return int(report["error"] is not None)


if __name__ == "__main__":
    sys.exit(main())
