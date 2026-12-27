"""Time fresh %synth processes through independent graph verification."""

import argparse
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from cases import ROOT
from solve import ResourceLimit, pinned


GENERATED = ("pairs", "easy", "scarce")
ROSTERS = ("roster", "roster-early")
SHIPPED = {"ledger": "ledger.lno", "relays": "relays.lno",
           "evidence": "evidence.no", "transpose": "transpose.no"}


def depth(value):
    if value == "ordinary":
        return value
    n = int(value)
    if not 0 <= n <= 256:
        raise argparse.ArgumentTypeError("depth must be ordinary or in 0..256")
    return n


def roster(n, early):
    """The same dispatch needs three compatible choices and four certificates."""
    declarations = []
    for role in ("technician", "van", "instrument"):
        declarations.append(f"{role} : type")
        declarations.extend(f"{role}{i} : {role}" for i in range(n))
    last = n - 1
    declarations.extend(["working : technician -> type",
                         f"available{last} : working technician{last}"])
    for relation, a, b in (("licensed", "technician", "van"),
                           ("equipped", "van", "instrument")):
        declarations.append(f"{relation} : {a} -> {b} -> type")
        declarations.extend(f"{relation}{i} : {relation} {a}{i} {b}{i}" for i in range(n))
    declarations.extend(["ready : instrument -> type",
                         f"serviceable{last} : ready instrument{last}"])
    lead = "%synth lead : technician"
    van = "%synth transport : van"
    device = "%synth device : instrument"
    permit = "%synth edge1 : licensed lead transport"
    kit = "%synth edge2 : equipped transport device"
    duty = "%synth duty : working lead"
    status = "%synth status : ready device"
    if early:
        goals = [lead, duty, van, permit, device, kit, status]
    else:
        goals = [lead, van, device, permit, kit, duty, status]
    return "\n".join(declarations + goals) + "\n"


def program(kind, n):
    if kind in ROSTERS:
        return roster(n, kind == "roster-early")
    if kind == "pairs":
        return ("ledger : type\n"
                f"subtotal : {'int -o ' * (n - 1)}ledger\n"
                f"post : {'int -o ' * n}ledger\n"
                f"%synth close : {'(nat -o nat) -o ' * n}{'nat -o ' * n}ledger\n")
    adapters = ["pickP : plain -o any\n", "pickR : rare -o any\n"]
    if kind == "scarce":
        adapters.reverse()
    rare = "rare -o " * n
    return ("key : type\npass : key -> type\nreceipt : key -> type\n"
            "plain : type\nrare : type\nany : type\n" + "".join(adapters) +
            f"finish : {{0 k : key}} -> pass k -o {'any -o ' * n}{rare}receipt k\n"
            f"%synth deliver : (0 k : key) -> pass k -o {'plain -o ' * n}{rare}receipt k\n")


def invoke(cmd, timeout, expected=None):
    try:
        p = subprocess.run(cmd, capture_output=True, stdin=subprocess.DEVNULL, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        if expected is None and not exc.output and not exc.stderr:
            raise ResourceLimit("producer timeout") from exc
        raise RuntimeError(f"{cmd[0]} timed out") from exc
    if expected is None and p.returncode == 2 and not p.stdout:
        # Paired runs can span revisions. Declaration failures carry a
        # location. A whole search names its goal on a depth limit.
        diagnostic = re.fullmatch(
            rb"no: (LF declaration at line [1-9][0-9]* \(near line [1-9][0-9]*\): )?([^\n]+)\n",
            p.stderr)
        if diagnostic:
            site, reason = diagnostic.groups()
            bound = rb"unresolved: no inhabitant found within the synthesis bound"
            if not site:
                bound += rb" for [a-z][a-zA-Z0-9_']*"
            if reason == b"LF step budget exhausted" or re.fullmatch(bound, reason):
                raise ResourceLimit(reason.decode())
    if p.returncode or p.stderr:
        raise RuntimeError(f"{cmd[0]} exited {p.returncode}, stderr {p.stderr[:400]!r}")
    if expected is None:
        if not p.stdout.startswith(b"NO-LF-1\n") or not p.stdout.endswith(b"\n"):
            raise ValueError("missing or malformed graph")
    elif p.stdout != expected:
        raise ValueError(f"unexpected {cmd[0]} verdict {p.stdout[:200]!r}")
    return p.stdout


def observe(args, binary, source, dag):
    bound = [] if args.synth_depth == "ordinary" else ["--synth-depth", str(args.synth_depth)]
    start = perf_counter_ns()
    data = invoke([binary, "--proof-graph", "--steps", str(args.steps), *bound, source], args.timeout)
    produced = perf_counter_ns()
    # These cases contain only synthesis requests. Replay against the
    # original source rejects any missing, extra or mismatched judgment.
    n = data.count(b"\nbind ")
    if not n:
        raise ValueError("graph contains no synthesis judgments")
    verdict = f"verified {n} LF obligation{'s' if n != 1 else ''}\n".encode()
    dag.write_bytes(data)
    ready = perf_counter_ns()
    invoke([args.no_check, "--verify-proof", dag, source], args.timeout, verdict)
    checked = perf_counter_ns()
    row = dict(producer_ms=(produced - start) / 1e6, replay_ms=(checked - ready) / 1e6,
               checked_ms=(checked - start) / 1e6)
    if args.lean:
        start = perf_counter_ns()
        invoke([args.lean, "--verify-relative", source, dag], args.timeout, b"accept relative LF graph\n")
        row["lean_ms"] = (perf_counter_ns() - start) / 1e6
    return dict(row, graph_bytes=len(data), graph_sha256=sha256(data).hexdigest())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def measure(args, binaries, source, dag):
    before = digest(source)
    rows = {name: {"samples": []} for name in binaries}
    for i in range(args.samples):
        for name in (reversed(binaries) if i % 2 else binaries):
            if "limit" in rows[name]:
                continue
            try:
                rows[name]["samples"].append(observe(args, binaries[name], source, dag))
            except ResourceLimit as exc:
                rows[name]["limit"] = f"round {i+1}: {exc}"
            except (ValueError, RuntimeError, OSError) as exc:
                raise RuntimeError(f"{source.name} on {name}, round {i+1}: {exc}") from exc
    if digest(source) != before:
        raise RuntimeError(f"{source} changed during measurement")
    for name, row in rows.items():
        if "limit" in row:
            print(f"{source.stem} {name}: {row['limit']}")
            continue
        med = {key: median(s[key] for s in row["samples"])
               for key in row["samples"][0] if key.endswith("_ms")}
        row["median"] = med
        print(source.stem, name, *(f"{key}={ms:.3f}" for key, ms in med.items()))
    if "baseline" in rows and all("median" in row for row in rows.values()):
        ratio = rows["no"]["median"]["checked_ms"] / rows["baseline"]["median"]["checked_ms"]
        print(f"{source.stem} checked ratio={ratio:.3f}")
    return dict(source_sha256=before, runs=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no", type=Path, default=os.getenv("NO", ROOT / "target/release/no"))
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--no-check", type=Path, default=os.getenv("NO_CHECK", ROOT / "target/release/no-check"))
    parser.add_argument("--lean", type=Path, help="also require this no-lean's relative check")
    parser.add_argument("--case", choices=(*SHIPPED, *GENERATED, *ROSTERS), action="append")
    parser.add_argument("--size", type=int, action="append", help="generated widths (default 6 and 16)")
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--steps", type=int, default=1_000_000)
    parser.add_argument("--synth-depth", type=depth, default=4, metavar="N|ordinary",
                        help="pass depth 0..256 (default 4) or omit the producer flag with ordinary")
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    sizes = args.size or [6, 16]
    if args.samples < 1 or args.steps < 1 or min(sizes) < 2:
        parser.error("samples and steps must be positive, size must be at least 2")
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("timeout must be positive and finite")
    if args.cpu is not None and (not hasattr(os, "sched_getaffinity")
                                 or args.cpu not in os.sched_getaffinity(0)):
        parser.error("--cpu requires an available Linux CPU")
    binaries = {"no": args.no.resolve()}
    if args.baseline:
        binaries["baseline"] = args.baseline.resolve()
    args.no_check = args.no_check.resolve()
    tools = dict(binaries, replay=args.no_check)
    if args.lean:
        args.lean = args.lean.resolve()
        tools["lean"] = args.lean
    names = {k: dict(path=str(p), sha256=digest(p)) for k, p in tools.items()}
    cases = {}
    with pinned({args.cpu} if args.cpu is not None else None), TemporaryDirectory() as tmp:
        for kind in dict.fromkeys(args.case or ("ledger", *GENERATED)):
            for n in ([None] if kind in SHIPPED else dict.fromkeys(sizes)):
                if kind in SHIPPED:
                    source = ROOT / "examples" / SHIPPED[kind]
                else:
                    source = Path(tmp) / f"{kind}{n}.no"
                    source.write_text(program(kind, n), encoding="utf-8")
                cases[source.stem] = measure(args, binaries, source, Path(tmp) / "proof.dag")
    for k, path in tools.items():
        if digest(path) != names[k]["sha256"]:
            raise RuntimeError(f"{path} changed during measurement")
    limited = any("limit" in row for case in cases.values() for row in case["runs"].values())
    if args.json:
        report = dict(version=1, status="limited" if limited else "complete", host=platform.platform(),
                      argv=[sys.executable, *sys.argv], cwd=str(Path.cwd()), options=vars(args),
                      binaries=names, cases=cases)
        args.json.write_text(json.dumps(report, default=str, indent=2) + "\n")
    return int(limited)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (RuntimeError, OSError, ValueError) as exc:
        print(f"benchmark failed: {exc}", file=sys.stderr)
        sys.exit(2)
