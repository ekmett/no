"""Opt-in reference measurements using a prebuilt, external zkFOL test build."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import dispatch
from cases import SOLUTION
from scheduling import feasible, instances, valid


# Several No encodings correspond to the same upstream relation and input.
QUERIES = {
    f"{encoding}{n}": f"sudoku{n}"
    for encoding in ("scalar", "list")
    for n in (17, 80, 81)
}
QUERIES.update(fib12="fib12", recursive12="fib12", total32="total32")


def _check(name, rows, samples, warmups, work, bids=None):
    if name.startswith("sudoku"):
        grid = [list(map(int, SOLUTION[i:i + 9])) for i in range(0, 81, 9)]
        expected = [grid]
    elif name == "fib12":
        expected = [12, 144]
    elif name == "total32":
        inputs = list(range(1, 33))
        expected = [inputs, sum(inputs)]
    elif bids is not None:
        quotes, cap, _ = bids
        allowed = [(crew, price) for crew, price in dispatch.schedules(quotes) if price <= cap]
    elif work is not None:
        possible = feasible(work)
    else:
        raise ValueError(f"unexpected zkFOL query {name}")

    if len(rows) != samples + warmups:
        raise RuntimeError(f"missing zkFOL measurements for {name}")
    limit = None
    for i, row in enumerate(rows):
        # A limit in this series must not conceal a malformed neighboring reply.
        if any(type(row.get(k)) is not int or row[k] <= 0
               for k in ("first_ns", "setup_ns", "warm_ns")):
            raise ValueError(f"invalid zkFOL timing for {name} at iteration {i + 1}")
        if row.get("error") == "unresolved_within_budget" and "answer" not in row:
            limit = limit or f"round {i+1}: AL reduction budget exhausted"
            continue
        if "error" in row:
            raise RuntimeError(f"unresolved zkFOL query {name}: {row['error']}")
        answer = row["answer"]
        if bids is not None:
            if allowed:
                correct = (isinstance(answer, list) and len(answer) == 3
                           and type(answer[0]) is int and answer[0] == cap
                           and isinstance(answer[1], list) and all(type(c) is int for c in answer[1])
                           and type(answer[2]) is int and (answer[1], answer[2]) in allowed)
            else:
                correct = answer is None
        elif work is None:
            correct = answer == expected
        elif possible:
            correct = (isinstance(answer, list) and len(answer) == 4
                       and answer[:3] == [work, 0, 0] and valid(work, answer[3]))
        else:
            correct = answer is None
        if not correct:
            raise ValueError(f"incorrect zkFOL answer for {name} at iteration {i + 1}")
    if limit:
        return {"limit": limit}
    return {
        f"{key}_ms": [row[f"{key}_ns"] / 1e6 for row in rows[warmups:]]
        for key in ("first", "warm", "setup")
    }


def run(cases, *, samples, warmups, timeout):
    """Run fresh queries in one VM. CPU affinity is inherited from the driver."""
    selected = {case: QUERIES[case] for case in cases if case in QUERIES}
    jobs = {name: work for name, work in instances() if name in cases}
    bids = {name: request for name, request in dispatch.requests() if name in cases}
    selected.update((name, name) for name in [*jobs, *bids])
    result = {"backend": "zkfol", "metadata": {}, "cases": {}}
    if not selected:
        return result
    if samples < 1 or warmups < 0:
        raise ValueError("expected positive samples and nonnegative warmups")
    if not os.environ.get("ZKFOL_ROOT"):
        raise RuntimeError("set ZKFOL_ROOT to an external zkFOL checkout")
    root = Path(os.environ["ZKFOL_ROOT"]).resolve()
    build = Path(os.environ.get("ZKFOL_BUILD", root / "_build/test")).resolve()
    if not ((root / "config/config.exs").is_file() and
            (build / "lib/zkfol/ebin/zkfol.app").is_file()):
        raise RuntimeError("check ZKFOL_ROOT and the compiled test build in ZKFOL_BUILD")
    elixir = shutil.which("elixir")
    if not elixir:
        raise RuntimeError("put Elixir and Erlang on PATH to use the zkFOL adapter")

    revision = None
    if (root / ".git").exists() and shutil.which("git"):
        revision = subprocess.check_output(
            ["git", "-C", str(root), "rev-parse", "HEAD"], text=True, timeout=timeout
        ).strip()
    names = list(dict.fromkeys(selected.values()))
    script = Path(__file__).with_name("solve.exs").resolve()
    command = [str(Path(elixir).absolute()), "-pa", str(build / "lib/*/ebin"),
               str(script), str(samples + warmups), *names]
    # AL's test store lives under cwd. Give each VM a separate, disposable store.
    with tempfile.TemporaryDirectory(prefix="zkfol-") as work:
        env = dict(os.environ, ZKFOL_ROOT=str(root), MIX_ENV="test", TMPDIR=work,
                   ERL_FLAGS="+S 1:1 +SDcpu 1 +SDio 1", RAYON_NUM_THREADS="1")
        (Path(work) / "jobs.json").write_text(json.dumps(jobs))
        (Path(work) / "bids.json").write_text(json.dumps(bids))
        subprocess.run(command, cwd=work, env=env, timeout=timeout, check=True,
                       stdout=subprocess.DEVNULL)
        data = json.loads((Path(work) / "answers.json").read_text())

    measurements = {}
    for name in names:
        rows = data["cases"][name]
        control = {}
        if name in bids and name.startswith("overbid"):
            quotes, cap, early = bids[name]
            control = _check(name, rows[:1], 1, 0, None, (quotes, cap + 1, early))
            rows = rows[1:]
        measurement = _check(name, rows, samples, warmups, jobs.get(name), bids.get(name))
        measurements[name] = ({"limit": "control " + control["limit"]}
                              if "limit" in control else measurement)
    result["metadata"] = {
        **data["metadata"],
        "binary": Path(elixir).name,
        "checkout": revision,
        "erl_flags": env["ERL_FLAGS"],
        "queries": selected,
        "first_ms": "Query.open through first ground Query.next answer",
        "warm_ms": "Query.next on a fresh open query",
        "setup_ms": "Query.open including AL installation",
    }
    result["cases"] = {case: measurements[name] for case, name in selected.items()}
    return result
