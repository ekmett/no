"""Compare a saved primitive build with this checkout. Run from the project root."""
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile
import time

old, current = Path(sys.argv[1]), Path(sys.argv[2])
baseline = old / "no"
rng = random.Random(2026)


def trial(exe, path, *args):
    start = time.perf_counter_ns()
    out = subprocess.check_output([exe, *args, path], timeout=60)
    return (time.perf_counter_ns() - start) / 1e6, out


def minimum(exe, path, answer):
    lo, hi = 0, 1_000_000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        _, out = trial(exe, path, "--steps", str(mid))
        if out == answer:
            hi = mid
        else:
            assert out == b"budget_exhausted\n"
            lo = mid
    return hi


with tempfile.TemporaryDirectory() as work:
    for puzzle in ["sudoku.no", "vector-sudoku.no"]:
        inputs = [(baseline, old / puzzle), (current, Path("examples") / puzzle)]
        answer = trial(*inputs[0])[1]
        assert answer.startswith(b"puzzle ") and trial(*inputs[1])[1] == answer
        steps = [minimum(exe, src, answer) for exe, src in inputs]
        print(puzzle, "minimum steps (old, specialized)", steps, flush=True)
        assert steps[0] == steps[1]
        times = {}
        for count in [1, 64]:
            cases = []
            for i, (exe, src) in enumerate(inputs):
                decl, query = src.read_text().split("%query puzzle")
                path = Path(work) / f"{i}.no"
                request = "%query puzzle" + query.rstrip("\n") + "\n"
                path.write_text(decl + request * count)
                cases.append((exe, path))
                times[i, count] = []
            for rep in range(13):
                for i in rng.sample([0, 1], 2):
                    ms, out = trial(*cases[i])
                    assert out == answer * count
                    if rep:
                        times[i, count].append(ms)
            print(count, "queries median wall ms", [round(statistics.median(times[i, count]), 3) for i in range(2)], flush=True)
        slopes = [(statistics.median(times[i, 64])-statistics.median(times[i, 1]))/63 for i in range(2)]
        print("incremental ms per query", [round(x, 3) for x in slopes], flush=True)
        ms, out = trial(current, inputs[1][1], "--no-jit")
        print("scalar with default budget", out[:25], round(ms,3), "ms", flush=True)
