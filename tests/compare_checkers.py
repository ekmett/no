"""Run independent checker comparisons with one log per suite."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/compare_checkers.py NO NO_CHECK NO_LEAN NO_REPLAY")

no, checker, lean, replay = sys.argv[1:]

# Start the longest suite first. Either worker can take the next suite.
suites = [
    ("spine", no, checker, lean, replay),
    ("relative", no, checker, lean),
    ("events", no, checker, lean),
    ("event_proofs", no, replay, lean, checker),
    ("schedule", no, lean, checker),
    ("answer_support", no, checker, lean),
    ("signed", no, replay, lean, checker),
    ("judgment", no, replay, lean, checker),
    ("rule_tree", no, checker, lean),
]


def check(suite):
    name, *args = suite
    script = Path(__file__).with_name(f"{name}.py")
    return subprocess.run([sys.executable, script, *args],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


failed = []
with ThreadPoolExecutor(max_workers=2) as pool:
    for (name, *_), result in zip(suites, pool.map(check, suites)):
        print(f"::group::tests/{name}.py (exit {result.returncode})", flush=True)
        sys.stdout.buffer.write(result.stdout)
        print("\n::endgroup::")
        if result.returncode:
            failed.append(name)
if failed:
    raise SystemExit("Failed comparisons: " + ", ".join(failed))
