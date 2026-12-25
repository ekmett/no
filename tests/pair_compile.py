"""Compare the complete automatic separator census with normalized source factors."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Usage: python3 tests/pair_compile.py NO [LEAN] (without -O)")
no = Path(sys.argv[1]).resolve()
formal = Path(__file__).resolve().parents[1] / "formal"
lean = [Path(sys.argv[2]).resolve()] if len(sys.argv) == 3 else ["lake", "env", "lean"]


def compare(ports, groups, *args):
    run = subprocess.run([no, "--separator", "16", "auto", *args, source],
                         check=True, capture_output=True, text=True)
    reports = run.stderr.splitlines()
    assert len(reports) == len(groups), run.stderr
    records = iter(run.stdout.splitlines())
    used_pair = False
    for rows, report in zip(groups, reports):
        fields = dict(item.split("=", 1) for item in report.split() if "=" in item)
        assert int(fields["witnesses"]) == len(rows), report
        if "outer" in fields:
            if "argument" in fields:
                arg = int(fields["argument"])
                assert 1 <= arg <= len(ports)
                inner = ports[arg - 1]
            else:
                inner = int(fields["wire"])
            assert {int(fields["outer"]), inner} == set(ports[:2]), report
            used_pair = True
        if rows:
            expected = ["$values " + " ".join(map(str, row)) for row in rows]
            assert sorted(next(records) for _ in rows) == sorted(expected), report
        else:
            assert next(records) == "no_answer", report
    assert next(records, None) is None
    return used_pair


def exercise(order, s_hi=1, t_hi=7):
    source.write_text(f"""
        paired : nat -> nat -> nat -> nat -> nat -> nat -> type =
          s t a b c k =>
            not (lt s 0) & not (lt {s_hi} s) &
            not (lt t 5) & not (lt {t_hi} t) &
            not (lt a 0) & not (lt 6 a) & not (lt a 0) & not (lt 5 a) &
            not (ne a k) & not (lt k a) & {order} ne k s & ne a t &
            not (lt b 0) & not (lt 6 b) & lt b t & ne s b &
            not (lt c 0) & not (lt 6 c) & ne c s & ne s c & ne c t.
        %query paired _ _ I _ _ I.
    """)
    air = subprocess.check_output([no, "--air", "16", source], text=True)
    ports, groups = json.loads(subprocess.check_output(
        [*lean, "-j1", "-DwarningAsError=true", "--run", "PairCompileCases.lean", source],
        cwd=formal, text=True, input=air, env=dict(os.environ, LEAN_NUM_THREADS="1")))
    used = compare(ports, groups[:1])
    # Pin A through both aliases, dropping it and changing B in between.
    cases.write_text("6=3\n4=4\n3=0\n3=3\n")
    pinned = compare(ports, groups[1:], "--cases", cases)
    if order == forward:
        assert used and pinned
        assert groups[1] == groups[4] and groups[1] and groups[2] and not groups[3]
    return set(map(tuple, groups[0]))


with tempfile.TemporaryDirectory() as tmp:
    source, cases = Path(tmp) / "pair.no", Path(tmp) / "pins"
    forward = "not (lt a s) &"
    original = exercise(forward)
    discarded = exercise("")
    reversed_rows = exercise("not (lt s a) &")
    # The retained A != S makes opposite directions complementary.
    assert original and reversed_rows and original.isdisjoint(reversed_rows)
    assert original | reversed_rows == discarded
    # Reverse the width preference while retaining the source port order.
    other_widths = exercise(forward, s_hi=2, t_hi=6)
    print("Pair witnesses", len(original), len(discarded), len(reversed_rows), len(other_widths))
