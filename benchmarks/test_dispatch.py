"""The example, generated clauses and optional reference share an answer set."""

from itertools import product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from cases import EXAMPLES, ROOT
import dispatch
import zkfol


class Dispatch(unittest.TestCase):
    def test_distinct_positions(self):
        # Check all 3^5 choices without relying on the shift generator.
        quotes = dispatch.QUOTES[:5]
        plans = [(list(ws), sum(row[w - 1] for row, w in zip(quotes, ws)))
                 for ws in product((1, 2, 3), repeat=5)
                 if len(set(ws[:3])) == len(set(ws[2:])) == 3]
        self.assertCountEqual(plans, dispatch.schedules(quotes))
        expected = [f"dispatch 100 {ws} {price}" for ws, price in plans]
        no = os.environ.get("NO", ROOT / "target/release/no")
        example = (EXAMPLES / "dispatch.no").read_text().split("%query")[0]
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "all.no"
            for program in (example, dispatch.program(quotes, True),
                            dispatch.program(quotes, False)):
                src.write_text(program + "%query all dispatch 100 _ _.\n")
                rows = subprocess.check_output([no, src], text=True, timeout=15)
                self.assertCountEqual(rows.splitlines(), expected)

    def test_two_bays(self):
        # Both bays quote the same price on one job. Different
        # assignments must survive even when their totals agree.
        quotes = [row[:2] for row in dispatch.QUOTES[:6]] + [[5, 5]]
        rows = [(list(ws), sum(q[i - 1] for q, i in zip(quotes, ws)))
                for ws in product((1, 2), repeat=7)
                if ws[:4].count(1) == ws[3:].count(1) == 2]
        self.assertCountEqual(dispatch.bay_schedules(quotes), rows)
        no = os.environ.get("NO", ROOT / "target/release/no")
        expected = [f"dispatch 100 {ws} {price}" for ws, price in rows]
        with TemporaryDirectory() as d:
            src = Path(d) / "bays.no"
            for early in (False, True):
                src.write_text(dispatch.program(quotes, early, capacity=2) + "%query all dispatch 100 _ _.")
                answers = subprocess.check_output([no, src], text=True, timeout=15)
                self.assertCountEqual(answers.splitlines(), expected)

    def test_order(self):
        cases = dispatch.cases()
        for prefix in ("dispatch9", "overbid9", "bays16", "baysOver16"):
            guard = "atMost" if prefix.startswith("bays") else "allDifferent"
            close, early = cases[prefix], cases[prefix + "early"]
            self.assertEqual((close.query, close.answers), (early.query, early.answers))
            self.assertCountEqual(close.program.splitlines(), early.program.splitlines())
            self.assertLess(early.program.index(guard), early.program.index("element"))
            self.assertGreater(close.program.index(guard), close.program.index("element"))

    def test_outcomes(self):
        no = os.environ.get("NO", ROOT / "target/release/no")
        check = os.environ.get("NO_CHECK", ROOT / "target/release/no-check")
        cases = dispatch.cases()
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "case.no"
            proof = Path(tmp) / "proof"
            for name, case in cases.items():
                src.write_text(case.program + case.query)
                row = subprocess.check_output([no, src], text=True, timeout=15)
                self.assertIn(row.strip(), case.answers, name)
                if not case.control:
                    continue
                src.write_text(case.control.program + case.control.query)
                proof.write_bytes(subprocess.check_output([no, "--proof-graph", src], timeout=15))
                subprocess.check_output([check, "--verify-proof", proof, src], timeout=15)
                src.write_text(case.program + case.query)
                result = subprocess.run([check, "--verify-proof", proof, src],
                                        capture_output=True, timeout=15)
                self.assertEqual(result.returncode, 2)

    def test_reference(self):
        timing = dict(first_ns=2, setup_ns=1, warm_ns=1)
        requests = dict(dispatch.requests())
        good = requests["dispatch9"]
        miss = requests["overbid9"]
        ws = [3, 1, 2, 3, 1, 3, 2, 1, 3]

        def check(bids, answer):
            return zkfol._check("dispatch9", [dict(timing, answer=answer)], 1, 0, None, bids)

        check(good, [42, ws, 42])
        check(miss, None)
        for answer in (None, [42, ws, 41], [42, ws[:-1], 42], [42, [3, True] + ws[2:], 42]):
            with self.assertRaises(ValueError):
                check(good, answer)
        with self.assertRaises(ValueError):
            check(miss, [42, ws, 42])


if __name__ == "__main__":
    unittest.main()
