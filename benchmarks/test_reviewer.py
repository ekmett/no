"""Opt-in checks for the review schedule and its LF evidence."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from cases import ROOT
import reviewer


class Reviewer(unittest.TestCase):
    def test_windows(self):
        case = reviewer.booking(6, True)
        # Either of the first two days in each worker's window works.
        days = [1, 3, 4, 5, 6, 7]
        for shift in (0, 1):
            self.assertTrue(case.validate("plan " + json.dumps(
                days[shift:] + days[:shift] + [8, 9, 9])))
        # All dates are distinct, but the first worker is unavailable.
        self.assertFalse(case.validate("plan " + json.dumps(days[::-1] + [8, 9, 9])))
        for end in ([8, 8, 9], [8, 9, 8], [8, 9, 10]):
            self.assertFalse(case.validate("plan " + json.dumps(days + end)))

    def test_review(self):
        no = os.environ.get("NO", ROOT / "target/release/no")
        check = os.environ.get("NO_CHECK", ROOT / "target/release/no-check")
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "review.no"
            claim = Path(tmp) / "review.proof"
            for name, case in reviewer.cases().items():
                source.write_text(case.program + case.query)
                answer = subprocess.check_output([no, source], text=True, timeout=30)
                self.assertTrue(case.validate(answer.strip()), name)
                if name == "overtime12":
                    for flag in ("--proof", "--proof-graph"):
                        claim.write_bytes(subprocess.check_output([no, flag, source], timeout=30))
                        subprocess.check_output([check, "--verify-proof", claim, source], timeout=30)


if __name__ == "__main__":
    unittest.main()
