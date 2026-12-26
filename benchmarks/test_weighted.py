"""Check the rectangle constraints and actual first answers."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from cases import ROOT, corpus
import weighted


class Weighted(unittest.TestCase):
    def test_layouts(self):
        default = corpus()
        extended = corpus(extended=True)
        for n in (5, 6, 8):
            name = f"weighted{n}"
            self.assertNotIn(name, default)
            case = extended[name]
            self.assertTrue(case.validate("cost " + "10 12 " * n + str(120*n)))
            # Three unequal products also total 360.
            self.assertTrue(case.validate("cost 8 14 8 10 12 14 " + "12 10 " * (n-3) + str(120*n)))

        valid = extended["weighted5"].validate
        # The first two prefixes preserve the sum with an illegal dimension.
        for prefix in ("7 12 12 13", "8 15 10 12", "10 12 10 11", "10 12", "x 12 10 12"):
            self.assertFalse(valid(f"cost {prefix} 10 12 10 12 10 12 600"))
        for line in ("no_answer", "budget_exhausted", "cost " + "10 12 " * 5 + "601"):
            self.assertFalse(valid(line))

    def test_answers(self):
        no = os.environ.get("NO", ROOT / "target/release/no")
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "blocks.no"
            for name, case in weighted.cases().items():
                with self.subTest(case=name):
                    source.write_text(case.program + case.query)
                    answer = subprocess.check_output([no, source], text=True, timeout=30)
                    self.assertTrue(case.validate(answer.removesuffix("\n")), answer)


if __name__ == "__main__":
    unittest.main()
