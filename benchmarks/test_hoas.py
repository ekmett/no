"""Check the evaluator's answers and replay them with the standalone LF checker."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from cases import ROOT, hoas_cases


class Evaluation(unittest.TestCase):
    def test_answers(self):
        no = os.environ.get("NO", ROOT / "target/release/no")
        checker = os.environ.get("NO_CHECK", ROOT / "target/release/no-check")
        cases = hoas_cases()
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "eval.no"
            proof = Path(tmp) / "eval.proof"
            # Bound the proof smoke test independently of the optional scale sweep.
            for key in ("hoas1", "hoas2", "hoas4", "hoas8", "hoas16", "hoasid8", "hoasid16"):
                case = cases[key]
                source.write_text(case.program + case.query)
                output = subprocess.check_output([no, source], text=True, timeout=30)
                self.assertEqual(output, case.answers[0] + "\n", key)
                proof.write_bytes(subprocess.check_output([no, "--proof", source], timeout=30))
                verify = [checker, "--verify-proof", proof, source]
                subprocess.run(verify, check=True, capture_output=True, timeout=30)
                # Change only the required result. The same derivation must fail.
                for miss in cases.values():
                    if miss.control != case:
                        continue
                    source.write_text(miss.program + miss.query)
                    rejected = subprocess.run(verify, text=True, capture_output=True, timeout=30)
                    self.assertEqual(rejected.returncode, 2)
                    self.assertIn("does not match the source query", rejected.stderr)
                    self.assertEqual(subprocess.check_output([no, source], timeout=30), b"no_answer\n")


if __name__ == "__main__":
    unittest.main()
