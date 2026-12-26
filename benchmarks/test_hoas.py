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
            for key, case in cases.items():
                if case.control is not None:
                    continue
                source.write_text(case.program + case.query)
                output = subprocess.check_output([no, source], text=True, timeout=30)
                self.assertEqual(output, case.answers[0] + "\n", key)
                proof.write_bytes(subprocess.check_output([no, "--proof", source], timeout=30))
                graph = Path(tmp) / "eval.graph"
                graph.write_bytes(subprocess.check_output([no, "--proof-graph", source], timeout=30))
                self.assertEqual(graph.read_bytes(), subprocess.check_output(
                    [checker, "--compile-proof", proof, source], timeout=30), key)
                for path in (proof, graph):
                    subprocess.run([checker, "--verify-proof", path, source],
                                   check=True, capture_output=True, timeout=30)
                # Change only the required result. The same derivation must fail.
                for miss in cases.values():
                    if miss.control != case:
                        continue
                    source.write_text(miss.program + miss.query)
                    for path in (proof, graph):
                        rejected = subprocess.run([checker, "--verify-proof", path, source],
                                                  text=True, capture_output=True, timeout=30)
                        self.assertEqual(rejected.returncode, 2)
                        self.assertIn("does not match the source query", rejected.stderr)
                    self.assertEqual(subprocess.check_output([no, source], timeout=30), b"no_answer\n")


if __name__ == "__main__":
    unittest.main()
