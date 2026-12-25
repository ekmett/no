import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import cases
import solve


class Latency(unittest.TestCase):
    def test_cases(self):
        catalog = cases.corpus()
        self.assertNotEqual(catalog["fib12"].program, catalog["recursive12"].program)
        self.assertEqual(catalog["fib12"].answers, catalog["recursive12"].answers)
        self.assertGreater(len(catalog["choices"].answers), 1)

    def test_integrity(self):
        # A valid prefix must never give a truncated or failed process a time.
        case = cases.Case("", "", ("a", "b"))
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / "emit.py"

            def observe(source, warmups=0, timeout=5):
                script.write_text(source)
                return solve.observe(sys.executable, script, case, warmups, timeout)

            for output in ("a", "b"):
                self.assertIn("first_ms", observe(f"print('{output}')"))
            for source in ("print('wrong')", "print('a', end='')", "print('a'); print('b')",
                           "print('a'); raise SystemExit(2)"):
                with self.assertRaises((ValueError, RuntimeError)):
                    observe(source)
            row = observe("import os; os.write(1, b'a\\nb\\n')", warmups=1)
            self.assertIsNone(row["warm_ms"])
            self.assertEqual(row["warm_answers"], 0)
            with self.assertRaises(TimeoutError):
                observe("import time; print('a', flush=True); time.sleep(60)", timeout=0.1)

    def test_reverse48(self):
        self.check_reverse(48)

    def test_reverse64(self):
        self.check_reverse(64)

    def check_reverse(self, length):
        # Long enough for shared tails in many different proof positions.
        # Require a full checked answer, independent of any time or step count.
        xs = [0, 1, 2, 3] * (length // 4)
        goal = f"rev {cases.sequence(xs)}"
        answer = f"{goal} {cases.sequence(xs[::-1])}"
        program = cases.corpus()["reverse"].program
        case = cases.Case(program, f"%query {goal} _.\n", (answer,))
        binary = os.environ.get("NO", cases.ROOT / "target/release/no")
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "reverse.no"
            source.write_text(case.program + case.query)
            solve.observe(binary, source, case, 0, 30)
            graph = subprocess.check_output([binary, "--proof-graph", source], timeout=30)
            self.assertTrue(graph.startswith(b"NO-LF-1\n"))
            cert = Path(tmp) / "reverse.dag"
            cert.write_bytes(graph)
            subprocess.run([binary, "--verify-proof", cert, source],
                           check=True, capture_output=True, timeout=30)
            self.assertEqual(graph, subprocess.check_output(
                [binary, "--compile-proof", cert, source], timeout=30))

    def test_cli(self):
        binary = os.environ.get("NO", cases.ROOT / "target/release/no")
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "timings.json"
            cmd = [sys.executable, str(Path(solve.__file__)), "--no", binary,
                   "--baseline", binary, "--samples", "2", "--warmups", "1",
                   "--json", report]
            result = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            data = json.loads(report.read_text())
            self.assertIsNone(data["error"])
            for run in data["backends"].values():
                self.assertEqual(run["cases"].keys(), cases.corpus().keys())
                for row in run["cases"].values():
                    self.assertEqual(len(row["first_ms"]), 2)
                    self.assertTrue(all(a <= b for a, b in zip(row["first_ms"], row["total_ms"])))
                    for ms, count in zip(row["warm_ms"], row["warm_answers"]):
                        self.assertEqual(ms is None, count == 0)
                        if count:
                            self.assertGreater(ms, 0)


if __name__ == "__main__":
    unittest.main()
