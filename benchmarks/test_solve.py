import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import cases
import solve
import twelf
import zkfol


class Latency(unittest.TestCase):
    def test_cases(self):
        catalog = cases.corpus()
        self.assertNotEqual(catalog["fib12"].program, catalog["recursive12"].program)
        self.assertEqual(catalog["fib12"].answers, catalog["recursive12"].answers)
        self.assertGreater(len(catalog["choices"].answers), 1)

    def test_twelf_queries(self):
        open_goal = cases.Case("", "%query rev (cons z nil) _\n", ("rev (cons z nil) (cons z nil)",))
        failure = cases.Case("", "%query rev nil (cons z nil)\n", ("no_answer",))
        self.assertEqual(twelf.query(open_goal)[0], b"readDecl\n%query 1 1 rev (cons z nil) R.\n")
        self.assertEqual(twelf.query(failure)[0], b"readDecl\n%query 0 1 rev nil (cons z nil).\n")

    def test_fibonacci_inputs(self):
        catalog = cases.corpus(extended=True)
        binary = os.environ.get("NO", cases.ROOT / "target/release/no")
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "fib.no"
            for name in ("fib12", "recursive12", "doubling12"):
                case = catalog[name]
                self.assertEqual(case.answers, ("fib 12 144",))
                source.write_text(case.program + case.query)
                solve.observe(binary, source, case, 0, 30)

        # Only the two recursive inputs share the upstream measurement.
        reference = zkfol.QUERIES["fib12"]
        self.assertEqual(zkfol.QUERIES["recursive12"], reference)
        self.assertNotEqual(zkfol.QUERIES.get("doubling12"), reference)
        timing = dict(first_ns=2, setup_ns=1, warm_ns=1)
        zkfol._check(reference, [dict(timing, answer=[12, 144])], 1, 0, None)
        with self.assertRaises(ValueError):
            zkfol._check(reference, [dict(timing, answer=[11, 144])], 1, 0, None)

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
            with self.assertRaises(solve.ResourceLimit):
                observe("print('budget_exhausted')")
            for bad in ("print('bad'); print('budget_exhausted')",
                        "print('budget_exhausted'); print('bad')",
                        "import sys; print('bad'); print('no: LF answer budget exhausted', "
                        "file=sys.stderr); sys.exit(2)"):
                with self.assertRaisesRegex(ValueError, "unexpected answer"):
                    observe(bad, warmups=1)

    def test_reference_limit(self):
        timing = {"first_ns": 2, "setup_ns": 1, "warm_ns": 1}
        cap = {**timing, "error": "unresolved_within_budget"}
        wrong = {**timing, "answer": [12, 0]}
        self.assertIn("limit", zkfol._check("fib12", [cap], 1, 0, None))
        for rows in ([cap, wrong], [wrong, cap]):
            with self.assertRaisesRegex(ValueError, "incorrect zkFOL answer"):
                zkfol._check("fib12", rows, 1, 1, None)
        with self.assertRaises(RuntimeError):
            zkfol._check("fib12", [{**timing, "error": "heap_exhausted"}], 1, 0, None)

    def test_limits(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            binary = d / "old"
            report = d / "report.json"
            # Simulate a prior release running out of LF fuel on one case.
            binary.write_text(f"""#!{sys.executable}
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
if '%query square _ 144\\n' in text:
    print('no: LF answer budget exhausted', file=sys.stderr)
    sys.exit(2)
if '%query eval ' in text and text.endswith(' _\\n'):
    print('budget_exhausted')
    sys.exit(0)
print('no_answer\\n' * text.count('%query'), end='')
""")
            binary.chmod(0o700)
            no = os.environ.get("NO", cases.ROOT / "target/release/no")
            cmd = [sys.executable, solve.__file__, "--no", no, "--baseline", binary,
                   "--case", "square", "--case", "nonsquare", "--case", "hoasfail4",
                   "--samples", "1",
                   "--warmups", "1", "--json", report]
            proc = subprocess.run(cmd, text=True, capture_output=True)
            self.assertEqual(proc.returncode, 1)
            data = json.loads(report.read_text())
            self.assertEqual(data["status"], "limited")
            self.assertTrue(data["error"])
            prior = data["backends"]["baseline"]["cases"]
            self.assertIn("LF answer budget exhausted", proc.stdout)
            self.assertIn("limit", prior["square"])
            self.assertNotIn("first_ms", prior["square"])
            self.assertIn("first_ms", prior["nonsquare"])
            self.assertIn("control", prior["hoasfail4"]["limit"])
            self.assertIn("first_ms", data["backends"]["no"]["cases"]["hoasfail4"])
            self.assertIn("first_ms", data["backends"]["no"]["cases"]["square"])

    def test_grid4(self):
        no = os.environ.get("NO", cases.ROOT / "target/release/no")
        native = (cases.ROOT / "tests/fixtures/native-grids.no").read_text()
        checked = (cases.EXAMPLES / "grids.no").read_text().partition("%query")[0]
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "board.no"
            layout = cases.EXAMPLES / "grid_layout.no"
            source.with_name(layout.name).write_bytes(layout.read_bytes())

            def boards(program):
                source.write_text(program + "%query all sudoku _ 2")
                return subprocess.check_output([no, source], text=True, timeout=30).splitlines()

            reference = boards(native)
            self.assertEqual(len(set(reference)), 288)
            self.assertCountEqual(boards(checked), reference)

    def test_grid16(self):
        no = os.environ.get("NO", cases.ROOT / "target/release/no")
        checker = os.environ.get("NO_CHECK", cases.ROOT / "target/release/no-check")
        case = cases.corpus(extended=True)["grid16"]
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "grid.no"
            proof = Path(tmp) / "grid.dag"
            source.write_text(case.program + case.query)
            answer = subprocess.check_output([no, source], text=True, timeout=30)
            self.assertEqual(answer.splitlines(), list(case.answers))
            graph = subprocess.check_output([no, "--proof-graph", source], timeout=30)
            self.assertTrue(graph.startswith(b"NO-LF-1\n"))
            proof.write_bytes(graph)
            subprocess.check_output([checker, "--verify-proof", proof, source], timeout=30)
            replay = subprocess.check_output([checker, "--compile-proof", proof, source], timeout=30)
            self.assertEqual(replay, graph)
            # Change one given to duplicate its neighbour.
            changed = case.query.replace("_, 2, 3", "_, 3, 3", 1)
            self.assertNotEqual(changed, case.query)
            source.write_text(case.program + changed)
            result = subprocess.run([checker, "--verify-proof", proof, source],
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 2)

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
        case = cases.Case(program, f"%query {goal} _\n", (answer,))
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
