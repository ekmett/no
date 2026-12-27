import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import synthesis as bench


class Synthesis(unittest.TestCase):
    def test_inputs(self):
        easy = bench.program("easy", 3).splitlines()
        scarce = bench.program("scarce", 3).splitlines()
        plain, rare = "pickP : plain -o any", "pickR : rare -o any"
        adapters = [line for line in easy if line.startswith(("pickP :", "pickR :"))]
        self.assertEqual(adapters, [plain, rare])
        swap = {plain: rare, rare: plain}
        self.assertEqual([swap.get(line, line) for line in easy], scarce)
        finish, = [line for line in scarce if line.startswith("finish :")]
        self.assertEqual(finish.count("rare -o"), 3)
        self.assertEqual(bench.program("pairs", 5).count("(nat -o nat)"), 5)

    def test_roster(self):
        checker = os.getenv("NO_CHECK", bench.ROOT / "target/release/no-check")
        with tempfile.TemporaryDirectory() as tmp:
            source, text, dag = (Path(tmp) / name for name in ("service.no", "proof", "proof.dag"))
            for kind in ("roster", "roster-early"):
                program = bench.program(kind, 3)
                source.write_text(program)
                # Check a known witness in each declaration order independently
                # of which proof the search happens to produce.
                choices = dict(lead="technician2", transport="van2", device="instrument2",
                               duty="available2", edge1="licensed2", edge2="equipped2",
                               status="serviceable2")
                order = [line.split()[1] for line in program.splitlines() if line.startswith("%synth ")]
                self.assertCountEqual(order, choices.keys())
                text.write_text("".join(f"{name} = {choices[name]}\n" for name in order))
                proof = bench.invoke([checker, "--compile-proof", text, source], 30)
                dag.write_bytes(proof)
                bench.invoke([checker, "--verify-proof", dag, source], 30,
                             f"verified {len(order)} LF obligations\n".encode())
                source.write_text(program.replace("ready instrument2", "ready instrument0"))
                with self.assertRaises(RuntimeError):
                    bench.invoke([checker, "--compile-proof", text, source], 30)

    def test_reached_roster(self):
        binary = os.getenv("NO", bench.ROOT / "target/release/no")
        checker = os.getenv("NO_CHECK", bench.ROOT / "target/release/no-check")
        with tempfile.TemporaryDirectory() as tmp:
            source, dag = Path(tmp) / "roster.no", Path(tmp) / "proof.dag"
            for size, wanted in ((64, 63), (127, 126), (128, 42)):
                for kind in ("roster", "roster-early"):
                    data = bench.program(kind, size)
                    # Exercise a middle rank as well as both dyadic
                    # and non-dyadic end positions.
                    data = data.replace(f"working technician{size-1}", f"working technician{wanted}")
                    data = data.replace(f"ready instrument{size-1}", f"ready instrument{wanted}")
                    source.write_text(data)
                    for limits in (["--steps", "10000"], []):
                        try:
                            proof = bench.invoke([binary, "--proof-graph", *limits, source], 30)
                        except bench.ResourceLimit as exc:
                            if not limits:
                                raise
                            self.assertEqual(str(exc), "LF step budget exhausted")
                            continue
                        dag.write_bytes(proof)
                        bench.invoke([checker, "--verify-proof", dag, source], 30,
                                     b"verified 7 LF obligations\n")

    def test_opened_roster(self):
        binary = os.getenv("NO", bench.ROOT / "target/release/no")
        checker = os.getenv("NO_CHECK", bench.ROOT / "target/release/no-check")
        # Delay all certificates until after the three choices. The
        # technician sort and its values name private implementations.
        declarations, goals = bench.program("roster", 16).split("%synth ", 1)
        technicians, vans = declarations.split("van : type", 1)
        aliases = "".join(f"{line} = vault::{line.split()[0]}\n"
                          for line in technicians.splitlines())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "vault.no").write_text(technicians)
            (root / "catalog.no").write_text("%import vault\n" + aliases + "van : type" + vans)
            source, dag = root / "service.no", root / "result.dag"
            source.write_text("%import catalog\n%open catalog\n%synth " + goals)
            dag.write_bytes(bench.invoke([binary, "--proof-graph", source], 30))
            bench.invoke([checker, "--verify-proof", dag, source], 30,
                         b"verified 7 LF obligations\n")

    def test_roster_backup(self):
        # Rotate licenses so the technician with a direct duty certificate
        # cannot reach the serviceable instrument. The backup needs a rule.
        data = bench.program("roster", 3)
        for i in range(3):
            data = data.replace(f"licensed technician{i} van{i}",
                                f"licensed technician{i} van{(i + 1) % 3}")
        data = data.replace("working technician2", "working technician2\npermit : type\n"
                            "voucher : permit\nbackup : permit -o working technician1")
        binary = os.getenv("NO", bench.ROOT / "target/release/no")
        checker = os.getenv("NO_CHECK", bench.ROOT / "target/release/no-check")
        with tempfile.TemporaryDirectory() as tmp:
            source, proof = Path(tmp) / "service.no", Path(tmp) / "backup.proof"
            source.write_text(data)
            self.assertIn(b"ok %synth lead = technician1",
                          subprocess.check_output([binary, source], timeout=30).splitlines())
            for flag in ("--proof", "--proof-graph"):
                proof.write_bytes(subprocess.check_output([binary, flag, source], timeout=30))
                bench.invoke([checker, "--verify-proof", proof, source], 30,
                             b"verified 7 LF obligations\n")
            source.write_text(data + "%query ready device\n")
            result = subprocess.check_output([binary, "--witness", source], timeout=30)
            self.assertEqual(result.splitlines()[0], b"ready device")

    def test_real_graphs(self):
        binary = os.getenv("NO", bench.ROOT / "target/release/no")
        checker = os.getenv("NO_CHECK", bench.ROOT / "target/release/no-check")
        args = SimpleNamespace(no_check=checker, steps=1_000_000, synth_depth=4, lean=None, timeout=30)
        with tempfile.TemporaryDirectory() as tmp:
            source, dag = Path(tmp) / "case.no", Path(tmp) / "out.dag"
            for kind in ("roster", "roster-early", "pairs", "easy", "scarce"):
                source.write_text(bench.program(kind, 2))
                row = bench.observe(args, binary, source, dag)
                self.assertEqual(row["graph_sha256"], bench.digest(dag))
                self.assertGreaterEqual(row["checked_ms"], row["producer_ms"] + row["replay_ms"])
            evidence = bench.ROOT / "examples/evidence.no"
            args.synth_depth = bench.depth("ordinary")
            with patch("synthesis.subprocess.run", wraps=subprocess.run) as calls:
                bench.observe(args, binary, evidence, dag)
            self.assertNotIn("--synth-depth", calls.call_args_list[0].args[0])
            self.assertGreater(dag.read_bytes().count(b"\nbind "), 1)
            args.synth_depth = 0
            with self.assertRaisesRegex(bench.ResourceLimit, "synthesis bound"):
                bench.observe(args, binary, source, dag)
            args.steps = 1
            with self.assertRaisesRegex(bench.ResourceLimit, "step budget"):
                bench.observe(args, binary, source, dag)

    @patch("synthesis.subprocess.run")
    def test_full_verdict(self, run):
        args = SimpleNamespace(no_check="check", steps=100, synth_depth=bench.depth("4"),
                               lean=None, timeout=1)
        graph = b"NO-LF-1\nbind left 1 2\nbind right 1 3\n"
        with tempfile.TemporaryDirectory() as tmp:
            dag = Path(tmp) / "proof.dag"
            for verdict in (b"verified 1 LF obligation\n", b"verified 2 LF obligation\n"):
                run.side_effect = [subprocess.CompletedProcess([], 0, data, b"") for data in (graph, verdict)]
                with self.assertRaisesRegex(ValueError, "unexpected check verdict"):
                    bench.observe(args, "no", "case.no", dag)
            cmd = run.call_args_list[0].args[0]
            self.assertEqual(cmd[cmd.index("--synth-depth") + 1], "4")

    @patch("synthesis.subprocess.run")
    def test_diagnostics(self, run):
        site = b"LF declaration at line 1 (near line 2): "
        steps = b"LF step budget exhausted"
        bound = b"unresolved: no inhabitant found within the synthesis bound"
        for message in (site + steps, site + bound, steps, bound + b" for deliver"):
            run.return_value = subprocess.CompletedProcess([], 2, b"", b"no: " + message + b"\n")
            with self.assertRaises(bench.ResourceLimit):
                bench.invoke(["no"], 1)
            with self.assertRaises(RuntimeError) as ctx:
                bench.invoke(["no-check"], 1, b"verified 1 LF obligation\n")
            self.assertNotIsInstance(ctx.exception, bench.ResourceLimit)
        budget = b"no: " + steps + b"\n"
        for code, data, err in [(2, b"prefix", budget), (2, b"", budget + b"extra\n"),
                                (2, b"", b"no: " + bound + b"\n"),
                                (2, b"", b"no: " + bound + b" for close: extra\n"),
                                (2, b"", b"no: " + site + bound + b" for close\n"),
                                (1, b"", budget), (0, b"NO-LF-1", b""), (0, b"", b"")]:
            run.return_value = subprocess.CompletedProcess([], code, data, err)
            with self.assertRaises((RuntimeError, ValueError)) as ctx:
                bench.invoke(["no"], 1)
            self.assertNotIsInstance(ctx.exception, bench.ResourceLimit)
        run.return_value = subprocess.CompletedProcess([], 0, b"reject\n", b"")
        with self.assertRaises(ValueError):
            bench.invoke(["lean"], 1, b"accept relative LF graph\n")
        run.side_effect = subprocess.TimeoutExpired("no", 1)
        with self.assertRaises(bench.ResourceLimit):
            bench.invoke(["no"], 1)

    @patch("builtins.print")
    @patch("synthesis.observe")
    def test_pair(self, observe, output):
        args = SimpleNamespace(samples=3)
        binaries = {"no": "new", "baseline": "old"}
        row = dict(checked_ms=2)
        observe.side_effect = [row, row, bench.ResourceLimit("limit"), row, row]
        case = bench.measure(args, binaries, Path(__file__), None)
        self.assertEqual([c.args[1] for c in observe.call_args_list], ["new", "old", "old", "new", "new"])
        old = case["runs"]["baseline"]
        self.assertEqual(old["samples"], [row])
        self.assertEqual(old["limit"], "round 2: limit")
        self.assertNotIn("median", old)
        self.assertEqual(len(case["runs"]["no"]["samples"]), 3)
        self.assertFalse(any("ratio" in str(c) for c in output.call_args_list))


if __name__ == "__main__":
    unittest.main()
