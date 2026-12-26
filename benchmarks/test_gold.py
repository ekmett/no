"""Exercise the benchmark's process schedule without building either prover."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import gold


class Gold(unittest.TestCase):
    def measure(self, *, compare=True, batch=False, refuse=False):
        self.calls = []
        record = b"$values 7 24 625 49 576 625\n"
        plan = b"NO-NAT-1 256\nv\nv\n"

        def run(args, tool, *cmd):
            if tool == "no":
                return {"--air": plan, "--air-witness": record}.get(cmd[0], b"triple 7 24 25")
            action, mode, public, *files = cmd
            self.assertEqual(public.read_bytes(), plan)
            proof = files[-1]
            if action in ("prove", "--prove-gold"):
                self.assertEqual(action, "--prove-gold" if tool == "lean" else "prove")
                self.assertEqual(files[0].read_bytes(), record)
                self.assertFalse(proof.exists())
                magic = b"NO-GOLD-EXPERIMENT-" + (b"1" if mode == "plain" else b"3")
                packet = magic + tool.encode()
                proof.write_bytes((len(packet).to_bytes(4, "little") + packet) * 2 if batch else packet)
                return
            self.assertEqual(action, "--verify-gold" if tool == "lean" else "verify")
            self.assertFalse((public.parent / "values").exists())
            producer = "lean" if proof.read_bytes().endswith(b"lean") else "rust"
            self.calls.append((mode, producer, tool))
            if refuse and producer != tool:
                raise RuntimeError("cross-check rejected")

        args = SimpleNamespace(no="no", gold="rust", lean_gold="lean" if compare else None,
                               projection=False, warmups=1, samples=1)
        with TemporaryDirectory() as tmp, patch.object(gold, "run", run), \
                patch.object(gold, "phase", wraps=gold.phase) as phase:
            result = gold.measure(args, "triangle", *gold.cases()["triangle"], Path(tmp))
            timed = [c.args[3] for c in phase.call_args_list if c.args[2] == "verify"]
            self.assertEqual(timed, [r for _, p, r in self.calls if r == p])
            self.assertEqual(len(result["samples"]), 1)
            return result["samples"][0]

    def test_default(self):
        row = self.measure(compare=False)
        self.assertIn("padded", row)
        self.assertNotIn("lean-plain", row)
        self.assertTrue(all(p == r == "rust" for _, p, r in self.calls))

    def test_cross_checks_follow_both_timed_pairs(self):
        row = self.measure()
        self.assertIn("lean-padded", row)
        pairs = [(m, p) for m in ("plain", "padded") for p in ("rust", "lean")]
        other = {"rust": "lean", "lean": "rust"}
        expected = []
        for order in (pairs, pairs[::-1]):
            expected.extend((m, p, p) for m, p in order)
            expected.extend((m, p, other[p]) for m, p in order)
        self.assertEqual(self.calls, expected)

    def test_multi_prime_skips_padded(self):
        row = self.measure(batch=True)
        self.assertIn("lean-plain", row)
        self.assertTrue(all(m == "plain" for m, _, _ in self.calls))

    def test_rejection_aborts_during_warmup(self):
        with self.assertRaisesRegex(RuntimeError, "cross-check rejected"):
            self.measure(refuse=True)
