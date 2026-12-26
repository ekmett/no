"""Exercise the benchmark's process schedule without building either prover."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import gold


class Gold(unittest.TestCase):
    def measure(self, *, compare=True, batch=False, refuse=False, refuse_padded=False,
                spine=False, mismatch=False, local=False):
        self.calls = []
        record = b"$values 1 0\n" if spine else b"$values 7 24 625 49 576 625\n"
        plan = b"NO-NAT-1 256\nv\nv\n"

        source = gold.ROOT / "examples/dispenser.lno"
        term = b"inspect = x => afterFeed x\n"
        issued, verified = [], []
        prover_inputs = set()

        def run(args, tool, *cmd):
            if tool in ("lf", "check"):
                if cmd[0] == "--link-spine":
                    self.assertEqual(cmd[1], source)
                    self.assertEqual([p.read_bytes() for p in cmd[2:]], [plan, record, b"graph"])
                    return
                self.assertEqual(cmd[-1], source)
                if cmd[0] == "--spine-plan":
                    return plan
                if cmd[0] == "--spine-proof":
                    self.assertEqual(cmd[1].read_bytes(), record)
                    return term
                if cmd[0] == "--compile-proof":
                    self.assertEqual(cmd[1].read_bytes(), term)
                    return b"graph"
                self.assertEqual(cmd[0], "--spine-values")
                if len(cmd) == 3:
                    self.assertEqual(cmd[1].read_bytes(), b"graph")
                    if mismatch:
                        return b"$values 0 1\n"
                return record
            if tool == "source":
                action, mode, original, proof = cmd
                self.assertEqual((action, original), ("--verify-gold-spine", source))
                self.assertFalse(any(p.exists() for p in prover_inputs))
                verified.append((mode, proof.read_bytes()))
                return b"accepted"
            if tool == "no":
                return {"--air": plan, "--air-witness": record}.get(cmd[0], b"triple 7 24 25")
            action, mode, public, *files = cmd
            self.assertEqual(public.read_bytes(), plan)
            proof = files[-1]
            if action in ("prove", "--prove-gold"):
                if mode == "padded" and refuse_padded:
                    raise RuntimeError("padded proof refused")
                self.assertEqual(action, "--prove-gold" if tool == "lean" else "prove")
                self.assertEqual(files[0].read_bytes(), record)
                self.assertFalse(proof.exists())
                magic = b"NO-GOLD-EXPERIMENT-" + (b"1" if mode == "plain" else b"3")
                packet = magic + str(len(issued)).encode() + tool.encode()
                if batch and mode == "plain":
                    packet = (len(packet).to_bytes(4, "little") + packet) * 2
                if spine and tool == "rust":
                    prover_inputs.update((public, files[0]))
                    issued.append((mode, packet))
                proof.write_bytes(packet)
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
            if spine:
                args.lean, args.check = "lf", "check"
                result = gold.measure(args, "dispenser", 256, source, Path(tmp),
                                      spine="source", local=local)
                if local:
                    self.assertEqual(result["source"], str(source))
                    self.assertEqual(result["term_sha256"], gold.sha256(term).hexdigest())
                    self.assertNotIn("term", result)
                else:
                    self.assertEqual(result["term"], term.decode().strip())
                self.assertCountEqual(verified, issued)
            else:
                result = gold.measure(args, "triangle", *gold.cases()["triangle"], Path(tmp))
            timed = [c.args[3] for c in phase.call_args_list if c.args[2] == "verify"]
            self.assertEqual(timed, [r for _, p, r in self.calls if r == p])
            self.assertEqual(len(result["samples"]), 1)
            return result["samples"][0]

    def test_affine(self):
        for leaves in (8, 24, 4096):
            with self.assertRaises(ValueError):
                gold.affine(leaves)
        for depth in range(4, 12):
            leaves = 1 << depth
            for fresh in (False, True):
                plan, record = gold.affine(leaves, fresh)
                words = list(map(int, record.split()[1:]))
                count = leaves if fresh else 1
                self.assertEqual(len(words), count + leaves - 1)
                adds = [row.split()[1:] for row in plan.splitlines() if row.startswith(b"add ")]
                self.assertEqual(len(adds), leaves - 1)
                inputs = []
                for i, ids in enumerate(adds, count):
                    x, y, z = map(int, ids)
                    inputs.extend([x, y])
                    self.assertEqual(z, i)
                    self.assertEqual(words[x] + words[y], words[z])
                expected = list(range(leaves)) if fresh else [0] * leaves
                self.assertEqual(inputs, expected + list(range(count, len(words) - 1)))
                total = sum(words[i] for i in expected)
                self.assertEqual(words[-1], total)
                self.assertTrue(plan.endswith(f"k {total}\neq {len(words)-1} {len(words)}\n".encode()))
                bits = total.bit_length() - (0 if fresh else 1)
                self.assertTrue(8 < bits <= 16)

    def test_spine_checks_each_rust_proof_from_source(self):
        for compare in (False, True):
            with self.subTest(compare=compare):
                self.measure(spine=True, compare=compare)
                self.assertCountEqual([m for m, p, r in self.calls if p == r == "rust"],
                                      ["plain", "padded"] * 2)

    def test_local_spine_replays_without_reporting_caller_text(self):
        self.measure(spine=True, local=True)

    def test_spine_rejects_different_caller_assignment(self):
        with self.assertRaises(ValueError):
            self.measure(spine=True, mismatch=True)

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

    def test_multi_prime_plain_and_single_padded(self):
        row = self.measure(batch=True)
        for tool in ("", "lean-"):
            self.assertEqual(row[tool + "plain"]["packets"], 2)
            self.assertEqual(row[tool + "padded"]["packets"], 1)
        self.assertIn(("padded", "rust", "lean"), self.calls)
        self.assertIn(("padded", "lean", "rust"), self.calls)

    def test_refusal_after_plain_batch_aborts(self):
        with self.assertRaisesRegex(RuntimeError, "padded proof refused"):
            self.measure(batch=True, refuse_padded=True)

    def test_rejection_aborts_during_warmup(self):
        with self.assertRaisesRegex(RuntimeError, "cross-check rejected"):
            self.measure(refuse=True)
