"""Check signed query exports, pinned LF readback and proof-only Gold verification."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 6:
    raise SystemExit("usage: signed_projection.py NO_LEAN NO_REPLAY NO_GOLD NO_LEAN_PROJECTION NO_CHECK")

lean, replay, gold, verifier, check = (Path(arg).resolve() for arg in sys.argv[1:])


def run(*args, reject=False, cwd=None):
    result = subprocess.run(args, cwd=cwd, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                            text=True, capture_output=True, timeout=120)
    if reject:
        assert result.returncode == 1 and not result.stdout, result
    else:
        assert result.returncode == 0 and not result.stderr, result
    return result.stdout


def prove(mode, bits, source, plan, record, *, crt=False):
    # Only these three public files may be needed in the verifier directory.
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for file in source, plan:
            (folder / file.name).write_bytes(file.read_bytes())
        proof = folder / "proof"
        run(gold, "prove", mode, plan, record, proof)
        assert sorted(p.name for p in folder.iterdir()) == ["plan", "proof", "source"]

        def verify(profile=mode, width=bits, *, reject=False):
            return run(verifier, "--verify-gold-signed", profile, width, "source", "plan",
                       "proof", cwd=folder, reject=reject)

        status = verify()
        assert "some assignment" in status and "bounded source query" in status, status
        assert not any(s in status for s in ("%check", "%inputs", "$values")), status
        if crt:
            batch = proof.read_bytes()
            first = 4 + int.from_bytes(batch[:4], "little")
            assert 4 < first < len(batch)
            second = int.from_bytes(batch[first:first+4], "little")
            assert second > 0 and first + 4 + second == len(batch)
            verify("padded", reject=True)
            proof.write_bytes(batch[:first])
        else:
            verify(width="16", reject=True)
            # The proof is valid for this base plan, but supplying no
            # public case must fail once the square is marked.
            marked = source.read_text().replace("(X*X)", "public (X*X)")
            (folder / "source").write_text(marked)
            verify(reject=True)
            (folder / "source").write_text(source.read_text().replace("X*X", "X*Y"))
            verify(reject=True)
            (folder / "source").write_bytes(source.read_bytes())
            proof.write_bytes(proof.read_bytes()[:-1])
        verify(reject=True)


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    source, plan, answer = (work / n for n in ("source", "plan", "answer"))
    square = "positiveDigit : int -> type = z => lt 0 z & lt z 10\n%query positiveDigit (X*X)\n"
    source.write_text(square)
    plan.write_text(run(lean, "--signed-air", "8", source))
    assert plan.read_bytes().startswith(b"NO-NAT-1 16\n")
    assert run(lean, "--ring-plan", plan) == run(lean, "--signed-plan", "8", source)
    for bad in ("4", "4 3", "5 -2", "4 -2 2"):
        answer.write_text(f"$values {bad}\n")
        run(lean, "--signed-air-values", "8", source, answer, reject=True)
    run(lean, "--signed-air", "9", source, reject=True)

    # Both valid LF graphs have the same visible answer. The opening fixes
    # which hidden operand the exact certificate must recover.
    cases = {}
    cert, graph = work / "cert", work / "graph"
    for operand in (-2, 2):
        full, compact, nonce = (work / f"{name}-{operand}" for name in ("full", "short", "nonce"))
        answer.write_text(f"$values 4 {operand}\n")
        full.write_text(run(lean, "--signed-air-values", "8", source, answer))
        expanded = run(lean, "--ring-values", plan, full)
        assert expanded == run(lean, "--signed-values", "8", source, answer)
        compact.write_text(run(replay, "--boundary", plan, full))
        root = run(replay, "--commit", plan, full, nonce).strip()
        exact = (verifier, "--verify-exact-signed", root, "8", source, plan)
        expected = f"%check decide : (positiveDigit 4)\n%inputs {operand}\n"
        for record in full, compact:
            assert run(*exact, record, nonce) == expected
        cert.write_text(expected)
        run(check, "--verify-proof", cert, source)
        graph.write_text(run(check, "--compile-proof", cert, source))
        assert run(lean, "--signed-air-values", "8", source, graph) == full.read_text()
        cases[operand] = root, full, compact, nonce

    root, negative, short, nonce = cases[-2]
    _, positive, other, salt = cases[2]
    assert negative.read_bytes() != positive.read_bytes()
    wrong = ("1" if root[0] == "0" else "0") + root[1:]
    run(verifier, "--verify-exact-signed", wrong, "8", source, plan, negative, nonce, reject=True)
    run(verifier, "--verify-exact-signed", root, "16", source, plan, negative, nonce, reject=True)
    exact = (verifier, "--verify-exact-signed", root, "8", source, plan)
    for record in positive, other:
        run(*exact, record, nonce, reject=True)
    run(*exact, short, salt, reject=True)
    source.write_text(square.replace("X*X", "X*Y"))
    run(*exact, negative, nonce, reject=True)
    run(lean, "--signed-air-values", "8", source, graph, reject=True)
    source.write_text(square)
    canonical = plan.read_bytes()
    assert canonical.endswith(b"\n")
    plan.write_bytes(canonical.removesuffix(b"\n"))
    run(*exact, short, nonce, reject=True)
    plan.write_bytes(canonical)
    prove("plain", "8", source, plan, negative)
    prove("padded", "8", source, plan, positive)

    # A visible negative root. The wider product needs two distinct moduli.
    source.write_text("square : int -> type = x => not (ne (mul x x) 4)\n%query square _\n")
    plan.write_text(run(lean, "--signed-air", "128", source))
    answer.write_text("$values -2\n")
    full = work / "wide-values"
    full.write_text(run(lean, "--signed-air-values", "128", source, answer))
    nonce = work / "wide"
    root = run(replay, "--commit", plan, full, nonce).strip()
    claim = run(verifier, "--verify-exact-signed", root, "128", source, plan, full, nonce)
    assert claim == "%check decide : (square -2)\n", claim
    cert.write_text(claim)
    run(check, "--verify-proof", cert, source)
    prove("plain", "128", source, plan, full, crt=True)

print("Signed full and compact pins, LF graphs and plain, padded and CRT proofs checked")
