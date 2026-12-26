"""Give the compiled Lean verifier fresh native proofs, then cross the inputs."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (3, 4, 5):
    raise SystemExit("usage: lean_projection.py NO_REPLAY NO_LEAN_PROJECTION [FILE_REPLAY_CASES [NO_CHECK]]")

replay, lean = (Path(arg).resolve() for arg in sys.argv[1:3])
cases = Path(sys.argv[3]).resolve() if len(sys.argv) >= 4 else None
checker = Path(sys.argv[4]).resolve() if len(sys.argv) == 5 else None


def produce(*args):
    return subprocess.check_output([replay, *args], text=True, timeout=30).strip()


def exact(pin, plan, record, nonce, *, reject=False):
    expected = "verified pinned integer opening, all integer gates checked exactly\n"
    for checker in (replay, lean):
        p = subprocess.run([checker, "--verify-exact", pin, plan, record, nonce],
                           env={"PATH": ""}, capture_output=True, text=True, timeout=30)
        if reject:
            assert p.returncode == 1 and not p.stdout, p
        else:
            assert p.returncode == 0 and p.stdout == expected, p


def exact_relation(pin, source, plan, record, nonce, expected=None):
    p = subprocess.run([lean, "--verify-exact-relation", pin, source, plan, record, nonce],
                       env={"PATH": ""}, capture_output=True, text=True, timeout=30)
    if expected is None:
        assert p.returncode == 1 and not p.stdout, p
        return
    assert p.returncode == 0 and not p.stderr and p.stdout == expected + "\n", p
    if checker is not None:
        cert = plan.with_name("answer.proof")
        cert.write_text(p.stdout)
        subprocess.run([checker, "--verify-proof", cert, source], check=True,
                       capture_output=True, timeout=30)


def verify(pin, *args, relation=None, reject=False):
    # No producer or verification utility is available on the search path.
    mode = ["--verify-projection", pin] if relation is None else ["--verify-relation", pin, relation]
    p = subprocess.run([lean, *mode, *args], env={"PATH": ""},
                       capture_output=True, text=True, timeout=30)
    if reject:
        assert p.returncode == 1 and not p.stdout, p
    else:
        assert p.returncode == 0 and "linked projection" in p.stdout, p
    return p.stdout


with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    plan, full, compact, nonce, other, damaged = (
        folder / name for name in ["plan", "full", "compact", "nonce", "other", "damaged"])
    # One retained product, one fresh sum and one exact side comparison.
    source = "NO-NAT-1 16\nv\nv\nv\nmul 0 0 1\nadd 1 1 2\nlt 0 2\n"
    plan.write_text(source)
    full.write_text("$values 2 4 8\n")
    compact.write_text(produce("--boundary", plan, full) + "\n")
    pin = produce("--commit", plan, full, nonce)
    for opening in (full, compact):
        exact(pin, plan, opening, nonce)
    other.write_text(" $values\t02\u200304 008\r\n")
    exact(pin, plan, other, nonce)
    for invalid in ("$boundary 02", "$values 2 4 8\n$values 2 4 8", "$values 65536 4 8"):
        other.write_text(invalid)
        exact(pin, plan, other, nonce, reject=True)
    # A full record can have a valid pin despite a false product.
    other.write_text("$values 2 5 10\n")
    bad_nonce = folder / "bad-nonce"
    bad_pin = produce("--commit", plan, other, bad_nonce)
    exact(bad_pin, plan, other, bad_nonce, reject=True)
    exact(pin[:-1], plan, full, nonce, reject=True)
    exact(("1" if pin[0] == "0" else "0") + pin[1:], plan, compact, nonce, reject=True)
    claims = []
    for name, flags in [("residual", []), ("expanded", ["--expanded"])]:
        proof = folder / name
        public = produce("--prove-fri", *flags, pin, plan, full, nonce, proof)
        claims.append((public, proof))
        for opening in [full, compact]:
            inputs = pin, plan, opening, nonce, public, proof
            verify(*inputs)
            if cases is not None:
                run = subprocess.run([cases, *inputs], env={"PATH": ""}, timeout=30)
                assert run.returncode == 0, "native call replay failed"
        data = proof.read_bytes()
        for bad in [data[:-1], data + b"\0", data[:-1] + bytes([data[-1] ^ 1])]:
            damaged.write_bytes(bad)
            verify(pin, plan, full, nonce, public, damaged, reject=True)

    # The two layouts here share the same padded size.
    (public, proof), (expanded, control) = claims
    verify(pin, plan, full, nonce, public, control, reject=True)
    verify(pin, plan, full, nonce, expanded, proof, reject=True)
    verify(pin, plan, full, nonce, public + "0", proof, reject=True)
    verify(("1" if pin[0] == "0" else "0") + pin[1:], plan, full, nonce, public, proof,
           reject=True)
    # Keep the assignment legal under both plans, and the next assignment legal
    # under this plan. The integer commitment still distinguishes them.
    other.write_text(source.replace("lt", "le"))
    verify(pin, other, full, nonce, public, proof, reject=True)
    exact(pin, other, compact, nonce, reject=True)
    other.write_text("$values 3 9 18\n")
    verify(pin, plan, other, nonce, public, proof, reject=True)
    exact(pin, plan, other, nonce, reject=True)
    raw = nonce.read_bytes()
    for bad in (raw[:-1], bytes([raw[0] ^ 1]) + raw[1:], raw + b"\0"):
        other.write_bytes(bad)
        exact(pin, plan, full, other, reject=True)
        verify(pin, plan, full, other, public, proof, reject=True)

    # Exact checking has no active-row requirement.
    plan.write_text("NO-NAT-1 16\nv\nk 7\nlt 0 1\nne 0 1\n")
    full.write_text("$values 6")
    compact.write_text(produce("--boundary", plan, full))
    order_nonce = folder / "order-nonce"
    order_pin = produce("--commit", plan, full, order_nonce)
    for opening in (full, compact):
        exact(order_pin, plan, opening, order_nonce)

    # Even an empty compact payload reconstructs the hashed declaration.
    plan.write_text("NO-NAT-1 16\nk 7\nv\nadd 0 0 1\n")
    full.write_text("$values 14")
    compact.write_text("$boundary")
    empty_nonce = folder / "empty-nonce"
    empty_pin = produce("--commit", plan, compact, empty_nonce)
    for opening in (full, compact):
        exact(empty_pin, plan, opening, empty_nonce)

    # Same arithmetic plan, two different public answers. The source may rename
    # the relation, but reversing its strict order makes both answers false.
    triangle = Path(__file__).resolve().parents[1] / "examples" / "pythagoras.no"
    helpers = Path(__file__).resolve().parent / "fixtures" / "triangle-locals.no"
    altered = folder / "altered.no"
    altered.write_text(helpers.read_text().replace("mul n n", "add n n"))
    alias, false = folder / "alias.no", folder / "false.no"
    alias.write_text(triangle.read_text().replace("triple", "triangle"))
    false.write_text(triangle.read_text().replace("lt a b", "lt b a"))
    changed = folder / "literal.no"
    changed.write_text(triangle.read_text().replace("_ _ 25", "_ _ 26"))
    plan.write_text("NO-NAT-1 256\nv\nv\nk 25\nk 1\nk 24\nle 3 0\nle 0 4\nle 3 1\nle 1 4\nlt 0 1\n"
                    "v\nmul 2 2 5\nv\nmul 0 0 6\nv\nmul 1 1 7\nv\nadd 6 7 8\neq 8 5\n")
    for a, b, flags in [(7, 24, []), (15, 20, ["--expanded"])]:
        nonce, proof = folder / f"nonce-{a}", folder / f"proof-{a}"
        full.write_text(f"$values {a} {b} 625 {a*a} {b*b} 625\n")
        compact.write_text(produce("--boundary", plan, full) + "\n")
        pin = produce("--commit", plan, full, nonce)
        expected = f"%check decide : (triple {a} {b} 25)"
        wrong = ("1" if pin[0] == "0" else "0") + pin[1:]
        for opening in (full, compact):
            exact_relation(pin, triangle, plan, opening, nonce, expected)
            exact_relation(pin, helpers, plan, opening, nonce, expected)
            exact_relation(wrong, triangle, plan, opening, nonce)
            for mismatch in (changed, altered, false):
                exact_relation(pin, mismatch, plan, opening, nonce)
        public = produce("--prove-fri", *flags, pin, plan, full, nonce, proof)
        for opening, scope in [(full, "sampled FRI checks for retained ring gates"),
                               (compact, "all integer gates checked exactly")]:
            exact(pin, plan, opening, nonce)
            linked = pin, plan, opening, nonce, public, proof
            verify(*linked)
            answer = verify(*linked, relation=triangle)
            assert expected in answer.splitlines() and scope in answer, answer
            # An independent source read must reconstruct the same normalized
            # family under the local equations and reject a changed helper.
            assert verify(*linked, relation=helpers) == answer
            verify(*linked, relation=altered, reject=True)
            verify(*linked, relation=false, reject=True)
            assert expected.replace("triple", "triangle") in verify(*linked, relation=alias)
        damaged.write_bytes(proof.read_bytes()[:-1])
        verify(pin, plan, compact, nonce, public, damaged, relation=triangle, reject=True)

    # The public tuple alone omits X and Y. Check their source order and
    # reject a separately pinned record with a false intermediate.
    pair = folder / "pair.no"
    pair.write_text("pair : nat -> nat -> type = s t => not (ne s t)\n%query pair (X+Y) 3\n")
    plan.write_text("NO-NAT-1 16\nv\nv\nv\nadd 0 2 1\nk 3\neq 1 3\n")
    nonce = folder / "pair-nonce"
    compact.write_text("$boundary 1 2\n")
    pin = produce("--commit", plan, compact, nonce)
    exact_relation(pin, pair, plan, compact, nonce, "%check decide : (pair 3 3)\n%inputs 1 2")
    full.write_text("$values 1 3 1\n")
    nonce = folder / "false-nonce"
    pin = produce("--commit", plan, full, nonce)
    exact_relation(pin, pair, plan, full, nonce)

print("Lean checked pinned integer records, native projections and grounded triangle queries")
