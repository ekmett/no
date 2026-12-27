"""Compare independent witnesses and prover layouts on the same checked judgment."""
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/judgment.py NO NO_REPLAY NO_LEAN NO_CHECK")
no, replay, lean, lf = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(*args, reject=False, expect_stats=None):
    result = subprocess.run(args, text=True, capture_output=True, timeout=45)
    if reject:
        assert result.returncode == (2 if args[0] == lf else 1) and not result.stdout, result
    else:
        assert result.returncode == 0, result
        if expect_stats is not None:
            stats = dict(item.split("=", 1) for item in result.stderr.split())
            assert all(int(stats[k]) == v for k, v in expect_stats.items()), (stats, expect_stats)
            print(result.stderr.strip())
        elif args[1] in ("--prove-fri", "--prove-fri-reference"):
            assert not result.stderr, result
    return result.stdout


def reconstruct(source, plan, fields, reject=False):
    answer = plan.with_suffix(".answer")
    answer.write_text(f"$values {fields}\n")
    return run(lean, "--relation-values", source, plan, answer, reject=reject)


def compare_proofs(folder, link, full, previous=None, expected="accept ring link"):
    _, _, _, ring = link
    assert run(lean, "--link-ring", *link, full).strip() == expected
    if previous is not None:
        previous_link, previous_boundary = previous
        run(lean, "--link-ring", *previous_link, full, reject=True)
    boundary = folder / "boundary"
    boundary.write_text(run(replay, "--boundary", ring, full))
    sizes = full.stat().st_size, boundary.stat().st_size
    nonce, tape = folder / "nonce", folder / "tape"
    # A commitment made from the boundary must also open as the full record.
    root = run(replay, "--commit", ring, boundary, nonce).strip()
    original = (root, ring, full, nonce)
    # A deterministic witness product needs no token but still has a row.
    constants, seen = [], set()
    rows = omitted = cuts = 0
    for line in ring.read_text().splitlines()[1:]:
        op, *args = line.split()
        if op in ("v", "k"):
            constants.append(op == "k")
            continue
        ids = list(map(int, args))
        rows += op in ("add", "mul", "eq")
        if op in ("add", "mul"):
            x, y, z = ids
            if not constants[z] and z not in seen and z not in (x, y):
                omitted += 1
                cuts += op == "mul" and not constants[x] and not constants[y]
        seen.update(ids)
    sent = len(boundary.read_text().split()) - 1
    assert len(full.read_text().split()) - 1 == sent + omitted
    active = rows - omitted + cuts

    def padded(n):
        return 1 << (max(2, n) - 1).bit_length()

    def compare_layout(name, count, *flags):
        # Within a layout, direct Horner evaluation and the AD tape must
        # agree byte for byte on the same exact public commitment.
        reference = folder / f"{name}.horner"
        measured = folder / f"{name}.tape"
        statement = run(replay, "--prove-fri-reference", *flags, *original, reference)
        stats = dict(ring_rows=count, domain=padded(count), expanded_rows=rows,
                     supplied_slots=sent, tape_slots=sent + cuts, omitted_rows=rows - count)
        assert run(replay, "--prove-fri", "--stats", *flags, *original, measured,
                   expect_stats=stats) == statement
        assert measured.read_bytes() == reference.read_bytes()
        status = run(replay, "--verify-projection", *original, statement.strip(), measured)
        assert "full integer opening" in status
        assert "exact side comparisons and omitted definitions" in status
        assert "sampled FRI checks for retained ring gates" in status
        return statement.strip(), reference

    control, expanded = compare_layout("expanded", rows, "--expanded")
    statement, reference = compare_layout("residual", active)
    assert control.startswith(f"NO-FRI-4:{4 * padded(rows)}:512:"), control
    assert statement.startswith(f"NO-FRI-5:{active}:{4 * padded(active)}:512:"), statement

    # From here on, each checker has only the compact opening.
    full.unlink()
    assert run(lean, "--link-ring", *link, boundary).strip() == expected
    opening = (root, ring, boundary, nonce)
    assert run(replay, "--prove-fri", *opening, tape).strip() == statement
    assert reference.read_bytes() == tape.read_bytes()
    for public, proof in ((statement, tape), (control, expanded)):
        status = run(replay, "--verify-projection", *opening, public, proof)
        assert "reconstructed integer opening" in status
        assert "all integer gates checked exactly" in status
    run(replay, "--verify-projection", *opening, control, tape, reject=True)
    run(replay, "--verify-projection", *opening, statement, expanded, reject=True)
    if previous is not None:
        # One valid answer cannot stand in for another under the same plan.
        run(lean, "--link-ring", *previous_link, boundary, reject=True)
        run(replay, "--verify-projection", root, ring, previous_boundary, nonce,
            statement, reference, reject=True)
    changed = bytearray(tape.read_bytes())
    changed[len(changed) // 2] ^= 1
    tape.write_bytes(changed)
    run(replay, "--verify-projection", *opening, statement, tape, reject=True)
    print(f"rows {rows} -> {active}, extension {4 * padded(rows)} -> {4 * padded(active)}, "
          f"proof {expanded.stat().st_size} -> {reference.stat().st_size} bytes, "
          f"opening {sizes[0]} -> {sizes[1]} bytes")
    return link, boundary


def reject_changes(folder, graph, source, plan, ring, full):
    # Change each cell in isolation, including scratch cells. Commit the
    # changed record itself so a stale root cannot explain the rejection.
    bad = folder / "bad"
    fields = full.read_text().split()
    for i in range(1, len(fields)):
        changed = fields.copy()
        changed[i] = str(int(changed[i]) ^ 1)
        bad.write_text(" ".join(changed) + "\n")
        run(lean, "--link-ring", graph, source, plan, ring, bad, reject=True)
        run(replay, "--boundary", ring, bad, reject=True)
        nonce = folder / f"nonce-{i}"
        root = run(replay, "--commit", ring, bad, nonce).strip()
        for mode in ("--prove-fri", "--prove-fri-reference"):
            proof = folder / f"{mode}-{i}"
            run(replay, mode, root, ring, bad, nonce, proof, reject=True)
            assert not proof.exists()


def prove_answer(folder, source, plan, ring, answer, record, previous=None, mutate=False):
    cert, ground, graph, values, full = (
        folder / name for name in ("cert", "ground.no", "graph", "values", "full"))
    values.write_text(record)
    evidence = run(lean, "--relation", source, plan, values)
    assert evidence.strip() == f"%check decide : ({answer})"
    cert.write_text(evidence)
    for checker in (lf, no):
        assert "verified 1 LF obligation" in run(checker, "--verify-proof", cert, source)

    definition = source.read_text().split("%query ")[0]
    ground.write_text(definition + f"solved : {answer} = decide\n")
    graph.write_text(run(no, "--core", "solved", ground))
    full.write_text(run(lean, "--ring-values", plan, values))
    values.unlink()
    link = (graph, source, plan, ring)
    if mutate:
        reject_changes(folder, *link, full)
    return compare_proofs(folder, link, full, previous)


def exercise(source, candidates, wrong):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        all_answers, plan, ring, cert = (
            root / name for name in ("all.no", "plan", "ring", "cert"))
        definition, query = source.read_text().split("%query ")
        all_answers.write_text(definition + "%query all " + query)
        found = run(no, all_answers).splitlines()
        assert sorted(found) == sorted(candidates), (found, candidates)

        # Lower once, before choosing any witness. Search may choose any answer.
        plan.write_text(run(no, "--air", "16", source))
        ring.write_text(run(lean, "--ring-plan", plan))
        records = {answer: reconstruct(source, plan, answer.split(" ", 1)[1])
                   for answer in candidates}
        assert run(no, "--air-witness", "16", source) in records.values()

        # This is true in the relation but answers a different query.
        cert.write_text(f"%check decide : ({wrong})\n")
        run(lf, "--verify-proof", cert, source, reject=True)
        reconstruct(source, plan, wrong.split(" ", 1)[1], reject=True)
        previous = None
        for index, (answer, record) in enumerate(records.items()):
            folder = root / str(index)
            folder.mkdir()
            print(answer)
            previous = prove_answer(folder, source, plan, ring, answer, record, previous,
                                    mutate=(index == 0))


# The same displayed tuple has two different LF input rows. Recover the
# chosen proof from its compiled graph and the compact natural opening.
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, plan, ring = (root / name for name in ("pair.no", "plan", "ring"))
    source.write_text("""pair : nat -> nat -> nat -> type = s t x =>
  lt s 4 & lt t 4 & lt x 4 & not (ne (add s t) 3)
%query pair (X+Y) (J+(K*2)) X
""")
    plan.write_text(run(no, "--air", "16", source))
    ring.write_text(run(lean, "--ring-plan", plan))
    previous = None
    seen = set()
    for mode in [("--draw-answers", "--seed", "3"), ("--range", "--bits", "00011")]:
        folder = root / mode[0][2:]
        folder.mkdir()
        cert, graph, record, full = (folder / name for name in ("cert", "graph", "record", "full"))
        claim = run(no, "--proof", *mode, source)
        goal, inputs = claim.splitlines()
        assert goal == "%check decide : (pair 1 2 0)"
        seen.add(inputs)
        cert.write_text(claim)
        graph.write_text(run(lf, "--compile-proof", cert, source))
        private = inputs.removeprefix("%inputs ")
        record.write_text(run(lean, "--relation-values", source, plan, graph))
        assert record.read_text() == reconstruct(source, plan, "1 2 0 " + private)
        bad = folder / "swapped"
        rows = graph.read_text().splitlines()
        rows[-4], rows[-3] = rows[-3], rows[-4]  # Same sum, wrong alias for X.
        bad.write_text("\n".join(rows) + "\n")
        run(lean, "--relation-values", source, plan, bad, reject=True)
        full.write_text(run(lean, "--ring-values", plan, record))
        record.unlink()
        previous = compare_proofs(folder, (graph, source, plan, ring), full, previous, claim.strip())
    assert seen == {"%inputs 0 1 2 0", "%inputs 0 1 0 1"}
    # A changed guard is true for the same values but names a different body.
    _, boundary = previous
    changed = root / "changed.no"
    changed.write_text(source.read_text().replace("lt x 4", "lt x 5"))
    graph.write_text(run(lf, "--compile-proof", cert, changed))
    run(lean, "--relation-values", source, plan, graph, reject=True)
    run(lean, "--link-ring", graph, source, plan, ring, boundary, reject=True)
    run(lean, "--link-ring", graph, changed, plan, ring, boundary, reject=True)


# Numeric plan replay and source replay have distinct domains. The Lean
# source reader understands this single family with a literal argument.
# The LF checker can also resolve a separate definition of that name.
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    source, plan, record, cert = (folder / name for name in ("q.no", "plan", "answer", "cert"))
    family = "pair : nat -> nat -> type = a b => not (ne a b)\n"
    named = "n : nat = add 2 1\n" + family + "%query pair n _"
    source.write_text(named)
    plan.write_text(run(no, "--air", "16", source))
    record.write_text(run(no, "--air-witness", "16", source))
    cert.write_text(run(no, "--proof", source))
    assert cert.read_text() == "%check decide : (pair n 3)\n"
    run(lean, plan, record)
    run(lean, "--relation", source, plan, record, reject=True)
    assert "verified 1 LF obligation" in run(lf, "--verify-proof", cert, source)
    source.write_text(named.replace("add 2 1", "4"))
    run(lf, "--verify-proof", cert, source, reject=True)
    source.write_text(family + "%query pair 3 _")
    # Numeric lowering agrees. The literal source has no declaration
    # of n, so independently reconstruct and check its own LF evidence.
    assert run(no, "--air", "16", source) == plan.read_text()
    assert run(no, "--air-witness", "16", source) == record.read_text()
    run(lf, "--verify-proof", cert, source, reject=True)
    literal = run(lean, "--relation", source, plan, record)
    assert literal == run(no, "--proof", source) == "%check decide : (pair 3 3)\n"
    cert.write_text(literal)
    assert "verified 1 LF obligation" in run(lf, "--verify-proof", cert, source)


exercise(examples / "overlap.no", [
    f"overlap 3 {8*i+u} {i} {u} {j} {v} {w}"
    for i, u, j, v, w in product(range(4), repeat=5)
    if v + w == 3 and 8*i + u == 8*j + w + 3
], "overlap 0 0 0 0 0 3 0")
# Local arithmetic has no extra public slots. Check both solutions on
# the plan emitted directly from the equations, then cross the witnesses.
with tempfile.TemporaryDirectory() as tmp:
    source = Path(__file__).resolve().parent / "fixtures" / "triangle-locals.no"
    plan = Path(tmp) / "triangle.air"
    plan.write_text(run(no, "--air", "256", source))
    assert plan.read_text() == run(no, "--air", "256", examples / "pythagoras.no")
    for answer in ("7 24 25", "15 20 25"):
        row = reconstruct(source, plan, answer)
        assert row == reconstruct(examples / "pythagoras.no", plan, answer)
        record = plan.with_suffix(".record")
        record.write_text(row)
        assert run(lean, "--relation", source, plan, record).strip() == f"%check decide : (triple {answer})"
    reconstruct(source, plan, "24 7 25", reject=True)


exercise(examples / "pythagoras.no", [
    f"triple {a} {b} 25"
    for a, b in combinations(range(1, 25), 2)
    if a*a + b*b == 25*25
], "triple 10 24 26")


def supplied(folder, bits, expression, query, answer):
    source, plan, ring = (folder / name for name in ("case.no", "plan", "ring"))
    source.write_text(expression + f"%query {query}\n")
    plan.write_text(run(no, "--air", str(bits), source))
    ring.write_text(run(lean, "--ring-plan", plan))
    record = reconstruct(source, plan, answer.split(" ", 1)[1])
    return prove_answer(folder, source, plan, ring, answer, record)


# All private values are determined by the plan alone.
with tempfile.TemporaryDirectory() as tmp:
    _, boundary = supplied(Path(tmp), 16, "sum : nat -> type = x => not (ne (add 1 2) x)\n",
                           "sum 3", "sum 3")
    assert boundary.read_bytes() == b"$boundary\n"

# A shared product and its double can be reconstructed from x and y alone.
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    k, x = 2**248, 2**260 + 1
    y = 2 * k * x
    expression = ("wide : nat -> nat -> type = x y => "
                  f"not (ne (add (mul {k} x) (mul {k} x)) y)\n")
    link, boundary = supplied(folder, 512, expression, "wide _ _", f"wide {x} {y}")
    _, source, _, ring = link
    line = f"$boundary {x} {y}"
    assert boundary.read_bytes() == (line + "\n").encode()
    boundary.write_text(line)
    run(lean, "--link-ring", *link, boundary)
    run(replay, "--commit", ring, boundary, folder / "without-lf")
    # A wrapping implementation would still obtain y for this changed x.
    overflow = x + 2**512 // k
    bad, nonce = folder / "bad", folder / "bad-nonce"
    changed = [f"$boundary {overflow} {y}", f"$boundary {x} {y+1}", f"$boundary {y} {x}",
               f"$boundary {x}", f"{line} 0", f"$boundary 0{x} {y}", f"$other {x} {y}"]
    # Preserve the witness while varying its framing. The overlong UTF-8
    # spelling of space would split the same two words in a lax reader.
    frame = line.encode()
    malformed = [frame + tail for tail in (b" ", b"\r\n", b"\n\n", b"\n" + frame, b"\0", b"\xff")]
    malformed += [b" " + frame, b"\xef\xbb\xbf" + frame]
    malformed += [frame.replace(b" ", sep, 1)
                  for sep in (b"  ", b"\t", b"\n", b"\xc2\xa0", b"\xc0\xa0")]
    for data in [entry.encode() for entry in changed] + malformed:
        bad.write_bytes(data)
        run(lean, "--link-ring", *link, bad, reject=True)
        run(replay, "--commit", ring, bad, nonce, reject=True)
        assert not nonce.exists()
    source.write_text(source.read_text().replace(str(k), str(k+1)))
    run(lean, "--link-ring", *link, boundary, reject=True)


with tempfile.TemporaryDirectory() as tmp:
    source, plan = Path(tmp) / "shared.no", Path(tmp) / "plan"
    definition = ("squares : nat -> nat -> nat -> type = x y n => "
                  "not (ne (add (mul x x) (mul y y)) n)\n")
    source.write_text(definition + "%query squares X X 18\n")
    plan.write_text(run(no, "--air", "16", source))
    expected = reconstruct(source, plan, "3 3 18")
    for malformed in ("3 4 18", "4 4 18", "3 3 19", "3 3", "3 3 18 0", "3 3 18\n$values 3 3 18"):
        reconstruct(source, plan, malformed, reject=True)
    # Reconstruction follows the annotated formula, independently of gate order.
    header, *lines = plan.read_text().splitlines()
    slots = [line for line in lines if line.startswith(("v", "k "))]
    gates = [line for line in lines if line not in slots]
    plan.write_text("\n".join([header, *slots, *reversed(gates)]) + "\n")
    assert reconstruct(source, plan, "3 3 18") == expected
    plan.write_text(plan.read_text() + "le 0 0\n")
    reconstruct(source, plan, "3 3 18", reject=True)

    # Anonymous inputs remain independent under the same definition.
    source.write_text(definition + "%query squares _ _ 25\n")
    plan.write_text(run(no, "--air", "16", source))
    assert reconstruct(source, plan, "3 4 25") != reconstruct(source, plan, "4 3 25")

    # An inlined head names an existing result. Sharing its RHS with a
    # previous local calculation must preserve the constraint on that result.
    rules = ("%rule step : X + 1 = Y -> next X Y\n"
             "%rule out : given X (X + 1)\n"
             "%rule pair : next X Y -> given X Z -> both X Y Z\n")
    values = Path(tmp) / "values"
    source.write_text(rules + "%query both 3 _ 4\n")
    plan.write_text(run(no, "--air", "16", source))
    values.write_text(run(no, "--air-witness", "16", source))
    run(replay, plan, values)
    source.write_text(rules + "%query both 3 _ 5\n")
    plan.write_text(run(no, "--air", "16", source))
    run(replay, plan, values, reject=True)

    # Only the intermediate exceeds the plan width.
    source.write_text("pos : nat -> type = x => lt 0 (mul x x)\n%query pos _\n")
    plan.write_text(run(no, "--air", "16", source))
    reconstruct(source, plan, "255")
    reconstruct(source, plan, "256", reject=True)
