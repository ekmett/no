"""Compare independent witnesses and prover layouts on the same checked judgment."""
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/judgment.py NO NO_REPLAY NO_CHECK NO_LF")
no, replay, lean, lf = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(*args, reject=False):
    result = subprocess.run(args, text=True, capture_output=True, timeout=45)
    if reject:
        assert result.returncode == (2 if args[0] == lf else 1) and not result.stdout, result
    else:
        assert result.returncode == 0, result
        if args[1:3] == ("--prove-fri", "--stats"):
            assert "tape_elements=" in result.stderr, result
            print(result.stderr.strip())
        elif args[1] in ("--prove-fri", "--prove-fri-reference"):
            assert not result.stderr, result
    return result.stdout


def reconstruct(source, plan, fields, reject=False):
    answer = plan.with_suffix(".answer")
    answer.write_text(f"$values {fields}\n")
    return run(lean, "--relation-values", source, plan, answer, reject=reject)


def compare_proofs(folder, ring, full):
    nonce, reference, tape = (folder / name for name in ("nonce", "reference", "tape"))
    root = run(replay, "--commit", ring, full, nonce).strip()
    opening = (root, ring, full, nonce)
    statement = run(replay, "--prove-fri", *opening, tape)
    assert run(replay, "--prove-fri-reference", *opening, reference) == statement
    measured = folder / "measured"
    assert run(replay, "--prove-fri", "--stats", *opening, measured) == statement
    assert reference.read_bytes() == tape.read_bytes() == measured.read_bytes()
    for proof in (reference, tape):
        status = run(replay, "--verify-projection", *opening, statement.strip(), proof)
        assert "verified sampled projection with full integer opening" in status
    changed = bytearray(tape.read_bytes())
    changed[len(changed) // 2] ^= 1
    tape.write_bytes(changed)
    run(replay, "--verify-projection", *opening, statement.strip(), tape, reject=True)
    return reference.stat().st_size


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
        nonce = folder / f"nonce-{i}"
        root = run(replay, "--commit", ring, bad, nonce).strip()
        for mode in ("--prove-fri", "--prove-fri-reference"):
            proof = folder / f"{mode}-{i}"
            run(replay, mode, root, ring, bad, nonce, proof, reject=True)
            assert not proof.exists()


def exercise(source, candidates, wrong):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        all_answers, plan, ring, cert, ground = (
            root / name for name in ("all.no", "plan", "ring", "cert", "ground.no"))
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
        cert.write_text(f"%check decide : ({wrong}).\n")
        run(lf, "--verify-proof", cert, source, reject=True)
        reconstruct(source, plan, wrong.split(" ", 1)[1], reject=True)
        previous = None
        for index, (answer, record) in enumerate(records.items()):
            folder = root / str(index)
            folder.mkdir()
            values, graph, full = (folder / name for name in ("values", "graph", "full"))
            values.write_text(record)
            evidence = run(lean, "--relation", source, plan, values)
            assert evidence.strip() == f"%check decide : ({answer})."
            cert.write_text(evidence)
            for checker in (lf, no):
                assert "verified 1 LF obligation" in run(checker, "--verify-proof", cert, source)

            ground.write_text(definition + f"solved : {answer} = decide.\n")
            graph.write_text(run(no, "--core", "solved", ground))
            full.write_text(run(lean, "--ring-values", plan, values))
            link = (source, plan, ring, full)
            assert run(lean, "--link-ring", graph, *link).strip() == "accept ring link"
            if previous is None:
                reject_changes(folder, graph, *link)
            else:
                run(lean, "--link-ring", previous, *link, reject=True)
            previous = graph
            size = compare_proofs(folder, ring, full)
            print(f"{answer}: identical proofs, {size} bytes")


exercise(examples / "overlap.no", [
    f"overlap 3 {8*i+u} {i} {u} {j} {v} {w}"
    for i, u, j, v, w in product(range(4), repeat=5)
    if v + w == 3 and 8*i + u == 8*j + w + 3
], "overlap 0 0 0 0 0 3 0")
exercise(examples / "pythagoras.no", [
    f"triple {a} {b} 25"
    for a, b in combinations(range(1, 25), 2)
    if a*a + b*b == 25*25
], "triple 10 24 26")

with tempfile.TemporaryDirectory() as tmp:
    source, plan = Path(tmp) / "shared.no", Path(tmp) / "plan"
    definition = ("squares : nat -> nat -> nat -> type = x y n => "
                  "not (ne (add (mul x x) (mul y y)) n).\n")
    source.write_text(definition + "%query squares X X 18.\n")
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
    source.write_text(definition + "%query squares _ _ 25.\n")
    plan.write_text(run(no, "--air", "16", source))
    assert reconstruct(source, plan, "3 4 25") != reconstruct(source, plan, "4 3 25")

    # An inlined head names an existing result. Sharing its RHS with a
    # previous local calculation must preserve the constraint on that result.
    rules = ("%rule step : X + 1 = Y -> next X Y. "
             "%rule out : given X (X + 1). "
             "%rule pair : next X Y -> given X Z -> both X Y Z.\n")
    values = Path(tmp) / "values"
    source.write_text(rules + "%query both 3 _ 4.\n")
    plan.write_text(run(no, "--air", "16", source))
    values.write_text(run(no, "--air-witness", "16", source))
    run(replay, plan, values)
    source.write_text(rules + "%query both 3 _ 5.\n")
    plan.write_text(run(no, "--air", "16", source))
    run(replay, plan, values, reject=True)

    # Only the intermediate exceeds the plan width.
    source.write_text("pos : nat -> type = x => lt 0 (mul x x). %query pos _.\n")
    plan.write_text(run(no, "--air", "16", source))
    reconstruct(source, plan, "255")
    reconstruct(source, plan, "256", reject=True)
