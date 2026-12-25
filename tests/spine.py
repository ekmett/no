"""A source fixes a typing problem. Each opening chooses its own linear application."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 4:
    raise SystemExit("Usage: python3 tests/spine.py NO_CHECK NO_LEAN NO_REPLAY")
check, lean, replay = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True, timeout=30)
    status = 2 if tool == check else 1
    assert p.returncode == (status if reject else 0), (args, p.stdout[:150], p.stderr[:300])
    if reject:
        assert not p.stdout and p.stderr, args
    return p.stdout


def compile_term(text):
    term.write_text(f"use = {text}.")
    graph = run(check, "--compile-proof", term, source)
    term.unlink()
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source)
    return graph


def record(masks, weights, *, borrow=False):
    # An independent witness, including for candidates the DAG reader rejects.
    words, total = [], 0
    for mask, z in zip(masks, weights, strict=True):
        q, lo = divmod(mask, z)
        if borrow and q % 2 == 0:
            q, lo = q - 1, lo + z
        total += z
        words.extend([z, (1 << 255) // z, q // 2, q // 2 * 2, q, q * z,
                      lo, lo + 1, max(0, z - lo - 1), total])
    return "$values " + " ".join(map(str, words)) + "\n"


def refute(candidate, failures):
    # Check the *reason* for rejection by removing only false equations.
    full.write_text(candidate)
    run(lean, "--link-spine", source, plan, full, reject=True)
    run(replay, "--boundary", plan, full, reject=True)
    inputs = iter(map(int, candidate.split()[1:]))
    slots, bad, kept = [], [], []
    holds = {"eq": lambda x, y: x == y, "mul": lambda x, y, z: x * y == z,
             "add": lambda x, y, z: x + y == z}
    for line in plan.read_text().splitlines():
        op, *args = line.split()
        if op == "v":
            slots.append(next(inputs))
        elif op == "k":
            slots.append(int(args[0]))
        elif op in holds and not holds[op](*(slots[int(i)] for i in args)):
            bad.append(op)
            continue
        kept.append(line)
    assert bad == failures, bad
    weakened.write_text("\n".join(kept) + "\n")
    run(replay, "--boundary", weakened, full)
    run(lean, "--link-spine", source, weakened, full, reject=True)


def prove(name, body, weights):
    graph = compile_term(f"f x y z => f {body}")
    full.write_text(run(lean, "--spine-values", dag, source))
    assert full.read_text() == record((5, 2, 5), weights)
    dag.unlink()
    nonce, proof, short = (root / (name + ext) for ext in (".nonce", ".proof", ".open"))
    short.write_text(run(replay, "--boundary", plan, full))
    assert len(short.read_text().split()) - 1 <= 6 * len(weights)
    pin = run(replay, "--commit", plan, short, nonce).strip()
    claim = run(replay, "--prove-fri", pin, plan, full, nonce, proof).strip()
    for opening in (full, short):
        run(replay, "--verify-projection", pin, plan, opening, nonce, claim, proof)
        assert run(lean, "--link-spine", source, plan, opening).strip() == "accept spine link"
    return graph, short, (pin, nonce, claim, proof)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, term, dag, plan, weakened, full = (
        root / path for path in ("goal.no", "term", "graph", "plan", "weakened", "values"))
    goal = ("a : type. b : type. %synth use : "
            "pi (1 f : a -o b -o a -o b) (1 x : a) (1 y : b) (1 z : a). b.")
    source.write_text(goal)
    plan.write_text(run(lean, "--spine-plan", source))
    graph, first, (pin, nonce, claim, proof) = prove("first", "x y z", (4, 2, 1))
    _, second, _ = prove("second", "z y x", (1, 2, 4))
    run(replay, "--verify-projection", pin, plan, second, nonce, claim, proof, reject=True)
    source.write_text(goal + "\n")
    run(lean, "--link-spine", source, plan, first, reject=True)
    source.write_text(goal)
    fields = first.read_text().split()
    for bad in [fields[:-1], [*fields, "0"], [fields[0], "3", *fields[2:]],
                [fields[0], "0" + fields[1], *fields[2:]]]:
        full.write_text(" ".join(bad) + "\n")
        run(lean, "--link-spine", source, plan, full, reject=True)
        run(replay, "--verify-projection", pin, plan, full, nonce, claim, proof, reject=True)

    # A valid eta-short proof lies outside the chosen spine shape.
    compile_term("f => f")
    run(lean, "--spine-values", dag, source, reject=True)
    source.write_text(goal.replace("(1 ", "(w "))
    run(lean, "--spine-plan", source, reject=True)
    repeated = compile_term("f x y z => f x y x").replace("\npi w ", "\npi 1 ")
    source.write_text(goal)
    mistyped = graph.replace("var 2", "var X").replace("var 1", "var 2").replace("var X", "var 1")
    for bad in [repeated, mistyped, graph.replace("var 3", "var 4"), graph.replace("bind use", "bind other")]:
        dag.write_text(bad)
        run(check, "--verify-proof", dag, source, reject=True)
        run(lean, "--spine-values", dag, source, reject=True)

    # Wrong type with exact coverage. Duplicate and missing addresses with correct types.
    refute(record((5, 2, 5), (2, 4, 1)), ["add", "add"])
    for weights in [(4, 2, 4), (1, 2, 1)]:
        refute(record((5, 2, 5), weights), ["eq"])

    # A missing middle bit cannot be borrowed from the remainder.
    source.write_text(goal.replace("a -o b -o a", "a -o a -o a"))
    plan.write_text(run(lean, "--spine-plan", source))
    refute(record((5, 5, 5), (4, 2, 1), borrow=True), ["add"])

    # 5 + 1 + 1 = 7 and each quotient is odd. Only divisibility excludes 5.
    source.write_text("a : type. %synth use : (a -o a -o a -o a) -o a -o a -o a -o a.")
    plan.write_text(run(lean, "--spine-plan", source))
    refute(record((7, 7, 7), (5, 1, 1)), ["mul"])

    # The domains differ only in the grade of a nested arrow.
    source.write_text("a : type. %synth use : ((a -> a) -o (a -o a) -o a) -o (a -o a) -o (a -> a) -o a.")
    plan.write_text(run(lean, "--spine-plan", source))
    compile_term("f x y => f y x")
    assert run(lean, "--spine-values", dag, source) == record((1, 2), (1, 2))
    refute(record((1, 2), (2, 1)), ["add", "add"])

print("Linear spines: two proofs of one source, typed addresses, power and exact coverage")
