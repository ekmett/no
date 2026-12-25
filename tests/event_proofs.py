"""Cross-check LF typing and resource flow through the public arithmetic proof interface."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/event_proofs.py NO NO_REPLAY NO_LEAN NO_CHECK")
no, replay, lean, checker = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True, timeout=30)
    error = 2 if tool in (no, checker) else 1
    assert p.returncode == (error if reject else 0), (args, p.stdout[:150], p.stderr[:300])
    if reject:
        assert not p.stdout and p.stderr, args
    return p.stdout


def propagate(plan):
    # Solve the emitted equalities and additions independently. A conflict
    # between two forced values means *no* private record could work.
    cells, gates, private = [], [], []
    for line in plan.splitlines()[1:]:
        op, *args = line.split()
        if op == "k":
            cells.append(int(args[0]))
        elif op == "v":
            private.append(len(cells))
            cells.append(None)
        else:
            assert op in ("eq", "add"), line
            gates.append(tuple(map(int, args)))
    conflict = False
    while True:
        changed = False
        for gate in gates:
            x, y = gate[:2]
            if len(gate) == 2:
                if cells[y] is None:
                    x, y = y, x
                target, value = x, cells[y]
            else:
                z = gate[2]
                if cells[x] is None or cells[y] is None:
                    continue
                target, value = z, cells[x] + cells[y]
            if value is None:
                continue
            if cells[target] is None:
                cells[target] = value
                changed = True
            elif cells[target] != value:
                conflict = True
        if not changed:
            assert None not in cells, "event record was not determined"
            return "$values " + " ".join(str(cells[i]) for i in private) + "\n", conflict


def compile_term(source, text):
    evidence.write_text(text)
    graph = run(checker, "--compile-proof", evidence, source)
    evidence.unlink()
    dag.write_text(graph)
    return graph


def refute(graph, label, *, typing=False):
    dag.write_text(graph)
    run(checker, "--verify-proof", dag, source, reject=True)
    run(checker, "--events", dag, source, reject=True)
    plan.write_text(run(lean, "--event-plan", dag, source))
    assignment, conflict = propagate(plan.read_text())
    assert conflict, label
    full.write_text(assignment)
    run(lean, "--link-events", dag, source, plan, full, reject=True)
    run(replay, "--boundary", plan, full, reject=True)
    if typing:
        # Remove just the contradictory public equalities. The record
        # then satisfies ordinary arithmetic, including every use check.
        # The source-bound linker must reject the changed plan.
        kept, literals = [], []
        for line in plan.read_text().splitlines():
            op, *args = line.split()
            if op in ("v", "k"):
                literals.append(int(args[0]) if op == "k" else None)
            elif op == "eq":
                x, y = (literals[int(i)] for i in args)
                if x is not None and y is not None and x != y:
                    continue
            kept.append(line)
        plan.write_text("\n".join(kept) + "\n")
        run(replay, "--boundary", plan, full)
        run(lean, "--link-events", dag, source, plan, full, reject=True)


def prove(source, text, name):
    compile_term(source, text)
    plan.write_text(run(lean, "--event-plan", dag, source))
    rows.write_text(run(checker, "--events", dag, source))
    full.write_text(run(lean, "--event-values", rows, dag, source))
    assert propagate(plan.read_text()) == (full.read_text(), False)
    rows.write_text(rows.read_text().splitlines()[0] + "\n")
    run(lean, "--event-values", rows, dag, source, reject=True)
    rows.unlink()
    short.write_text(run(replay, "--boundary", plan, full))
    nonce, proof = root / (name + ".nonce"), root / (name + ".proof")
    pin = run(replay, "--commit", plan, short, nonce).strip()
    claim = run(replay, "--prove-fri", pin, plan, full, nonce, proof).strip()
    for record in (full, short):
        assert run(lean, "--link-events", dag, source, plan, record).strip() == "accept event link"
        run(replay, "--verify-projection", pin, plan, record, nonce, claim, proof)
    fields = full.read_text().split()
    fields[-1] = str(int(fields[-1]) ^ 1)
    full.write_text(" ".join(fields) + "\n")
    run(lean, "--link-events", dag, source, plan, full, reject=True)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    evidence, dag, rows, plan, full, short, source = (
        root / n for n in ("term", "graph", "rows", "plan", "full", "short", "goal.no"))
    for name in ("apply", "swap", "additive"):
        example = examples / (name + ".no")
        prove(example, run(no, "--proof", example), name)

    # Two proofs with the same empty usage flow bind different public code.
    source.write_text("a : type. %synth take : a -> a -> a.")
    prove(source, "take = x y => x.", "outer")
    compile_term(source, "take = x y => y.")
    assert run(lean, "--event-plan", dag, source) != plan.read_text()
    run(lean, "--link-events", dag, source, plan, short, reject=True)
    source.write_text("a : type. %synth take : a -> a -o a.")
    run(lean, "--event-plan", dag, source, reject=True)

    # One shared variable may occur on both additive branches.
    source.write_text("a : type. %synth both : a -o a & a.")
    prove(source, "both = x => <x,x>.", "shared")

    # A shared variable occurrence must read its own lexical environment.
    source.write_text("a : type. b : type. %synth ids : (a -o a) & (b -o b).")
    prove(source, "ids = <x => x, y => y>.", "scoped")

    # Each redirect preserves closed, empty use. The declared and required
    # types differ in an atom, an arrow grade or a binary constructor.
    for label, target, body in [
        ("atom", "a -> b -> a", "x"),
        ("grade", "(a -> a) -> (a -o a) -> (a -> a)", "x"),
        ("constructor", "(a & a) -> (a -> a) -> a & a", "x"),
        ("projection", "(a & b) -> (b & b) -> a", "fst x"),
        ("shared", "a -> b -> a & a", "<x,x>"),
    ]:
        source.write_text(f"a : type. b : type. %synth take : {target}.")
        graph = compile_term(source, f"take = x y => {body}.")
        assert graph.count("\nvar 1\n") == 1
        refute(graph.replace("\nvar 1\n", "\nvar 0\n"), label, typing=True)

    # Re-use an unrestricted typing skeleton with linear binders. These
    # graphs still have simple types, so the arithmetic must exclude them.
    for label, result, body in [
        ("carry", "a", "k y y y"),  # 1+1+1 and 2+1 give equal weights but unequal counts.
        ("branches", "a & a", "<x,y>"),
        ("capture", "a", "g (k x y c)"),
    ]:
        raw = ("a : type. c : a. k : a -o a -o a -o a. g : a -> a. "
               f"%synth use : pi (w x : a) (w y : a). {result}.")
        source.write_text(raw)
        graph = compile_term(source, f"use = x y => {body}.")
        source.write_text(raw.replace("(w ", "(1 "))
        refute(graph.replace("\npi w ", "\npi 1 "), label)

    # The outermost linear variable needs more than a machine word.
    n = 65
    ty = "a -o " * n + "a"
    names = " ".join(f"x{i}" for i in range(n))
    source.write_text(f"a : type. collect : {ty}. %synth deep : {ty}.")
    prove(source, f"deep = {names} => collect {names}.", "wide")

print("LF event proofs: full and compact openings, scoped typing, carry and grade rejection")
