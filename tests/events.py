"""Check fixed-width derivations against the public LF goal and its evidence."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/events.py NO NO_CHECK")
no, checker = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True,
                       env={"PATH": "/nonexistent", "HOME": str(root)}, timeout=15)
    assert p.returncode == (2 if reject else 0), (args, p.stdout[:120], p.stderr[:300])
    if reject:
        assert p.stderr and not p.stdout, args
    return p.stdout


def trace(source, term):
    evidence.write_text(term)
    dag.write_text(run(checker, "--compile-proof", evidence, source))
    evidence.unlink()
    run(checker, "--verify-proof", dag, source)
    rows = run(checker, "--events", dag, source)
    assert rows == run(no, "--events", dag, source)
    header, *body = rows.splitlines()
    assert header == "NO-EVENTS-1" and body
    assert all(len(line.split()) == 7 for line in body)
    table.write_text(rows)
    for tool in checker, no:
        assert run(tool, "--verify-events", table, dag, source).startswith("verified ")
    return rows


def reject(rows):
    table.write_text(rows)
    run(checker, "--verify-events", table, dag, source, reject=True)


def change(rows, op, field, replacement):
    lines = rows.splitlines()
    i = next(i for i, line in enumerate(lines) if line.startswith(op + " "))
    row = lines[i].split()
    value = str(replacement(row))
    assert row[field] != value, row
    row[field] = value
    lines[i] = " ".join(row)
    return "\n".join(lines) + "\n"


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    evidence, dag, table = (root / name for name in ("text", "graph", "events"))
    for name in ("apply", "swap", "additive"):
        source = examples / (name + ".no")
        trace(source, run(no, "--proof", source))

    source = root / "goal.no"
    source.write_text("a : type. %synth take : a -> a -> a.")
    outer = trace(source, "take = x y => x.")
    inner = trace(source, "take = x y => y.")
    # The same source accepts each witness. The lookup must follow the
    # selected de Bruijn index, even though both binders have the same type.
    assert outer != inner
    reject(outer)
    reject(change(inner, "var", 2, lambda _: 0))  # Drop its environment.
    reject(change(inner, "var", 4, lambda _: 0))  # Drop the lookup target.
    reject(inner + inner.splitlines()[-1] + "\n")
    reject("\n".join(inner.splitlines()[:-1]) + "\n")
    # The same text remains valid with a linear second binder. The prior
    # unrestricted graph and rows describe a different public judgment.
    source.write_text("a : type. %synth take : a -> a -o a.")
    evidence.write_text("take = x y => y.")
    run(checker, "--verify-proof", evidence, source)
    run(checker, "--verify-proof", dag, source, reject=True)
    reject(inner)

    # The graph shares a term across contexts; the derivation checks
    # that occurrence against the type of the corresponding alternative.
    source.write_text("a : type. b : type. %synth ids : (a -o a) & (b -o b).")
    trace(source, "ids = <x => x, y => y>.")
    source.write_text("a : type. %synth both : a -o a & a.")
    shared = trace(source, "both = x => <x,x>.")
    reject(change(shared, "pair", 5, lambda row: row[4]))
    reject(change(shared, "var", 6, lambda _: 0))
    reject(change(shared, "use", 4, lambda _: 0))
    # Additive branches may consume the same set in different orders.
    source.write_text("a : type. join : a -o a -o a. %synth flip : a -o a -o a & a.")
    orders = trace(source, "flip = x y => <join x y, join y x>.")
    reject(change(orders, "merge", 6, lambda _: 0))

    # These are valid unrestricted functions. Tightening just the input
    # grade leaves the same syntax, but invalidates its resource flow.
    for declarations, result, body in [
        ("hi : a.", "a & a", "<x,hi>"),               # Unequal branch footprints.
        ("f : a -o b -o c. g : a -o b.", "c", "f x (g x)"),  # Overlapping subtrees.
        ("f : a -> b. g : b -o c.", "c", "g (f x)"),  # Linear capture in a many argument.
    ]:
        unrestricted = f"a : type. b : type. c : type. {declarations} %synth goal : a -> {result}."
        source.write_text(unrestricted)
        rows = trace(source, f"goal = x => {body}.")
        source.write_text(unrestricted.replace("goal : a ->", "goal : a -o"))
        # Follow the binding to its actual goal, avoiding assumptions
        # about the order in which the graph interns nested subterms.
        lines = dag.read_text().splitlines()
        goal = int(lines[-1].split()[2]) + 1
        assert lines[goal].startswith("arrow w ")
        lines[goal] = lines[goal].replace("arrow w ", "arrow 1 ")
        dag.write_text("\n".join(lines) + "\n")
        run(checker, "--verify-proof", dag, source, reject=True)
        run(checker, "--events", dag, source, reject=True)
        reject(rows)

    # Width is independent of the number of binders and live resources.
    # The deepest lookup and one union both cross a machine-word boundary.
    for width in (3, 65):
        ty = "a -o " * width + "a"
        names = " ".join(f"x{i}" for i in range(width))
        source.write_text(f"a : type. collect : {ty}. %synth deep : {ty}.")
        rows = trace(source, f"deep = {names} => collect {names}.")
        reject(change(rows, "app", 5, lambda row: row[4]))

    # The kernel handles dependent use. A simple event checker must
    # reject unsupported inputs rather than erasing a dependency.
    source.write_text("%synth ident : pi (0 a : type). a -o a.")
    evidence.write_text("ident = a x => x.")
    dag.write_text(run(checker, "--compile-proof", evidence, source))
    run(checker, "--verify-proof", dag, source)
    run(checker, "--events", dag, source, reject=True)
    reject(rows)

print("LF events: scoped lookups, graded applications, additive branches and wide resource sets")
