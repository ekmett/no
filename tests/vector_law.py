"""Check the element law against synthesized and separately replayed LF graphs."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (3, 5):
    raise SystemExit("Usage: python3 tests/vector_law.py NO NO_CHECK [NO_LEAN NO_REPLAY] (without -O)")
no, checker, *openers = (Path(arg).resolve() for arg in sys.argv[1:])
repo = Path(__file__).resolve().parents[1]
formal = repo / "formal"
stock = repo / "examples/transpose.no"


def run(*args):
    return subprocess.check_output(args, cwd=root, text=True, timeout=15)


def verify(batch):
    paths = [path for _, *files in batch for path in files]
    results = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "VectorCases.lean", *paths],
        cwd=formal, text=True).splitlines()
    assert results == [case[0] for case in batch], results


def check(source, expected="accept", proof=None):
    if isinstance(source, str):
        path = root / f"{len(cases)}.no"
        path.write_text(source)
        source = path
    i = len(cases)
    evidence, graph, rows = (root / f"{i}.{ext}" for ext in ("proof", "dag", "events"))
    evidence.write_text(proof or run(no, "--proof", source))
    graph.write_text(run(checker, "--compile-proof", evidence, source))
    rows.write_text(run(checker, "--events", graph, source))
    run(no, "--verify-events", rows, graph, source)
    cases.append((expected, rows, graph, source))
    return evidence.read_text()


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    cases = []
    answer = check(stock)
    direct = cases[-1]
    original = stock.read_text()
    check(original.replace(", m :", ", 1 m :").replace("replicate : n :", "replicate : 1 n :"))

    # The motive binder in fold hides this unused global type.
    check("p : type\n" + original, proof=answer)

    # The generated constructors bind A,N by first use. Asking for N,A
    # instead gives the same live operations after LF replay.
    vec = re.search(r"%data vec\b[^\n]*(?:\n[ \t]+[^\n]+)+", (stock.parent / "data.no").read_text())[0]
    library = original[original.index("replicate :"):]
    check(vec + "\n" + library)
    check(vec.replace("cons :", "cons : {N A} ->") + "\n" + library)

    # The erased length can occur between types. Keep the order among
    # the three type arguments, which selects inputs and output.
    shuffled = re.sub(r"zipWith :[^\n]*(?:\n[ \t]+[^\n]+)*", "zipWith : {A N} -> (A -o B -o C) -> "
                      "vec N A -o vec N B -o vec N C", library, count=1)
    check(vec + "\n" + shuffled)

    # Shift both family and object numbers, permute the declarations, rename all heads.
    before, rest = original.split("nil :", 1)
    empty, rest = rest.split("cons :", 1)
    library, goal = rest.split("%synth", 1)
    renamed = ("other : nat -> type -> type\nunused : nat\n" + before +
               "cons :" + library + "nil :" + empty + "%synth" + goal)
    for head, name in [("transpose", "swap"), ("vec", "block"), ("fold", "reduce"),
                       ("nil", "empty"), ("cons", "prepend"), ("zipWith", "combine"),
                       ("replicate", "copies")]:
        renamed = renamed.replace(head, name)
    check(renamed)

    def columns(xs, empty="nil", cons="cons"):
        return f"(fold {xs} (i => vec m (vec i a)) (replicate m {empty}) (k => zipWith {cons}))"

    def rebuild(xs, elem):
        return f"(fold {xs} (i => vec i {elem}) nil (k => cons))"

    def term(body):
        return f"transpose = n m a x => {body}"

    # Rebuild the input or the output, then nest several folds. Rebuilding
    # the base specializes nil and cons at cells as well as whole rows.
    inner = rebuild("x", "(vec m a)")
    check(stock, proof=term(columns(inner)))
    rebuilt = cases[-1]
    check(stock, proof=term(rebuild(columns("x"), "(vec n a)")))
    nested = rebuild(inner, "(vec m a)")
    empty = "(fold {0} {a} nil (i => vec i a) nil (k => cons))"
    check(stock, proof=term(columns(nested, empty)))

    # LF accepts all of these. Rebuilding cannot erase an unknown operation,
    # and a second operation at the type of cons makes its role ambiguous.
    rev = "rev : {0 n : nat} -> {0 a : type} -> vec n a -o vec n a\n"
    for xs in ["(rev x)", rebuild("(rev x)", "(vec m a)")]:
        check(original.replace("%synth", rev + "%synth"), "outside", term(columns(xs)))
    snoc = "snoc : {0 n : nat} -> {0 a : type} -> a -o vec n a -o vec (add n 1) a\n"
    check(original.replace("%synth", snoc + "%synth"), "outside", term(columns("x", cons="snoc")))
    # Even when the live syntax is unchanged, check the primitive's full type.
    check(original.replace("b -o c) ->", "b -o c) -o"), "outside", answer)
    check(original.replace("a b c : type", "b a c : type"), "outside", answer)
    check(original.replace("vec m (vec n a)", "vec n (vec m a)"), "outside")

    # The same live tree with the other width grade needs its own LF trace.
    _, _, graph, source = cases[0]
    valid_graphs = cases.copy()
    cases.append(("invalid", cases[1][1], graph, source))
    subprocess.run(["lake", "--wfail", "build", "VectorLaw"], cwd=formal, check=True,
                   stdout=subprocess.DEVNULL)
    verify(cases)

    openings = []
    if openers:
        lean, replay = openers
        # Rows belong to the producer only. The vector test consumes
        # the graph, source, public plan and opening after this point.
        for expected, rows, graph, goal in valid_graphs:
            plan = graph.with_suffix(".plan")
            full = graph.with_suffix(".values")
            compact = graph.with_suffix(".boundary")
            plan.write_text(run(lean, "--event-plan", graph, goal))
            full.write_text(run(lean, "--event-values", rows, graph, goal))
            compact.write_text(run(replay, "--boundary", plan, full))
            for record in (full, compact):
                openings.append((expected, "--opened", graph, goal, plan, record))

        # Both graphs have the same goal and recognized normal form.
        # Neither may borrow the other graph's plan or opening.
        for left, right in ((direct, rebuilt), (rebuilt, direct)):
            _, _, graph, goal = left
            other = right[2]
            assert graph.read_bytes() != other.read_bytes()
            for suffix in (".values", ".boundary"):
                for plan in (graph.with_suffix(".plan"), other.with_suffix(".plan")):
                    openings.append(("invalid", "--opened", graph, goal, plan, other.with_suffix(suffix)))
        # A separate invocation gets no event paths.
        verify(openings)
    print(f"Verified vector elements on {len(cases)} trace and {len(openings)} opening controls")
