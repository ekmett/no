"""Regenerate a rule-tree claim in Rust and validate its structure in Lean."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (3, 4):
    raise SystemExit("Usage: python3 tests/rule_tree.py NO NO_CHECK [NO_LEAN]")
no, checker = (Path(arg).resolve() for arg in sys.argv[1:3])
tools = (no, checker)
lean = Path(sys.argv[3]).resolve() if len(sys.argv) == 4 else None
example = Path(__file__).resolve().parents[1] / "examples/tree-fold.no"


def run(tool, *args, reject=False, usage=False):
    p = subprocess.run([tool, *args], cwd=root, timeout=10, capture_output=True,
                       env={"PATH": "/nonexistent", "HOME": str(root)}, text=True)
    expected = (1 if tool == lean else 2) if reject else (2 if usage else 0)
    assert p.returncode == expected, (args, p.returncode, p.stdout[:200], p.stderr)
    if reject or usage:
        assert not p.stdout and p.stderr, args
    if usage:
        assert "usage: no-lean --schedule" in p.stderr, args
    return p.stdout


def export(path, family="fold"):
    data = run(no, "--rule-tree", family, path)
    assert run(checker, "--rule-tree", family, path) == data
    return data


def verify(path, data, family="fold", reject=False):
    plan.write_text(data)
    for tool in tools:
        response = run(tool, "--verify-rule-tree", family, plan, path, reject=reject)
        if not reject:
            assert response.strip() == "verified rule-tree projection"


def accept(path, family="fold"):
    data = export(path, family)
    verify(path, data, family)
    if lean:
        assert run(lean, "--rule-tree", plan).strip() == "accept rule tree"
    return data


def project(path, family):
    schedule.write_text(run(no, "--schedule", family, path))
    run(checker, "--verify-schedule", family, schedule, path)


def replay(path, tree):
    project(path, plan.read_text().split()[1])
    text = run(lean, *joined, tree)
    assert text == run(lean, "--rule-tree", plan, tree)
    witness.write_text(text)
    run(checker, "--verify-proof", witness, path)
    graph.write_text(run(checker, "--compile-proof", witness, path))
    run(checker, "--verify-proof", graph, path)
    return text


def change(text, before, after):
    assert before in text, before
    return text.replace(before, after, 1)


def mutual():
    # The requested family matters at the root and at every recursive
    # edge. Both members have exactly the same input and output sorts.
    parity = example.with_name("parity.no")
    text = parity.read_text()
    tree = "(s (s z))"
    even = accept(parity, "even")
    for entry, expected in [("even", "yes"), ("odd", "no")]:
        source.write_text(change(text, "%query even ", f"%query {entry} "))
        assert run(no, source).strip() == f"{entry} {tree} {expected}"
        data = accept(source, entry)
        if lean:
            proof = replay(source, tree)
            assert all(name in proof for name in ("evenS", "oddS"))
            witness.write_text(run(no, "--proof", source))
            assert graph.read_text() == run(checker, "--compile-proof", witness, source)
        other = "odd" if entry == "even" else "even"
        verify(source, data, other, reject=True)

    # Members are a simultaneous order, independent of the names of
    # the measures and the order used to list them.
    grouped = "%terminates N (even N _) (odd N _)."
    source.write_text(change(text, grouped, "%terminates K (odd K _) (even K _)."))
    assert accept(source, "even") == even
    for bad in [change(text, "unary bit even odd.", "unary bit even."),
                change(text, "() (even _ _) (odd _ _).", "() (even _ _).")]:
        source.write_text(bad)
        for tool in tools:
            run(tool, "--rule-tree", "even", source, reject=True)

    # This query never calls odd at z. Its proof still checks even
    # though another member lacks a case. An overlapping even clause
    # keeps the number of clauses equal to the number of required pairs.
    source.write_text(change(text, "oddZ : odd z no.", "extra : even z yes."))
    witness.write_text(run(no, "--proof", source))
    run(checker, "--verify-proof", witness, source)
    incomplete = export(source, "even")
    verify(source, incomplete, "even")
    if lean:
        run(lean, "--rule-tree", plan, reject=True)
        run(lean, "--rule-tree", plan, tree, reject=True)

    # A different, terminating call graph returns the same final bit.
    # The caller needs a proof for odd at the recursive field.
    redirected = change(even, "w odd 0 1", "w even 0 1")
    verify(parity, redirected, "even", reject=True)
    if lean:
        run(lean, "--rule-tree", plan)
        wrong = run(lean, "--rule-tree", plan, tree)
        assert f"(even {tree} yes)" in wrong
        project(parity, "even")
        run(lean, *joined, tree, reject=True)
        witness.write_text(wrong)
        run(checker, "--verify-proof", witness, parity, reject=True)
        for bad in [change(even, "member odd", "member even"),
                    change(even, "member odd\n", ""),
                    change(even, "w odd 0 1", "w absent 0 1"),
                    change(even, "w odd 0 1", "w odd 1 0"),
                    change(even, "head odd z", "head even z")]:
            plan.write_text(bad)
            run(lean, "--rule-tree", plan, reject=True)

    # A group can compare input positions across independent modes.
    # The tree fragment additionally requires the two shared sorts.
    spare = ("same : unary -> unary -> type. %mode same +X -Y. "
             "%worlds () (same _ _). %terminates N (even N _) (odd N _) (same N _).")
    source.write_text(change(text, grouped, spare).replace("bit even odd.", "bit even odd same."))
    run(no, source)
    for tool in tools:
        run(tool, "--rule-tree", "even", source, reject=True)

    # Siblings can call different relations, and call results still
    # follow the telescope even when one is returned twice.
    source.write_text("""tree : type. tip : tree. node : tree -> tree -> tree.
        value : type. a : value. b : value. c : value. both : value -> value -> value.
        r : tree -> value -> type. l : tree -> value -> type. t : tree -> value -> type.
        %mode r +I -O. %mode l +I -O. %mode t +I -O.
        ra : r tip a. lb : l tip b. tc : t tip c.
        rr : {0 i : tree} -> {0 x : value} -> l i x ->
          pi (0 j : tree) (0 y : value). t j y -> r (node i j) (both y x).
        ll : {0 i j : tree} -> {0 x : value} -> r i x -> l (node i j) x.
        tt : {0 i j : tree} -> {0 x : value} -> r j x -> t (node i j) (both x x).
        %worlds () (l _ _) (r _ _) (t _ _).
        %terminates I (t I _) (r I _) (l I _).
        %freeze tree value r t l. %query r (node tip (node tip tip)) _.""")
    accept(source, "r")
    assert "both (both a a) b" in run(no, source)
    if lean:
        assert "both (both a a) b" in replay(source, "(node tip (node tip tip))")

    # A group from an imported signature preserves all qualified names.
    (root / "Parity.no").write_text(text.split("%query")[0])
    source.write_text("%import Parity. %query Parity::odd (Parity::s Parity::z) _.")
    accept(source, "Parity::odd")
    if lean:
        replay(source, "(Parity::s Parity::z)")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, plan = root / "case.no", root / "rules"
    schedule = root / "schedule"
    joined = ("--schedule", schedule, "--rule-tree", plan)
    base = example.read_text()
    assert run(no, example).strip() == "fold (fork red (wrap blue)) (pair right left)"
    witness, graph = root / "witness", root / "graph"
    mutual()
    tree = "(fork red (wrap blue))"
    witness.write_text(run(no, "--proof", example))
    run(checker, "--verify-proof", witness, example)
    claim = accept(example)
    if lean:
        help_text = run(lean, "--help")
        assert "--rule-tree PLAN [INPUT]" in help_text and "--rule-tree RULES [INPUT]" in help_text
        assert "--recursive [INPUT ...]" in help_text
        # Compare independently generated terms after elaboration. Both
        # the text witness and its explicit graph must replay on the query.
        reference = run(checker, "--compile-proof", witness, example)
        proof = replay(example, tree)
        assert graph.read_text() == reference
        assert "fold" in run(lean, *joined)
        for bad in (joined[:-1], (*joined, tree, tree), (*joined, "--help"),
                    ("--schedule", "absent", "--recursive", "z", "--termination")):
            run(lean, *bad, usage=True)
        run(lean, *joined[:-1], root / "missing", reject=True)
        run(lean, *joined, "(fork red)", reject=True)
        # Recursive coverage still accepts each changed field. The rule
        # tree requires both an unrestricted grade and visible syntax.
        original = schedule.read_text()
        for field in (" 1\n", " many implicit\n"):
            schedule.write_text(change(original, " many\n", field))
            run(lean, "--schedule", schedule, "--recursive")
            run(lean, *joined, tree, reject=True)
        # The fork binds distinct field levels in argument order. The
        # actual levels may be renamed independently of the clause spine.
        axis = original.split("\noutput ", 1)[0]
        fork = next(s for s in axis.splitlines() if s.startswith("choice @ @ "))
        ctor, x, y, sort = fork.rsplit(" ", 3)
        schedule.write_text(change(original, fork, f"{ctor} {y} {x} {sort}"))
        assert run(lean, *joined, tree) == proof
        schedule.write_text(change(original, fork, f"{ctor} {x} {x} {sort}"))
        run(lean, *joined, tree, reject=True)
        schedule.write_text(original)
        witness.write_text(change(proof, "atBlue", "atRed"))
        run(checker, "--verify-proof", witness, example, reject=True)
        witness.write_text(run(lean, "--rule-tree", plan, "blue"))
        run(checker, "--verify-proof", witness, example, reject=True)
        for malformed in ["", "(red)", "red blue", "(wrap red", "wrap red",
                          "(fork red left)", "(fork blue)", "red. %import Extra."]:
            run(lean, "--rule-tree", plan, malformed, reject=True)
    for tool in tools:
        args = ("--verify-rule-tree", "fold", plan, example)
        assert run(tool, "--steps", "1000000", "--rule-tree", "fold", example) == claim
        run(tool, "--steps", "0", "--rule-tree", "fold", example, reject=True)
        run(tool, "--steps", "0", *args, reject=True)
        run(tool, "--help", *args, reject=True)
        run(tool, *args, "--verify-proof", plan, reject=True)
        run(tool, "--rule-tree", "fold", "--help", reject=True)

    # A plan identifies free constructors and clause arguments, independent
    # of the arena and the spelling of bound variables.
    source.write_text("unused : type. noise : unused.\n" + base.replace(
        "{0 l r : shape}", "{0 a b : shape}").replace(
        "fold x l -> fold y r", "fold x a -> fold y b").replace("pair r l", "pair b a"))
    assert accept(source) == claim

    # A valid plan for another declaration is not evidence for this one.
    for before, after in [
        ("pair r l", "pair l r"),
        ("fold x l -> fold y r", "fold y r -> fold x l"),
        ("pi (0 x : tree) (0 y : shape).", "{0 x : tree} -> {0 y : shape} ->"),
        ("atBlue :", "blueCase :"),
        ("fold x l -> fold y r", "fold x l -> fold x r"),
    ]:
        source.write_text(change(base, before, after))
        other = accept(source)
        if lean:
            replay(source, tree)
        verify(source, claim, reject=True)
        if lean:
            # Both plans pass independently. Their exact hidden levels,
            # call operands, clause names and result spines must agree.
            run(lean, *joined, tree, reject=True)
        verify(example, other, reject=True)

    # A premise is a binder too. Later parameters retain their original
    # levels, and both calls read only their own prefix of the telescope.
    interleaved = change(base,
        "{0 x y : tree} -> {0 l r : shape} ->\n  fold x l -> fold y r",
        "{0 x : tree} -> {0 l : shape} -> fold x l ->\n"
        "  pi (0 y : tree) (0 r : shape). fold y r")
    source.write_text(interleaved)
    assert run(no, source) == run(no, example)
    witness.write_text(run(no, "--proof", source))
    run(checker, "--verify-proof", witness, source)
    ordered = accept(source)
    if lean:
        replay(source, tree)
    verify(source, claim, reject=True)
    # Swap result levels while preserving freshness and sorts. The first
    # premise of atFork would now refer to a parameter introduced later.
    bad = change(ordered, "call 2 w fold 0 1\nnamed 3", "call 2 w fold 0 4\nnamed 3")
    bad = change(bad, "call 5 w fold 3 4", "call 5 w fold 3 1")
    verify(source, bad, reject=True)
    if lean:
        run(lean, "--rule-tree", plan, reject=True)

    # Coverage does not imply uniqueness. Both successful rules count.
    overlapping = change(base, "%worlds", "alsoRed : fold red right.\n%worlds")
    source.write_text(overlapping.split("%query")[0] + "%query all fold red _.")
    assert sorted(run(no, source).splitlines()) == ["fold red left", "fold red right"]
    overlap = accept(source)
    verify(source, claim, reject=True)
    if lean:
        source.write_text(overlapping.split("%query")[0] + "%query fold red _.")
        plan.write_text(overlap)
        assert "atRed" in replay(source, "red")

    # The same family may supply both arguments. Swapping the family name
    # must still change the claim.
    source.write_text("""bit : type. off : bit. on : bit.
        flip : bit -> bit -> type. %mode flip +X -Y.
        turnOff : flip on off. turnOn : flip off on.
        %worlds () (flip _ _). %terminates X (flip X _).
        copy : bit -> bit -> type. %mode copy +X -Y.
        copyOn : copy on on. copyOff : copy off off.
        %worlds () (copy _ _). %terminates X (copy X _).
        %freeze bit flip copy.""")
    flip = accept(source, "flip")
    copy = accept(source, "copy")
    verify(source, flip, "copy", reject=True)
    verify(source, copy, "flip", reject=True)

    # A signature may declare a recursive constructor without a leaf.
    # Coverage on every finite input does not produce an inhabitant.
    source.write_text("""
        loop : type. turn : loop -> loop.
        answer : type. yes : answer.
        fold : loop -> answer -> type. %mode fold +X -Y.
        again : {0 x : loop} -> pi (0 y : answer). fold x y -> fold (turn x) y.
        %worlds () (fold _ _). %terminates X (fold X _). %freeze loop answer fold.
    """)
    accept(source)
    if lean:
        project(source, "fold")
        run(lean, *joined)
        run(lean, *joined, "(turn turn)", reject=True)

    # A dependency edit invalidates the old export of the same family.
    library = root / "Tree.no"
    source.write_text("%import Tree.")
    library.write_text(base.split("%query")[0])
    imported = accept(source, "Tree::fold")
    if lean:
        term = "(Tree::fork Tree::red (Tree::wrap Tree::blue))"
        source.write_text(f"%import Tree. %query Tree::fold {term} _.")
        verify(source, imported, "Tree::fold")
        replay(source, term)
    source.write_text("%import Tree. %open Tree.")
    assert accept(source) == imported
    (root / "Thin.no").write_text("%import Tree.")
    source.write_text("%import Thin.")
    for tool in tools:
        run(tool, "--rule-tree", "Tree::fold", source, reject=True)
    verify(source, imported, "Tree::fold", reject=True)
    source.write_text("%import Tree.")
    library.write_text(change(library.read_text(), "fold blue right", "fold blue left"))
    verify(source, imported, "Tree::fold", reject=True)
    assert accept(source, "Tree::fold") != imported

    if lean:
        # The complete signature may include private clauses. A projection
        # does not grant permission to spell them in a source proof.
        (root / "Base.no").write_text("bit : type. off : bit. on : bit. "
                                      "flip : bit -> bit -> type. %mode flip +X -Y.")
        (root / "Hidden.no").write_text("%import Base. "
            "turnOff : Base::flip Base::on Base::off. turnOn : Base::flip Base::off Base::on.")
        (root / "Thin.no").write_text("%import Hidden.")
        public = """%import Base. %import Hidden.
            %worlds () (Base::flip _ _). %terminates X (Base::flip X _).
            %freeze Base::bit Base::flip. %query Base::flip Base::off _."""
        source.write_text(public)
        complete = accept(source, "Base::flip")
        replay(source, "Base::off")
        source.write_text(change(public, "%import Hidden.", "%import Thin."))
        verify(source, complete, "Base::flip")
        for file in (witness, graph):
            run(checker, "--verify-proof", file, source, reject=True)

        # Recursion depth alone cannot bound expansion of duplicated results.
        source.write_text(change(base, "fold (wrap x) y.", "fold (wrap x) (pair y y)."))
        accept(source)
        run(lean, "--rule-tree", plan, "(wrap " * 50 + "red" + ")" * 50, reject=True)

    # The frontend is responsible for the declaration and descent checks.
    for before, after in [
        ("%mode fold +X -Y.", ""),
        ("%worlds () (fold _ _).", ""),
        ("%terminates X (fold X _).", ""),
        ("%freeze tree shape fold.", "%freeze tree fold."),
        ("wrap : tree -> tree.", "wrap : tree -o tree."),
        ("(0 y : shape)", "(w y : shape)"),
        ("fold x y ->", "fold x y -o"),
        ("fold x y ->", "fold (wrap x) y ->"),
        ("pi (0 x : tree) (0 y : shape). fold x y -> fold (wrap x) y.",
         "pi (0 x : tree). fold x left -> fold (wrap x) left."),
    ]:
        source.write_text(change(base, before, after))
        for tool in tools:
            run(tool, "--rule-tree", "fold", source, reject=True)

    # A faithful projection alone does not prove coverage or fresh outputs.
    for text in [
        change(base, "atBlue : fold blue right.", ""),
        change(base, "tree : type.", "tree : type. extra : tree."),
        change(base, "{0 l r : shape}", "{0 l : shape}").replace(
            "fold y r -> fold (fork x y) (pair r l)", "fold y l -> fold (fork x y) (pair l l)"),
    ]:
        source.write_text(text)
        verify(source, claim, reject=True)
        verify(source, export(source))
        if lean:
            run(lean, "--rule-tree", plan, reject=True)
            run(lean, "--rule-tree", plan, "red", reject=True)

    # The independent checker sees the full projected signature. Force
    # errors in coverage, freshness, telescope references and result arity
    # without relying on malformed LF or parser failures.
    for before, after in [
        ("input red 0", "input red 1"),
        ("input blue 0", "input red 0"),
        ("output pair 2", "output pair 1"),
        ("clause atFork", "clause atRed"),
        ("head fold blue", "head fold red"),
        ("head fold fork 0 1", "head fold fork 0 0"),
        ("implicit 0 0 tree", "implicit 0 1 tree"),
        ("named 1 0 shape", "named 1 0 tree"),
        ("call 4 w fold 0 2", "call 4 w fold 0 5"),
        ("call 4 w fold 0 2", "call 4 1 fold 0 2"),
        ("call 5 w fold 1 3", "call 4 w fold 1 3"),
        ("call 5 w fold 1 3", "call 5 w fold 1 2"),
        ("call 5 w fold 1 3", "call 5 w other 1 3"),
        ("return pair 3 2", "return pair 3 0"),
        ("alias 1", "alias 2"),
        ("end\n", ""),
    ]:
        bad = change(claim, before, after)
        verify(example, bad, reject=True)
        if lean:
            run(lean, "--rule-tree", plan, reject=True)

print("Rule trees: source identity, closed signatures, structural descent and returned variables")
