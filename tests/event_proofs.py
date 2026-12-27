"""Cross-check LF typing and resource flow through the public arithmetic proof interface."""
from pathlib import Path
import re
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
                # A case may force a handler's footprint from its body
                # or from the result and subject. Solve in either direction.
                if cells[x] is not None and cells[y] is not None:
                    target, value = z, cells[x] + cells[y]
                elif cells[z] is None:
                    continue
                elif x == y:
                    if cells[z] % 2:
                        conflict = True
                        continue
                    target, value = x, cells[z] // 2
                elif cells[x] is not None:
                    target, value = y, cells[z] - cells[x]
                elif cells[y] is not None:
                    target, value = x, cells[z] - cells[y]
                else:
                    continue
                if value < 0:
                    conflict = True
                    continue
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


def inner_argument(graph):
    # Specialize the outermost application at the nearer binder. Both
    # variables already occur in the types, so graph sharing is unchanged.
    header, *nodes = graph.splitlines()
    app = max(i for i, row in enumerate(nodes) if row.startswith("app "))
    _, fn, arg = nodes[app].split()
    assert nodes[int(arg)] == "var 1"
    nodes[app] = f"app {fn} {nodes.index('var 0')}"
    return "\n".join([header, *nodes]) + "\n"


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


def prove(source, text, name, *, both_layouts=False):
    compile_term(source, text)
    plan.write_text(run(lean, "--event-plan", dag, source))
    original = run(checker, "--events", dag, source)
    rows.write_text(original)
    full.write_text(run(lean, "--event-values", rows, dag, source))
    assert propagate(plan.read_text()) == (full.read_text(), False)
    rows.write_text(original.splitlines()[0] + "\n")
    run(lean, "--event-values", rows, dag, source, reject=True)
    rows.unlink()
    short.write_text(run(replay, "--boundary", plan, full))
    nonce, proof = root / (name + ".nonce"), root / (name + ".proof")
    pin = run(replay, "--commit", plan, short, nonce).strip()
    claim = run(replay, "--prove-fri", pin, plan, full, nonce, proof).strip()
    proofs = [(claim, proof)]
    if both_layouts:
        expanded = root / (name + ".expanded")
        opening = (pin, plan, short, nonce)
        other = run(replay, "--prove-fri", "--expanded", *opening, expanded).strip()
        proofs.append((other, expanded))
        run(replay, "--verify-projection", *opening, claim, expanded, reject=True)
    for record in (full, short):
        assert run(lean, "--link-events", dag, source, plan, record).strip() == "accept event link"
        for public, artifact in proofs:
            run(replay, "--verify-projection", pin, plan, record, nonce, public, artifact)
    fields = full.read_text().split()
    fields[-1] = str(int(fields[-1]) ^ 1)
    wrong = root / "wrong"
    wrong.write_text(" ".join(fields) + "\n")
    run(lean, "--link-events", dag, source, plan, wrong, reject=True)
    return original


def replay_declarations(text, original, *, same_plan):
    source.write_text(text)
    rows.write_text(original)
    run(checker, "--verify-proof", dag, source)
    run(checker, "--verify-events", rows, dag, source)
    run(lean, "--verify-events", rows, dag, source)
    assert (run(lean, "--event-plan", dag, source) == plan.read_text()) == same_plan, text
    for record in (full, short):
        run(lean, "--link-events", dag, source, plan, record, reject=not same_plan)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    evidence, dag, rows, plan, full, short, source = (
        root / n for n in ("term", "graph", "rows", "plan", "full", "short", "goal.no"))
    for name in ("apply", "swap", "additive", "dependent", "push"):
        example = examples / (name + ".no")
        prove(example, run(no, "--proof", example), name)
    example = examples / "transpose.no"
    prove(example, run(no, "--proof", example), "transpose", both_layouts=True)

    # The second goal pins the erased type of the first application.
    # The final binding contributes a nonempty linear flow to this plan.
    linked = ("a : type\nx : a\ny : a\npair : a -> a -> type\nout : type\n"
              "rule : {0 t : type}. out\nrequires : out -> type\n"
              "ok : requires (rule {pair x y})\n%synth chosen : out\n"
              "%synth done : requires chosen\n%synth carry : a -o a\n")
    source.write_text(linked)
    dag.write_text(run(no, "--proof-graph", source))
    run(checker, "--verify-proof", dag, source)
    chronological = run(checker, "--events", dag, source)
    rows.write_text(chronological)
    plan.write_text(run(lean, "--event-plan", dag, source))
    full.write_text(run(lean, "--event-values", rows, dag, source))
    assert propagate(plan.read_text()) == (full.read_text(), False)
    short.write_text(run(replay, "--boundary", plan, full))
    for record in (full, short):
        run(lean, "--link-events", dag, source, plan, record)
    # Charging the erased type argument as an unrestricted operand
    # would leave its empty footprint unchanged.
    assert "arg 0 " in chronological
    rows.write_text(chronological.replace("arg 0 ", "arg 2 ", 1))
    run(checker, "--verify-events", rows, dag, source, reject=True)
    run(lean, "--event-values", rows, dag, source, reject=True)
    # The two assumptions still have the same types. The ordered source
    # changed, so the earlier public plan no longer links to this graph.
    replay_declarations(linked.replace("x : a\ny : a", "y : a\nx : a"),
                        chronological, same_plan=False)

    # Equal empty footprints do not make the erased values interchangeable.
    # The public graph and lexical slot still fix the argument of f.
    base = "a : type\nb : type\nc : type\nf : a -o c\n"
    source.write_text(base + "take : (0 u : c) -> a -o b\n%synth use : (0 v : a) -> a -o b")
    original = prove(source, "use = v x => take (f v) x", "erased-object")
    rows.write_text(original)
    compile_term(source, "use = v x => take (f x) x")
    run(lean, "--event-values", rows, dag, source, reject=True)
    run(lean, "--link-events", dag, source, plan, full, reject=True)

    source.write_text(base + "take : (0 u v : c) -> a -o b\n%synth use : a -o b")
    prove(source, "use = x => take (f x) (f x) x", "erased-shared")
    source.write_text(base + "fan : (0 y : c) -> a -o c\n"
                      "take : (0 y : c) -> a -o b\n%synth use : a -o b")
    prove(source, "use = x => take (fan (f x) x) x", "erased-nested")
    # An erased occurrence cannot discharge a live binder.
    source.write_text("a : type\nb : type\ntake : (0 x : a) -> b\n%synth use : (a & a) -> b")
    graph = compile_term(source, "use = p => take (fst p)")
    source.write_text(source.read_text().replace("(a & a) ->", "(a & a) -o"))
    refute(graph.replace("arrow w ", "arrow 1 "), "unused under erasure")

    # Changing a hidden type creates a typing conflict even though all
    # resource equations still hold.
    source.write_text(base + "take : (1 x : a, 0 u v : c) -> b\n%synth use : (0 w : c) -> a -o b")
    graph = compile_term(source, "use = w x => take x w (f x)")
    header, *nodes = graph.splitlines()
    head = next(i for i,r in enumerate(nodes) if r.startswith("const f "))
    actual = next(i for i,r in enumerate(nodes) if r.startswith(f"app {head} "))
    nodes[actual] = f"app {head} {nodes.index('var 1')}"
    refute("\n".join([header, *nodes]) + "\n", "erased type", typing=True)

    # The explicit graph for cons records its type, position and count.
    # Changing the unused sibling's result leaves this proof unchanged.
    vec = re.search(r"^%data vec\b[^\n]*(?:\n[ \t]+[^\n]*)+", (examples / "data.no").read_text(), re.M)[0]
    push = "\n%synth push : (0 n : nat, 0 a : type) -> a -o vec n a -o vec (add n 1) a"
    source.write_text(vec + push)
    original = prove(source, "push = n a x xs => cons x xs", "data-push")
    changed = vec.replace("vec 0 A", "vec 1 A")
    assert changed != vec
    replay_declarations(changed + push, original, same_plan=True)

    # The generated case type omits constructor names and result indices.
    # The original graph and rows still replay after these edits. The plan
    # must bind the entire selected family before index normalization.
    choose = ("\n%synth choose : (0 n : nat, 0 a r : type) -> vec n a -o "
              "(((0 c : type) -> r) & ((0 c : type, 0 k : nat) -> c -o vec k c -o r)) -o r")
    source.write_text(vec + choose)
    original = prove(source, "choose = n a r xs h => vec_case {r} {n} {a} xs h", "choose")
    spare = "\n%data spare : type where\n  seed : spare\n"
    replay_declarations(vec + spare + choose, original, same_plan=True)
    for old, new, same in [
        ("N", "K", True),
        ("nil : vec 0 A", "nil : {0 a : type} -> vec 0 a", True),
        ("N 1", "N 2", False),
        ("vec 0 A", "vec (mul 0 2) A", False),
        ("nil", "empty", False),
        ("nil : vec 0 A", "nil : (0 a : type) -> vec 0 a", False),
    ]:
        changed = vec.replace(old, new)
        assert changed != vec
        replay_declarations(changed + choose, original, same_plan=same)

    # A constructor's local family keeps every argument in the
    # declaration manifest. The generated handler exposes a hidden
    # constructor parameter explicitly, leaving the graph unchanged.
    boxed = ("%data box : type where\n"
             "  seal : (0 p : nat -> nat -> type) -> p 2 3 -o box\n")
    handler = ("handler : (0 p : nat -> nat -> type) -> p 2 3 -o box\n"
               "%synth use : box -o box")
    source.write_text(boxed + handler)
    original = prove(source, "use = x => box_case {box} x handler", "family-argument")
    renamed = boxed.replace("0 p", "0 r").replace("p 2 3", "r 2 3")
    replay_declarations(renamed + handler, original, same_plan=True)
    implicit = boxed.replace("(0 p : nat -> nat -> type) ->", "{0 p : nat -> nat -> type} ->")
    replay_declarations(implicit + handler, original, same_plan=False)

    # The two hidden naturals have identical domains. Changing their order
    # preserves the case handler type but changes the constructor result.
    stamp = "%data stamp : nat -> nat -> type where\n  seal : {Y X} -> stamp X Y\n"
    goal = "%synth openStamp : stamp 2 3 -o ((0 x y : nat) -> nat) -o nat"
    source.write_text(stamp + goal)
    original = prove(source, "openStamp = s h => stamp_case {nat} {2} {3} s h", "stamp")
    replay_declarations(stamp.replace("{Y X}", "{Y}") + goal, original, same_plan=True)
    replay_declarations(stamp.replace("{Y X}", "{X Y}") + goal, original, same_plan=False)

    # All five object slots are generated by these two indexed blocks.
    # The second block refers to the first, including at a type argument
    # of the case result. There is no external object premise.
    source.write_text("%data chain : nat -> type where\n  start : chain 0\n"
                      "  more : (0 n : nat) -> chain n -o chain (add n 1)\n"
                      "%data wrapped : type -> type where\n"
                      "  hide : (0 n : nat, 0 a : type) -> chain n -o wrapped a\n"
                      "%synth use : wrapped (chain 2)")
    prove(source, "use = chain_case {wrapped (chain 2)} {2} (more 1 (more 0 start)) "
          "<hide 0 (chain 2) start, n x => hide n (chain 2) x>", "indexed-blocks")

    # Saturated cases expose the actual operands under both interpreters.
    # The indexed send carries an erased natural, a reusable function and
    # a linear function. Equivalent index expressions preserve the type.
    # The public graph and plan still commit to the supplied spelling.
    source.write_text("a : type\nx : a\n%data parcel : type where\n"
                      "  wrap : (a -o a) -o parcel\n  done : parcel\n%synth use : a")
    prove(source, "use = parcel_case {a} (wrap (n => n)) <f => f x, x>", "unbox")
    source.write_text("%data packet : nat -> type where\n"
                      "  send : (0 i : nat) -> (nat -o nat) -> (nat -o nat) -o packet (add i 1)\n"
                      "  none : packet 0\n%synth use : nat")
    packet = "use = packet_case {nat} {add 1 1} (send 1 (n => n) (m => m)) <i f g => f (g 4), 0>"
    prove(source, packet, "send")
    original_plan = plan.read_text()
    prove(source, packet.replace("add 1 1", "mul (add 1 1) 1"), "computed")
    assert plan.read_text() != original_plan
    prove(source, packet.replace("add 1 1", "2"), "converted")
    assert plan.read_text() != original_plan
    refute(dag.read_text().replace("num 2\n", "num 3\n"), "unequal case index", typing=True)

    # In a family without indices, permuting equal-typed constructors
    # preserves every handler type but changes which branch fires.
    signal = "%data signal : type where\n  low : signal\n  high : signal\n  idle : signal\n"
    goal = "%synth route : signal -o (signal & (signal & signal)) -o signal"
    source.write_text(signal + goal)
    original = prove(source, "route = s => signal_case {signal} s", "signal")
    changed = signal.replace("low : signal\n  high", "high : signal\n  low")
    replay_declarations(changed + goal, original, same_plan=False)

    # The installed dependent product retains each constructor's own
    # result index. Changing it invalidates the graph before projection.
    indexed = ("p : nat -> type\nz : p 0\nstep : (0 i : nat) -> p i -o p (add i 1)\n"
               "%data box : nat -> type where\n  empty : box 0\n"
               "  seal : (0 i : nat) -> p i -o box (add i 1)\n")
    goal = "%synth use : (0 n : nat) -> box n -o p n"
    source.write_text(indexed + goal)
    original = prove(source, "use = n x => box_caseDep (i b => p i) {n} x <z,step>", "case-index")
    replay_declarations(indexed + spare + goal, original, same_plan=True)
    source.write_text(indexed.replace("box (add i 1)", "box (add i 2)") + goal)
    run(checker, "--events", dag, source, reject=True)
    run(lean, "--verify-events", rows, dag, source, reject=True)
    for record in (full, short):
        run(lean, "--link-events", dag, source, plan, record, reject=True)

    # No external object assumptions. Activating chain_caseDep appends
    # projections for both unary blocks, including the unused loop.
    source.write_text("%data chain : nat -> type where\n  start : chain 0\n"
                      "  more : (0 n : nat) -> chain n -o chain (add n 1)\n"
                      "%data loop : nat -> type where\n"
                      "  again : (0 n : nat) -> loop n -o loop n\n"
                      "%synth use : (0 n : nat) -> chain n -o chain n")
    prove(source, "use = n x => chain_caseDep (i b => chain i) {n} x <start,more>",
          "projected-chain")
    # Reuse the constructor application from the declaration at the
    # call site. Both x and more n x consume x once, at different indices.
    header, *nodes = dag.read_text().splitlines()
    more = next(i for i, row in enumerate(nodes) if row.startswith("const more "))
    at_n = nodes.index(f"app {more} {nodes.index('var 1')}")
    changed = nodes.index(f"app {at_n} {nodes.index('var 0')}")
    call = max(i for i, row in enumerate(nodes) if row.startswith("app "))
    subject = int(nodes[call].split()[1])
    tag, op, x = nodes[subject].split()
    assert tag == "app" and nodes[int(x)] == "var 0"
    nodes[subject] = f"app {op} {changed}"
    refute("\n".join([header, *nodes]) + "\n", "shifted dependent subject", typing=True)

    # No opaque assumptions. The index of the first child must survive
    # a type, a motive and a natural before its hypothesis is introduced.
    source.write_text("%data tree : nat -> type where\n  leaf : tree 0\n"
                      "  fork : (0 i : nat, 1 l : tree i, 0 a : type, 0 p : nat -> type, "
                      "0 j : nat, r : tree (add j 1)) -> tree (add i j)\n"
                      "%synth use : (0 n : nat) -> tree n -o tree n")
    prove(source, "use = n x => tree_ind (i b => tree i) {n} x "
          "<leaf,i l a p j r u v => fork i u a (m => p m) j v>", "inductive-tree")

    # Index j controls only the second recursive premise. Substituting
    # i here preserves the result type and every linear footprint.
    source.write_text("p : nat -> type\nz : p 0\n"
                      "join : (0 i j : nat) -> p i -o p (add j 1) -> p i\n"
                      "%data tree : nat -> type where\n  leaf : tree 0\n"
                      "  fork : (0 i : nat, 1 l : tree i, 0 j : nat, "
                      "r : tree (add j 1)) -> tree i\n"
                      "%synth use : (0 n : nat) -> tree n -o p n")
    prove(source, "use = n x => tree_ind (i b => p i) {n} x "
          "<z,i l j r a b => join i j a b>", "inductive-children")
    header, *nodes = dag.read_text().splitlines()
    join = next(i for i, row in enumerate(nodes) if row.startswith("const join "))
    first = next(i for i, row in enumerate(nodes) if row.startswith(f"app {join} "))
    second = next(i for i, row in enumerate(nodes) if row.startswith(f"app {first} "))
    arg = nodes[first].split()[2]
    assert arg != nodes[second].split()[2]
    nodes[second] = f"app {first} {arg}"
    refute("\n".join([header, *nodes]) + "\n", "wrong induction hypothesis index", typing=True)

    # The same data-only interpretation contains a nullary token and
    # a ternary family. The child rotates all three index positions.
    source.write_text("%data token : type where\n  seed : token\n  wrap : token -o token\n"
                      "%data tri : nat -> nat -> nat -> type where\n  start : token -o tri 0 1 2\n"
                      "  turn : (0 i j k : nat) -> tri k i j -o tri i j k\n"
                      "%synth use : (0 i j k : nat) -> tri i j k -o tri i j k")
    prove(source, "use = i j k x => tri_ind (u v w b => tri u v w) {i} {j} {k} x "
          "<t => start (token_ind (s => token) t <seed,c h => wrap h>),"
          "i j k child ih => turn i j k ih>", "nested-induction")

    # The motive captures m and reverses its own arguments. Swapping
    # just the two instantiations changes the demanded fibers, with
    # exactly the same usage equations and a valid graph spine.
    source.write_text("p : nat -> nat -> nat -> type\nmark : (0 m : nat) -> p m 1 0\n"
                      "%data point : nat -> nat -> type where\n  origin : point 0 1\n"
                      "%synth use : (0 m a b : nat) -> point a b -o p m b a")
    prove(source, "use = m a b x => point_caseDep (i j s => p m j i) {a} {b} x (mark m)",
          "reverse-indices")
    header, *nodes = dag.read_text().splitlines()
    op = next(i for i, row in enumerate(nodes) if row.startswith("const point_caseDep "))
    fn = next(i for i, row in enumerate(nodes) if row.startswith(f"app {op} "))
    a, b = nodes.index("var 2"), nodes.index("var 1")
    first = nodes.index(f"app {fn} {a}")
    second = nodes.index(f"app {first} {b}")
    nodes[first], nodes[second] = f"app {fn} {b}", f"app {first} {a}"
    refute("\n".join([header, *nodes]) + "\n", "reversed case indices", typing=True)

    # The motive captures f, x and m. Each must shift under the
    # remaining family, type and natural binders. Both uses of i become k.
    source.write_text("grid : type -> nat -> type\n"
                      "assemble : (0 p q : nat -> type, 0 a : type, 0 n : nat) -> p n & q n & a\n"
                      "%synth use : (0 f : nat -> type, 0 x : type, 0 m : nat, "
                      "0 g : nat -> type, 0 b : type, 0 k : nat) -> "
                      "grid (grid (x & f k) k) m & g k & b")
    prove(source, "use = f x m => assemble (i => grid (grid (x & f i) i) m)", "capture")

    # Neither choosing f in the motive nor passing y instead of x
    # changes any resource equation. Both change the demanded fiber.
    source.write_text("pick : (0 p : nat -> type, 0 n : nat) -> p n\n"
                      "%synth use : (0 f g : nat -> type, 0 x y : nat) -> g x")
    prove(source, "use = f g x y => pick (i => g i) x", "motive")
    graph = dag.read_text()
    refute(graph.replace("\nvar 3\n", "\nvar 4\n"), "wrong motive", typing=True)
    refute(inner_argument(graph), "wrong motive argument", typing=True)

    # Change just the required grade of the step function after
    # specialization. The unchanged partial application has no free uses.
    step = ("p : nat -> type\nstep : (0 q : nat -> type) -> "
            "((0 i : nat) -> q i -o q (add i 1)) -> q 0\n"
            "%synth use : ((0 i : nat) -> p i -o p (add i 1)) -> p 0")
    source.write_text(step)
    header, *nodes = compile_term(source, "use = step (i => p i)").splitlines()
    source.write_text(step.replace("-> p 0", "-o p 0"))
    target = int(nodes[-1].split()[2])
    nodes[target] = nodes[target].replace("arrow w ", "arrow 1 ")
    refute("\n".join([header, *nodes]) + "\n", "step grade", typing=True)

    # Changing the witness k 0 to k 1 preserves every linear use.
    # Build a canonical graph for the wrong fiber by inserting the
    # new literal before the final application, retaining p 0 as goal.
    source.write_text("p : nat -> type\nk : (0 n : nat) -> p n\n%synth use : p 0")
    prove(source, "use = k 0", "fiber")
    header, *nodes = dag.read_text().splitlines()
    _, name, target, root_id = nodes.pop().split()
    app, fn, _ = nodes.pop().split()
    assert app == "app" and int(root_id) == len(nodes)
    nodes += ["num 1", f"app {fn} {root_id}", f"bind {name} {target} {int(root_id) + 1}"]
    refute("\n".join([header, *nodes]) + "\n", "wrong natural instance", typing=True)

    # Substitution under a remaining natural binder must lift x. Picking
    # y would change just one of two indices of the same predicate.
    source.write_text("p : nat -> type\nf : (0 m n : nat) -> (p m & p n) -o (p m & p n)\n"
                      "%synth use : (0 x y z : nat) -> (p x & p z) -o (p x & p z)")
    prove(source, "use = x y => f x", "nested-index")
    refute(inner_argument(dag.read_text()), "wrong bound index", typing=True)

    # Specializing cons at 0 computes the new length. The nil argument
    # and the result of cons refer to the same outer element type.
    vec = "vec : nat -> type -> type\n"
    source.write_text(vec + "nil : (0 a : type) -> vec 0 a\n"
                            "cons : (0 n : nat, 0 a : type) -> a -o vec n a -o vec (add n 1) a\n"
                            "%synth singleton : (0 a : type) -> a -o vec 1 a")
    expected = compile_term(source, "singleton = a x => cons 0 a x (nil a)")
    prove(source, run(no, "--proof", source), "singleton")
    assert dag.read_text() == expected
    source.write_text(vec + "pair : (0 t : type) -> t -o t -o vec 2 t\n"
                            "%synth rows : (0 n : nat, 0 a : type) -> "
                            "vec n a -o vec n a -o vec 2 (vec n a)")
    prove(source, "rows = n a => pair (vec n a)", "rows")

    # The substituted type mentions both outer binders. Both must move
    # under m and t, while the references to m and t stay local.
    source.write_text(vec + "f : (0 a : type, 0 m : nat, 0 t : type) -> vec m (a & t)\n"
                            "%synth use : (0 n : nat, 0 b : type, 0 m : nat, 0 t : type) -> "
                            "vec m (vec n b & t)")
    prove(source, "use = n b => f (vec n b)", "mixed")

    # Both unrestricted lookups spend nothing. Each redirect changes
    # exactly one part of the vector type, down to the element's grade.
    for other in ("box 0 (a -o b)", "vec 1 (a -o b)", "vec 0 (b -o b)", "vec 0 (a -> b)"):
        source.write_text(vec + "box : nat -> type -> type\na : type\nb : type\n"
                                f"%synth take : vec 0 (a -o b) -> {other} -> vec 0 (a -o b)")
        graph = compile_term(source, "take = x y => x")
        refute(graph.replace("\nvar 1\n", "\nvar 0\n"), other, typing=True)

    # Specializing an ordinary polymorphic arrow at nat permits both
    # partial application and a computed natural argument consuming x.
    source.write_text("p : nat -> type\nid : (0 t : type) -> t -o t\n"
                      "g : (0 n : nat) -> p n -o nat\n"
                      "%synth use : (0 n : nat) -> (nat -o nat) & (p n -o nat)")
    prove(source, "use = n => <id nat, x => id nat (g n x)>", "natural")

    # The two occurrences inside the erased expression only determine
    # the result type. The last argument spends n exactly once.
    source.write_text("p : nat -> type\nf : (0 i : nat, 1 j : nat) -> p i\n"
                      "%synth use : (1 n : nat) -> p (add n n)")
    prove(source, "use = n => f (add n n) n", "erased-index")

    # A single live narg contributes distinct arithmetic cells for each
    # original subexpression, even when the operand order is reversed.
    source.write_text("p : nat -> type\nq : nat -> type\n"
                      "seal : (1 k : nat) -> p k -o q k\n"
                      "%synth use : (1 i j : nat, 1 x : p (add (mul j 2) i)) -> q (add (mul j 2) i)")
    prove(source, "use = i j x => seal (add (mul j 2) i) x", "live-index")

    # An erased application spends no resource, even when n is linear.
    # Two linear applications spend it twice. Both violate exact use.
    for params, body in [("(0 i : nat)", "k n"), ("(1 i j : nat)", "k n n")]:
        raw = f"p : nat -> type\nk : {params} -> p i\n%synth use : (n : nat) -> p n"
        source.write_text(raw)
        graph = compile_term(source, f"use = n => {body}")
        source.write_text(raw.replace("(n :", "(1 n :"))
        refute(graph.replace("\npi w ", "\npi 1 "), body)

    # Two proofs with the same empty usage flow bind different public code.
    source.write_text("a : type\n%synth take : a -> a -> a")
    prove(source, "take = x y => x", "outer")
    compile_term(source, "take = x y => y")
    assert run(lean, "--event-plan", dag, source) != plan.read_text()
    run(lean, "--link-events", dag, source, plan, short, reject=True)
    source.write_text("a : type\n%synth take : a -> a -o a")
    run(lean, "--event-plan", dag, source, reject=True)

    # One shared variable may occur on both additive branches.
    source.write_text("a : type\n%synth both : a -o a & a")
    prove(source, "both = x => <x,x>", "shared")

    # A shared variable occurrence must read its own lexical environment.
    source.write_text("a : type\nb : type\n%synth ids : (a -o a) & (b -o b)")
    prove(source, "ids = <x => x, y => y>", "scoped")

    # Instantiating an outer parameter below a second quantifier must
    # preserve its identity. Choosing y gives a different result type
    # with exactly the same uses and all binders still in scope.
    source.write_text("pick : (0 a b : type) -> (a & b) -o (a & b)\n"
                      "%synth use : (0 x y z : type) -> (x & z) -o (x & z)")
    prove(source, "use = x y => pick x", "substitution")
    refute(inner_argument(dag.read_text()), "wrong type argument", typing=True)

    # Instantiating at a quantified type and then specializing the
    # resulting local function both preserve the captured linear inputs.
    source.write_text("id : (0 t : type) -> t -o t\n"
                      "%synth use : (0 a : type) -> ((0 b : type) -> a -o a) -o a -o a")
    prove(source, "use = a f x => id ((0 b : type) -> a -o a) f a x", "higher")
    source.write_text("%synth use : (0 a : type, 1 x : a, 0 b : type, 1 f : a -o b) -> b")
    prove(source, "use = a x b f => f x", "weaken")

    # Erasure gives the same term and the same type. The public graph
    # also binds the erased argument of the constant family.
    source.write_text("k : (0 a : type) -> nat\n%synth use : (0 t u : type) -> nat")
    prove(source, "use = t u => k t", "phantom")
    compile_term(source, "use = t u => k u")
    run(lean, "--link-events", dag, source, plan, short, reject=True)

    # Equal-typed global handlers can have identical numeric event addresses.
    # The public plan must still bind the order in this particular graph.
    source.write_text("a : type\nb : type\nf : a -o b\ng : a -o b\n%synth use : a + a -o b")
    prove(source, "use = s => cases s f g", "arms")
    compile_term(source, "use = s => cases s g f")
    run(lean, "--link-events", dag, source, plan, short, reject=True)
    source.write_text("a : type\nb : type\n%synth use : a + b -o b + a")
    prove(source, "use = s => cases s (u => inr u) (v => inl v)", "injections")
    # Swap the two tags without disturbing sharing, scope or resource use.
    wrong = dag.read_text().replace("inl ", "tmp ").replace("inr ", "inl ").replace("tmp ", "inr ")
    refute(wrong, "case payload", typing=True)

    # Strengthen one binder. The right arm alone drops the capture, or
    # both handlers agree but consume the subject itself a second time.
    for label, decls, args, body in [
        ("missing capture", "f : a -o a -o b\ng : a -o b", "(x : a, 1 s : a + a)",
         "x s => cases s (u => f x u) g"),
        ("reused subject", "k : a + a -o a -o b", "(s : a + a)",
         "s => cases s (x => k s x) (y => k s y)"),
    ]:
        raw = f"a : type\nb : type\n{decls}\n%synth use : {args} -> b"
        source.write_text(raw)
        graph = compile_term(source, f"use = {body}")
        source.write_text(raw.replace("(", "(1 ", 1))
        refute(graph.replace("\npi w ", "\npi 1 "), label)

    # Each redirect preserves closed, empty use. The declared and required
    # types differ in an atom, an arrow grade or a binary constructor.
    for label, target, body in [
        ("atom", "a -> b -> a", "x"),
        ("grade", "(a -> a) -> (a -o a) -> (a -> a)", "x"),
        ("constructor", "(a & a) -> (a -> a) -> a & a", "x"),
        ("sum", "(a + b) -> (b + b) -> a + b", "x"),
        ("projection", "(a & b) -> (b & b) -> a", "fst x"),
        ("shared", "a -> b -> a & a", "<x,x>"),
    ]:
        source.write_text(f"a : type\nb : type\n%synth take : {target}")
        graph = compile_term(source, f"take = x y => {body}")
        assert graph.count("\nvar 1\n") == 1
        refute(graph.replace("\nvar 1\n", "\nvar 0\n"), label, typing=True)

    # Re-use an unrestricted typing skeleton with linear binders. These
    # graphs still have simple types, so the arithmetic must exclude them.
    for label, result, body in [
        ("carry", "a", "k y y y"),  # 1+1+1 and 2+1 give equal weights but unequal counts.
        ("branches", "a & a", "<x,y>"),
        ("capture", "a", "g (k x y c)"),
    ]:
        raw = ("a : type\nc : a\nk : a -o a -o a -o a\ng : a -> a\n"
               f"%synth use : (x : a, y : a) -> {result}")
        source.write_text(raw)
        graph = compile_term(source, f"use = x y => {body}")
        source.write_text(raw.replace("(x : a, y : a)", "(1 x : a, 1 y : a)"))
        refute(graph.replace("\npi w ", "\npi 1 "), label)

    # The outermost linear variable needs more than a machine word.
    n = 65
    ty = "a -o " * n + "a"
    names = " ".join(f"x{i}" for i in range(n))
    source.write_text(f"a : type\ncollect : {ty}\n%synth deep : {ty}")
    prove(source, f"deep = {names} => collect {names}", "wide")

print("LF event proofs: full and compact openings, scoped typing, carry and grade rejection")
