"""The source fixes a typing problem. Each opening chooses a quantitative derivation."""
from itertools import accumulate, permutations, product
from math import comb, lcm
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/spine.py NO NO_CHECK NO_LEAN NO_REPLAY")
no, check, lean, replay = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, reject=False, reason=None):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True, timeout=30)
    status = 2 if tool == check else 1
    assert p.returncode == (status if reject else 0), (args, p.stdout[:150], p.stderr[:300])
    if reject:
        assert not p.stdout and p.stderr, args
    if reason is not None:
        assert reason in p.stderr, (args, p.stderr[:300])
    return p.stdout


def compile_term(text, query="use"):
    term.write_text(f"{query} = {text}")
    graph = run(check, "--compile-proof", term, source)
    term.unlink()
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source)
    return graph


def plan_for(goal):
    source.write_text(goal)
    plan.write_text(run(lean, "--spine-plan", source))


def reject_graph(graph):
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source, reject=True)
    run(lean, "--spine-values", dag, source, reject=True)


def swap_vars(graph, i, j):
    swap = {f"var {i}": f"var {j}", f"var {j}": f"var {i}"}
    return "\n".join(swap.get(row, row) for row in graph.split("\n"))


def swap_arguments(graph, i, j):
    # Redirect the two applications only. Their variable nodes may
    # also occur in the declaration or in the public goal.
    magic, *lines = graph.splitlines()
    nodes = [row.split() for row in lines]
    pos = int(nodes[-1][-1])
    while nodes[pos][0] == "lam":
        pos = int(nodes[pos][1])
    apps = []
    while nodes[pos][0] == "app":
        apps.append(nodes[pos])
        pos = int(nodes[pos][1])
    apps.reverse()
    apps[i][2], apps[j][2] = apps[j][2], apps[i][2]
    return magic + "\n" + "".join(" ".join(node) + "\n" for node in nodes)


def record(labels, *arms, compact=False):
    # In these examples the locals and demands have the same type order.
    # Derive the record from the chosen weights, independently of the plan.
    words = []
    cap = 1 << (len(labels) - 1) if labels else 0
    for weights in arms:
        for z in weights:
            words.extend([z, cap // z])
        if compact:
            continue
        for label in dict.fromkeys(reversed(labels)):
            group = [z for t, z in zip(labels, weights, strict=True) if t == label]
            words.extend(list(accumulate(group))[1:-1])
    return ("$boundary " if compact else "$values ") + " ".join(map(str, words)) + "\n"


def cells_and_rows(values):
    inputs = iter(map(int, values.split()[1:]))
    rows = [line.split() for line in plan.read_text().splitlines()]
    slots = [row for row in rows if row[0] in ("v", "k")]
    cells = [next(inputs) if row[0] == "v" else int(row[1]) for row in slots]
    return cells, slots, rows


def rank_layout(values):
    # Identify reads by their defining gates, independent of wire order.
    cells, slots, rows = cells_and_rows(values)
    add = [tuple(map(int, args)) for op, *args in rows if op == "add"]
    mul = [tuple(map(int, args)) for op, *args in rows if op == "mul"]
    factors = [(x, y, k) for x, y, k in mul if slots[k][0] == "k"]

    # In these examples the only unused wires are the encoded source.
    used = {int(i) for op, *args in rows if op in ("add", "mul", "eq") for i in args}
    text = source.read_bytes()
    source_words = [int.from_bytes(b"\x01" + text[i:i+31], "big") for i in range(0, len(text), 31)]
    assert [v for i, v in enumerate(cells) if i not in used] == source_words

    def change(updates):
        private = (updates.get(i, cells[i]) for i, row in enumerate(slots) if row[0] == "v")
        return "$values " + " ".join(map(str, private)) + "\n"

    return cells, add, mul, factors, change


def refute(candidate, failures=None):
    # Check the *reason* for rejection by removing only false equations.
    full.write_text(candidate)
    run(lean, "--link-spine", source, plan, full, reject=True)
    run(replay, "--boundary", plan, full, reject=True)
    cells, _, rows = cells_and_rows(candidate)
    bad, kept = [], []
    holds = {"eq": lambda x, y: x == y, "mul": lambda x, y, z: x * y == z,
             "add": lambda x, y, z: x + y == z}
    for op, *args in rows:
        if op in holds and not holds[op](*(cells[int(i)] for i in args)):
            bad.append(op)
        else:
            kept.append(" ".join([op, *args]))
    assert bad and (failures is None or sorted(bad) == sorted(failures)), bad
    weakened.write_text("\n".join(kept) + "\n")
    run(replay, "--boundary", weakened, full)
    run(lean, "--link-spine", source, weakened, full, reject=True)


def encode(body, query="use"):
    graph = compile_term(body, query)
    values = run(lean, "--spine-values", dag, source)
    dag.unlink()
    full.write_text(values)
    assert run(lean, "--link-spine", source, plan, full).strip() == "accept spine link"
    return graph, values


def readback(values=None, *, relative=False, expected_graph=None, opaque=False):
    # Compile exactly what Lean printed, including the goal name.
    # Verify the resulting graph and recover the complete assignment.
    if values is None:
        values = run(lean, "--spine-values", source)
        arguments = [()]
    else:
        record, compact = root / "input", root / "compact"
        record.write_text(values)
        compact.write_text(run(replay, "--boundary", plan, record))
        arguments = [(record,), (compact,)]
    rebuilt = root / "readback.graph"
    texts = []
    for args in arguments:
        text = run(lean, "--spine-proof", *args, source)
        term.write_text(text)
        rebuilt.write_text(run(check, "--compile-proof", term, source))
        term.unlink()
        if expected_graph is not None:
            assert rebuilt.read_text() == expected_graph
        run(check, "--verify-proof", rebuilt, source)
        run(lean, "--verify-relative" if relative else "--verify-closed", source, rebuilt, reject=opaque)
        assert run(lean, "--spine-values", rebuilt, source) == values
        if args:
            run(lean, "--link-spine", source, plan, *args, rebuilt)
        texts.append(text)
    assert len(set(texts)) == 1
    return texts[0]


def distinguish_callers(*bodies, query="use"):
    # All callers share a plan. Each record must identify exactly its
    # own graph, including the syntax of erased family arguments.
    calls = [encode(body, query) for body in bodies]
    for i, (graph, row) in enumerate(calls):
        readback(row, relative=True)
        dag.write_text(graph)
        run(lean, "--verify-relative", source, dag)
        for j, (_, values) in enumerate(calls):
            full.write_text(values)
            run(lean, "--link-spine", source, plan, full, dag, reject=i != j)


def outside_plan(body, *admitted):
    # This is a valid LF proof. Neither projection nor substitution
    # of a record from the current plan can give it a link.
    compile_term(body)
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)
    for row in admitted:
        full.write_text(row)
        run(lean, "--link-spine", source, plan, full, dag, reject=True)


def boundary(body):
    encode(body)
    return run(replay, "--boundary", plan, full).split()


def splice_reads(x, y):
    # Two symmetric reads change the same number of fields. Keep the
    # first read from x and the second from y, including their witnesses.
    changed = [i for i, (a, b) in enumerate(zip(x, y, strict=True)) if a != b]
    assert changed and len(changed) % 2 == 0
    cut = changed[len(changed) // 2]
    return x[:cut] + y[cut:]


def prove(name, body, query="use"):
    graph, _ = encode(body, query)
    nonce, proof, short = (root / (name + ext) for ext in (".nonce", ".proof", ".open"))
    short.write_text(run(replay, "--boundary", plan, full))
    pin = run(replay, "--commit", plan, short, nonce).strip()
    claim = run(replay, "--prove-fri", pin, plan, full, nonce, proof).strip()
    dag.write_text(graph)
    for opening in (full, short):
        run(replay, "--verify-projection", pin, plan, opening, nonce, claim, proof)
        assert run(lean, "--link-spine", source, plan, opening, dag).strip() == "accept spine link"
    dag.unlink()
    assert run(lean, "--link-spine", source, plan, short).strip() == "accept spine link"
    return graph, short, (pin, nonce, claim, proof)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, term, dag, plan, weakened, full = (
        root / path for path in ("goal.no", "term", "graph", "plan", "weakened", "values"))
    # A body can refer to two earlier synthesized names, or spell
    # out their definitions. Conversion cannot merge these callers.
    pipeline = ("a : type\nx : a\ny : a\np : a -> type\nq : a -> type\n"
                "px : p x\npy : p y\nmx : p x -o q x\nmy : p y -o q y\n"
                "%synth item : a\n%synth token : p item\n"
                "%synth lift : p item -o q item\n%synth done : q item\n")
    plan_for(pipeline)
    readback(relative=True)
    variants = []
    for name, f, result in (("x", "mx", "mx px"), ("x", "mx", "lift token"),
                            ("x", "mx", "mx token"), ("x", "mx", "lift px"),
                            ("y", "my", "lift token"), ("y", "u => my u", "lift token")):
        term.write_text(f"item = {name}\ntoken = p{name}\nlift = {f}\ndone = {result}\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        row = run(lean, "--spine-values", dag, source)
        readback(row, relative=True, expected_graph=graph)
        variants.append((graph, row))
    assert len({row for _, row in variants}) == len(variants)
    for graph, row in variants:
        dag.write_text(graph)
        for other, values in variants:
            full.write_text(values)
            run(lean, "--link-spine", source, plan, full, dag, reject=other != graph)
    source.write_text(pipeline.replace("%synth item", "unused : p px\n%synth item"))
    run(lean, "--spine-plan", source, reject=True)
    full.write_text(row)
    source.write_text(pipeline.replace("%synth item", "spare : a\n%synth item"))
    run(lean, "--spine-values", dag, source)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # An index can name a chain of selected definitions. At the last
    # goal the two names agree. Keep the exact preceding bodies.
    plan_for("a : type\nx : a\ny : a\np : a -> type\npy : p y\n"
             "%synth start : a\n%synth middle : a\n%synth last : a\n"
             "%synth saved : p start\n%synth final : p last\n")
    term.write_text("start = y\nmiddle = start\nlast = middle\nsaved = py\nfinal = saved\n")
    graph = run(check, "--compile-proof", term, source)
    dag.write_text(graph)
    readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)

    # Both operands refer to one chosen name. Rigid application heads
    # must agree. A proof demanding two different bodies cannot be used.
    index = ("a : type\nx : a\ny : a\np : a -> type\n"
             "join : a -> a -> a\nalt : a -> a -> a\n")
    ask = "%synth pick : a\n%query p (join pick pick)\n"
    plan_for(index + "left : p (join x x)\nright : p (join y y)\n" + ask)
    readback(relative=True)
    for pick, proof in (("x", "left"), ("y", "right")):
        term.write_text(f"pick = {pick}\n%check {proof} : (p (join pick pick))\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)
    plan_for(index + "mixed : p (join x y)\n" + ask)
    run(lean, "--spine-values", source, reject=True)
    source.write_text(index + "other : p (alt x x)\n" + ask)
    run(lean, "--spine-plan", source, reject=True)

    # Rigid numerals keep their exact value. Captures are local to
    # each query and repeated occurrences must agree.
    maximum = (1 << 256) - 1
    literals = ("p : nat -> nat -> type\ndiff : p 0 7\nzero : p 0 0\n"
                f"high : p {maximum} {maximum}\n")
    plan_for(literals + "%query p X X\n%query p 0 X\n")
    readback(relative=True)
    for name, value in (("zero", 0), ("high", maximum)):
        term.write_text(f"%check {name} : p {value} {value}\n%check diff : p 0 7\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)
    source.write_text(literals + "%query p 1 7\n")
    run(lean, "--spine-plan", source, reject=True)
    source.write_text("x : nat\np : nat -> type\npx : p x\n%query p 0\n")
    run(lean, "--spine-plan", source, reject=True)

    # An identical last numeral must not hide the earlier index.
    plan_for("a : type\nx : a\ny : a\nr : a -> nat -> type\n"
             "x1 : r x 1\ny2 : r y 2\n%synth pick : a\n%query r pick 2\n")
    assert readback(relative=True).splitlines()[0] == "pick = y"
    plan_for("p : nat -> type\nv : p 7\n%synth value : p 7\n%query p 7\n")
    readback(relative=True)
    for domain in ("nat", "p 3"):
        plan_for("a : type\nx : a\np : nat -> type\nq : a -> type\n"
                 f"px : {domain}\ncall : {domain} -o q x\n%query q _\n")
        term.write_text("%check (call px) : q x\n")
        graph = run(check, "--compile-proof", term, source)
        readback(relative=True, expected_graph=graph)

    # A generated application can return a literal-indexed result.
    # Repetition rules out a different second numeral, even though a
    # fresh second capture can select that very same application.
    numbered = ("p : nat -> type\nq : nat -> nat -> type\none : p 1\n"
                "mixed : p 1 -o q 1 2\n")
    source.write_text(numbered + "%query q X X\n")
    run(lean, "--spine-plan", source, reject=True)
    plan_for(numbered + "same : p 1 -o q 1 1\n%query q X X\n%query q 1 X\n")
    for proof, value in (("same", 1), ("mixed", 2)):
        term.write_text("%check (same one) : q 1 1\n"
                        f"%check ({proof} one) : q 1 {value}\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)

    # An opaque natural keeps its name at both ends of a call.
    named = ("n : nat\nm : nat\np : nat -> type\nq : nat -> nat -> type\n"
             "one : p n\nsend : p n -o q n n\n")
    for query in ("n n", "X Y", "X X"):
        plan_for(named + f"%query q {query}\n")
        graph = run(no, "--proof-graph", source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)
    for different in ("m n", "1 n"):
        source.write_text(named.replace("q n n", f"q {different}") + "%query q X X\n")
        run(lean, "--spine-values", source, reject=True)

    # A selected natural can match an opaque name. The nominal and
    # literal fields remain distinct from that repeated capture.
    mixed_named = ("tag : type\nkey : tag\nm : nat\nn : nat\np : nat -> type\n"
                   "q : tag -> nat -> nat -> nat -> type\none : p n\n%synth pick : nat\n"
                   "send : p n -o q key pick n 1\n")
    plan_for(mixed_named + "%query q T N N 1\n")
    assert readback(relative=True).splitlines()[0] == "pick = n"
    for value in ("n", "pick"):
        term.write_text(f"pick = n\n%check (send one) : q key pick {value} 1\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)
    for unlike in ("N N N 1", "T N N N"):
        source.write_text(mixed_named + f"%query q {unlike}\n")
        run(lean, "--spine-values", source, reject=True)

    # The rigid middle numeral leaves the earlier name constraint intact.
    mixed = ("a : type\nx : a\ny : a\nr : a -> nat -> a -> type\n"
             "%synth pick : a\nfact : r pick 7 x\n")
    plan_for(mixed + "%query r X 7 X\n")
    assert readback(relative=True).splitlines()[0] == "pick = x"
    source.write_text(mixed + "%query r X X X\n")
    run(lean, "--spine-plan", source, reject=True)

    # X belongs to one query. Nested captures use the actual declared
    # operand. Two underscores in the same goal have independent slots.
    facts = ("a : type\nx : a\ny : a\nf : a -> a\np : a -> type\n"
             "pair : a -> a -> type\nstep : p (f x)\nyx : pair y x\n")
    plan_for(facts + "%query p (f X)\n%query pair X _\n%query pair _ _\n")
    readback(relative=True)
    source.write_text(facts + "%query pair X X\n")
    run(lean, "--spine-proof", source, reject=True)

    # The first capture of X can be a binding that must later agree
    # with y. Its two written forms keep distinct goals for one proof.
    plan_for("a : type\nx : a\ny : a\np : a -> a -> a -> a -> a -> type\n"
             "%synth pick : a\nfact : p pick x y y y\n%query p X _ X _ X\n")
    ordinary = run(no, "--proof-graph", source)
    answers = []
    for actual in ("pick x y y y", "pick x pick y pick"):
        term.write_text(f"pick = y\n%check fact : (p {actual})\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        words = run(lean, "--spine-values", dag, source)
        readback(words, relative=True, expected_graph=graph)
        answers.append((graph, words))
    assert ordinary in {g for g, _ in answers}
    for graph, words in answers:
        dag.write_text(graph)
        for other, values in answers:
            full.write_text(values)
            run(lean, "--link-spine", source, plan, full, dag, reject=other != graph)

    # Conversion does not transfer a record to another submitted
    # check, even if that check is valid in the very same signature.
    plan_for(facts + "both : pair x x\n%synth pick : a\n%query pair X X\n")
    term.write_text("pick = x\n%check both : pair x x\n")
    dag.write_text(run(check, "--compile-proof", term, source))
    full.write_text(run(lean, "--spine-values", dag, source))
    term.write_text("pick = x\n%check both : pair pick x\n")
    dag.write_text(run(check, "--compile-proof", term, source))
    run(lean, "--verify-relative", source, dag)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # The application supplies the captured result index. Its argument
    # can name an earlier binding, whose index must agree in this tuple.
    sends = ("a : type\nx : a\ny : a\np : a -> type\nq : a -> type\n"
             "px : p x\npy : p y\nmx : p x -o q x\nmy : p y -o q y\n")
    plan_for(sends + "%query q X\n")
    readback(relative=True)
    plan_for(sends + "qx : q x\n%synth pick : a\n%synth ticket : p pick\n%query q X\n")
    for pick, proof, result in (("x", "qx", "x"), ("x", "(mx ticket)", "x"),
                                ("x", "(my py)", "y"), ("y", "(my ticket)", "y")):
        term.write_text(f"pick = {pick}\nticket = p{pick}\n%check {proof} : (q {result})\n")
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)

    # Each lexical argument instantiates the next domain. The same
    # rule supports ground results, open answers and partial products.
    send = ("a : type\nx : a\ny : a\np : a -> type\nq : a -> type\n"
            "px : p x\npy : p y\nsend : (0 k : a) -> p k -o q k\n")
    for goals, proofs in [
        ("%query q X\n", ("%check (send x px) : (q x)", "%check (send y py) : (q y)")),
        ("%query q y\n", ("%check (send y py) : (q y)",)),
        ("%synth run : p x -o q x\n%synth use : q y\n", ("run = send x\nuse = send y py",)),
        ("%synth pick : a\n%synth t : p pick\n%query q X\n",
         ("pick = y\nt = py\n%check (send pick t) : (q pick)",)),
    ]:
        plan_for(send + goals)
        readback(relative=True)
        for proof in proofs:
            term.write_text(proof + "\n")
            graph = run(check, "--compile-proof", term, source)
            dag.write_text(graph)
            readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)
    # The hidden binder still consumes its actual named operand.
    plan_for(send.replace("(0 k : a)", "{0 k : a}") + "%query q X\n")
    term.write_text("%check (send {x} px) : (q x)\n")
    graph = run(check, "--compile-proof", term, source)
    dag.write_text(graph)
    shown = readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)
    assert "{x}" in shown
    source.write_text(send.replace("py : p y\n", "") + "%query q y\n")
    run(lean, "--spine-proof", source, reject=True)

    # Filling an empty site takes priority over a competing optional
    # product. Keep all four proofs of the small independent query.
    choices = ("a : type\nb : type\nbx : b\nby : b\np : a -> type\nq : a -> type\ns : b -> type\n" +
               "".join(f"x{i} : a\n" for i in range(48)) +
               "px : p x0\nsend : (0 i : a) -> p i -o q i\nlarge : a -> a -> q x0\n"
               "small : b -> b -> s bx\n")
    for order in ((0, 1), (1, 0)):
        queries = ("%query s _\n", "%query q X\n")
        plan_for(choices + "".join(queries[i] for i in order))
        variants = set()
        for i, j in product(("bx", "by"), repeat=2):
            lines = (f"%check (small {i} {j}) : (s bx)\n", "%check (send x0 px) : (q x0)\n")
            term.write_text("".join(lines[k] for k in order))
            dag.write_text(run(check, "--compile-proof", term, source))
            words = run(lean, "--spine-values", dag, source)
            assert words not in variants
            variants.add(words)
            full.write_text(words)
            run(lean, "--link-spine", source, plan, full, dag)

    # Two independent arguments give more callers than would fit as
    # individual choices. Vary each one with the other held fixed.
    def packets(n):
        return ("tag : type\nred : tag\nblue : tag\nstamp : tag -> type\n"
                "seal : tag -> type\npacket : tag -> type\n"
                "send : (0 t : tag) -> stamp t -o seal t -o packet t\n" +
                "".join(f"s{i} : stamp red\nk{i} : seal red\n" for i in range(n)))

    def selected_graph(text):
        term.write_text(text)
        graph = run(check, "--compile-proof", term, source)
        dag.write_text(graph)
        row = run(lean, "--spine-values", dag, source)
        return graph, row

    def check_openings(choices):
        assert len(set(row for _, row in choices)) == len(choices)
        for graph, own in choices:
            dag.write_text(graph)
            for _, row in choices:
                full.write_text(row)
                run(lean, "--link-spine", source, plan, full, dag, reject=row != own)

    # Each position before item may stand for y. A candidate that
    # actually picks it must also pay for the path to y.
    family = ("a : type\nx : a\ny : a\np : a -> type\npx : p x\npy : p y\n"
              "%synth first : a\n%synth middle : a\n%synth item : a\n"
              "r : (0 i : a) -> p i -> type\nfx : r x px\nfy : r y py\n")
    query = "%query r item py\n"
    for assertion in ("", "%check py : p first\n"):
        plan_for(family + assertion + query)
        choices = [selected_graph(f"first = y\nmiddle = {middle}\nitem = {item}\n"
                                  "%check fy : (r item py)\n")
                   for middle, item in (("x", "y"), ("x", "first"),
                                        ("y", "middle"), ("first", "middle"))]
        check_openings(choices)
        for graph, row in choices:
            readback(row, relative=True, expected_graph=graph)
    source.write_text(family + query + "%query r item px\n")
    run(lean, "--spine-values", source, reject=True)

    # A broad alias menu can exceed capacity. The smaller plan must
    # still represent direct choices and unrelated earlier aliases.
    prefix = "".join(f"%synth earlier{i} : a\n" for i in range(24))
    plan_for(family.replace("%synth first : a\n", prefix) + query)
    earlier = "earlier0 = x\n" + "".join(
        f"earlier{i+1} = earlier{i}\n" for i in range(23))
    graph, row = selected_graph(earlier + "middle = earlier23\nitem = y\n%check fy : (r item py)\n")
    readback(row, relative=True, expected_graph=graph)

    # Many declarations, but only one possible input per arrow.
    # Check all heads across bindings, ground queries and an open query.
    plan_for("a : type\nx : a\nb : type\nunused : type\np : a -> type\ninput : b\n" +
             "".join(f"noise{i} : unused\n" for i in range(512)) +
             "".join(f"arrow{i} : b -> p x\n" for i in range(32)) +
             "".join(f"%synth goal{i} : p x\n" for i in range(16)) +
             "%query p x\n" * 16 + "%query p X\n")
    graph, row = selected_graph(
        "".join(f"goal{i} = arrow{i} input\n" for i in range(16)) +
        "".join(f"%check (arrow{i} input) : (p x)\n" for i in range(16, 32)) +
        "%check (arrow0 input) : (p x)\n")
    readback(row, relative=True, expected_graph=graph)

    # A name whose type depends on n sits between two exact matches.
    # Only the query can also use the trailing declaration.
    plan_for("a : type\nx : a\np : a -> type\npx : p x\ngoal : type\nsend : p x -o goal\n"
             "%synth n : a\n%synth earlier : p n\n%synth same : p x\n"
             "%synth step : goal\nlater : p x\n%query goal\n")
    choices = []
    for arg in ("px", "earlier", "same"):
        graph, row = selected_graph("n = x\nearlier = px\nsame = px\n"
                                    f"step = send {arg}\n%check (send later) : goal\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # The hidden type fixes the domain of the callback. The later
    # premise and the linear parameter must both agree with that type.
    types = "u : type\nv : type\ntoken : type\ntag : type -> type\n"
    lift = "lift : {0 a : type}. (a -o v) -> tag a -> token\n"
    for tags in ("ku : tag u\nkv : tag v\n", "kv : tag v\nku : tag u\n"):
        plan_for(types + lift + tags + "%query token\n")
        graph, row = selected_graph("%check (lift {v} (x => x) kv) : token\n")
        readback(row, relative=True, expected_graph=graph)
        readback(relative=True)

    # A constant body would discard the only linear input. A function
    # declared after a binding can supply a query but not that binding.
    for rest in ("default : v\n%query token\n",
                 "%synth picked : token\nlate : u -o v\n%query token\n"):
        source.write_text(types + "apply : (u -o v) -> token\n" + rest)
        run(lean, "--spine-values", source, reject=True)

    # The two heads ask for the same function type. Only the erased
    # argument permits the unused linear input in the callback.
    plan_for(types + "default : v\napply : (u -o v) -> token\n"
             "erase : (0 cb : u -o v) -> token\n%synth picked : token\n%query token\n")
    graph, row = selected_graph("picked = erase (x => default)\n%check picked : token\n")
    readback(row, relative=True, expected_graph=graph)

    # Distinguish the supplied name from its expansion and keep the
    # independent argument choices on both sides of the callback.
    plan_for(types + "a : type\nb : type\nf : u -o u\ng : u -o u\n" +
             "".join(f"x{i} : a\ny{i} : b\n" for i in range(96)) +
             "apply : a -> (u -o u) -> b -> token\n%query token\n")
    choices = []
    for body in ("f", "g", "(x => x)", "(x => f x)", "(x => g x)"):
        graph, row = selected_graph(f"%check (apply x95 {body} y95) : token\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    nested = ("u : type\ntoken : type\nwin : type\nlift : (u -o u) -> token\n")
    # The decision and the nested application are both needed, even
    # when these declarations follow an unrelated earlier binding.
    plan_for("flag : type\nyes : flag\n%synth permit : flag\n" + nested +
             "join : lt 1 2 -> token -> win\n%query win\n")
    graph, row = selected_graph("permit = yes\n%check (join decide (lift (x => x))) : win\n")
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True)

    # A named assumption and a checked decision are different proofs.
    # A false comparison can only use the supplied assumption here.
    plan_for(nested + "fact : lt 1 2\njoin : lt 1 2 -> token -> win\n%query win\n")
    choices = []
    for evidence in ("fact", "decide"):
        graph, row = selected_graph(f"%check (join {evidence} (lift (x => x))) : win\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    false_goal = "join : lt 2 1 -> token -> win\n%query win\n"
    plan_for(nested + "assumed : lt 2 1\n" + false_goal)
    graph, row = selected_graph("%check (join assumed (lift (x => x))) : win\n")
    readback(row, relative=True, expected_graph=graph)
    source.write_text(nested + false_goal)
    run(lean, "--spine-values", source, reject=True)

    # The erased callback separates the natural binder from its guard.
    # Recover all six graphs, including zero without any numeric fact.
    bounded = ("u : type\nx : u\ntoken : nat -> type\n"
               "lift : {0 j : nat}, {0 f : u -o u}. lt j 3 -> token j\n")
    bounded_query = "%query token N\n"

    def bounded_call(i, body, evidence="decide"):
        return f"%check (lift {{{i}}} {{z => {body}}} {evidence}) : (token {i})\n"

    plan_for(bounded + bounded_query)
    choices = []
    for i, body in product(range(3), ("z", "x")):
        graph, row = selected_graph(bounded_call(i, body))
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    readback(relative=True)

    # The tightest bounds leave two values even near the literal limit.
    # A wide, unfunded range must not displace an earlier ground choice.
    hi = 2**256 - 1
    narrow = f"lt j {hi} -> lt {hi - 3} j"
    plan_for(bounded.replace("lt j 3", narrow) + bounded_query)
    for i in (hi - 2, hi - 1):
        graph, row = selected_graph(bounded_call(i, "z", "decide decide"))
        readback(row, relative=True, expected_graph=graph)
    plan_for(bounded.replace("lt j 3", f"lt j {hi}") +
             "p : nat -> type\nknown : p 2\ndirect : token 9\n" + bounded_query)
    graph, row = selected_graph(bounded_call(2, "z"))
    readback(row, relative=True, expected_graph=graph)
    graph, row = selected_graph("%check direct : (token 9)\n")
    readback(row, relative=True, expected_graph=graph)

    # No finite proposals follow from a disequality or a guard on
    # the wrong binder. The guard also cannot feed another declaration.
    for unsupported in (
        bounded.replace("lt j 3", "ne j 3") + bounded_query,
        "r : nat -> type\nuse : {0 i : nat}, {0 j : nat}. lt j 2 -> r i\n%query r I\n",
        bounded + "s : nat -> type\nother : {0 k : nat}. s k\n%query s K\n",
    ):
        source.write_text(unsupported)
        run(lean, "--spine-plan", source, reject=True)

    # Literal operands and callbacks can accompany a named comparison
    # proof. A hypothesis can even prove a guard outside the new range.
    plan_for(bounded + "p : nat -> type\none : p 1\neight : p 8\n"
             "low : lt 1 3\nassumed : lt 8 3\ni : nat\nnamed : lt i 3\n" + bounded_query)
    choices = []
    for i, body, proof in ((0, "z", "decide"), (1, "x", "decide"),
                           (1, "x", "low"), ("i", "x", "named"),
                           (8, "x", "assumed"), (8, "z", "assumed")):
        graph, row = selected_graph(bounded_call(i, body, proof))
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    for evidence in ("low", "decide"):
        term.write_text(bounded_call(8, "z", evidence))
        run(check, "--compile-proof", term, source, reject=True)

    # The two direct comparisons propose exactly one new numeral.
    # Keep both independent proofs and the concrete original query heads.
    natural = "%synth n : nat\n"
    plan_for(natural + "%query lt 36 n\n%query lt n 38\n")
    graph, row = selected_graph(
        "n = 37\n%check decide : lt 36 n\n%check decide : lt n 38\n")
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True, expected_graph=graph)

    # Each slot can use its own values. The later one can also name
    # the earlier binding. Keep all six caller identities.
    plan_for(natural + "%synth m : nat\n%query lt n 2\n%query lt m 2\n")
    choices = []
    for i, j in product((0, 1), (0, 1, "n")):
        graph, row = selected_graph(
            f"n = {i}\nm = {j}\n%check decide : lt n 2\n%check decide : lt m 2\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # A public upper bound travels backwards through declared Nat slots.
    # Binding and query order can both differ from the inequality order.
    xy = "%synth x : nat\n%synth y : nat\n"
    yx = "%synth y : nat\n%synth x : nat\n"
    edge = "%query lt x y\n%query lt y 2\n"
    pair = "%check decide : lt x y\n%check decide : lt y 2\n"
    plan_for(xy + edge)
    graph, row = selected_graph("x = 0\ny = 1\n" + pair)
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True, expected_graph=graph)

    # The wide direct interval alone cannot fill both rows. The two
    # strict transfers leave one pair. Also keep an old alias whose
    # false comparisons have named proofs.
    narrow = "%query lt y 256\n%query lt x y\n%query lt 253 x\n"
    proofs = "%check decide : lt y 256\n%check decide : lt x y\n%check decide : lt 253 x\n"
    fallback = "%check decide : lt y 256\n%check step : lt x y\n%check start : lt 253 x\n"
    for bindings, solution, alias in (
            (xy, "x = 254\ny = 255\n", "x = 9\ny = x\n"),
            (yx, "y = 255\nx = 254\n", "y = 9\nx = y\n")):
        plan_for(bindings + narrow)
        graph, row = selected_graph(solution + proofs)
        readback(row, relative=True, expected_graph=graph)
        readback(relative=True, expected_graph=graph)
        plan_for("tag : nat -> type\nnine : tag 9\n" + bindings + narrow +
                 "step : lt x y\nstart : lt 253 x\n")
        choices = [selected_graph(solution + proofs), selected_graph(alias + fallback)]
        check_openings(choices)
        for graph, row in choices:
            readback(row, relative=True, expected_graph=graph)

    # A cycle has no authority to propagate a bound or to suppress
    # a separate acyclic component. Both cycle edges can use hypotheses.
    plan_for(xy + "%synth a : nat\n%synth b : nat\n" + edge +
             "ab : lt a b\nba : lt b a\n%query lt a b\n%query lt b a\n")
    graph, row = selected_graph("x = 0\ny = 1\na = x\nb = a\n" + pair +
                                "%check ab : lt a b\n%check ba : lt b a\n")
    readback(row, relative=True, expected_graph=graph)
    # A finite menu can still be proposed, but the two opposing
    # decisions have no joint solution.
    source.write_text(xy + edge + "%query lt y x\n")
    run(lean, "--spine-proof", source, reject=True)

    # An opaque name is not a synthesis position. Even with both
    # hypotheses available it cannot donate its apparent bound.
    plan_for("a : nat\n%synth x : nat\n%query lt x a\n%query lt a 2\n"
             "assumed : lt x a\ncap : lt a 2\n")
    checks = "%check assumed : lt x a\n%check cap : lt a 2\n"
    graph, row = selected_graph("x = a\n" + checks)
    readback(row, relative=True, expected_graph=graph)
    term.write_text("x = 0\n" + checks)
    dag.write_text(run(check, "--compile-proof", term, source))
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)

    # No duplicate for an existing value and no loss of an out-of-range
    # value that works with an assumption instead of a decision.
    known = "p : nat -> type\none : p 1\nnine : p 9\n" + natural
    plan_for(known + "assumed : lt n 2\n%query lt n 2\n")
    choices = []
    for i, proof in ((0, "decide"), (1, "decide"), (1, "assumed"), (9, "assumed")):
        graph, row = selected_graph(f"n = {i}\n%check {proof} : lt n 2\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    plan_for(known + "assumed : lt n 0\n%query lt n 0\n")
    graph, row = selected_graph("n = 9\n%check assumed : lt n 0\n")
    readback(row, relative=True, expected_graph=graph)

    def numeric_search():
        # Verify the default separately, then locate the callers by name.
        dag.write_text(run(no, "--proof-graph", source))
        run(check, "--verify-proof", dag, source)
        run(lean, "--verify-relative", source, dag)
        rows = run(no, "--bit-depth", "8", source).splitlines()

        def at(n, *rest):
            bits, = [row.split()[0] for i, row in enumerate(rows)
                     if row.endswith(f") n = {n}") and tuple(rows[i+1:i+1+len(rest)]) == rest]
            return run(no, "--range", "--bits", bits, "--proof-graph", source)
        return at

    # Fixed checks stay in the source. Two different reasons for 37
    # give the same graph, but the public plans cannot be swapped.
    lower = natural + "%check decide : lt 36 n\n"
    late = natural + "mark : nat -> type\nlater : mark 37\n%check later : mark n\n"
    plan_for(lower)
    at = numeric_search()
    graph, row = selected_graph("n = 37\n")
    assert at(37) == graph
    readback(row, relative=True, expected_graph=graph)
    assert readback(relative=True) == "n = 37\n"
    source.write_text(late)
    assert run(no, "--proof-graph", source) == graph
    full.write_text(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    plan_for(late)
    readback(relative=True, expected_graph=graph)

    # A mandatory comparison of two fresh slots needs no earlier fact.
    # Even a later fact at either endpoint cannot occupy a prior value.
    pair = natural + "%synth m : nat\n"
    order = "%check decide : lt n m\n"
    for trailing in ("", "mark : nat -> type\na : mark 0\nb : mark 1\n"):
        plan_for(pair + trailing + order)
        graph, row = selected_graph("n = 0\nm = 1\n")
        readback(row, relative=True, expected_graph=graph)
        readback(relative=True, expected_graph=graph)

    # Earlier literals 1 and 2 remain available. The first gaps at
    # the two endpoints are 0 and 3. Keep all six strict pairs.
    facts = "mark : nat -> type\none : mark 1\ntwo : mark 2\n"
    plan_for(facts + pair + order)
    at = numeric_search()
    choices = []
    for j in range(1, 4):
        for i in range(j):
            graph, row = selected_graph(f"n = {i}\nm = {j}\n")
            assert at(i, f"m = {j}") == graph
            readback(row, relative=True, expected_graph=graph)
            choices.append((graph, row))
    # The public comparison also accepts literal values beyond the
    # proposal menu. Both use exactly the plan of the preceding pairs.
    for upper in (5, 2**256 - 1):
        graph, row = selected_graph(f"n = 2\nm = {upper}\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # Equal numeric values cannot identify an alias or a proof name.
    # The strict inequality here has only the declared proofs.
    plan_for(pair + "given : lt n m\nother : lt n m\n%query lt n m\n")
    choices = []
    for rhs, proof in (("n", "given"), ("n", "other"), ("8", "given")):
        text = f"n = 8\nm = {rhs}\n%check {proof} : (lt n m)\n"
        graph, row = selected_graph(text)
        assert readback(row, relative=True, expected_graph=graph) == text
        choices.append((graph, row))
    check_openings(choices)

    # Repoint only the definition of the alias to the literal body.
    # It still has the same value, but disagrees with the binding.
    graph = choices[0][0]
    rows = graph.splitlines()
    binding, = (r.split() for r in rows if r.startswith("bind n "))
    definition, = (r for r in rows if r.startswith("def m "))
    reject_graph(graph.replace(definition, definition.rsplit(" ", 1)[0] + " " + binding[-1]))

    # Three pairwise unequal cells need three values. Validate the
    # produced proof and graph without prescribing a particular tuple.
    plan_for(pair + "%synth k : nat\n%query ne n m\n%query ne m k\n%query ne n k\n")
    readback(relative=True)

    # An old alias and the value it names are different callers.
    plan_for(facts + pair + "%synth k : nat\n%check decide : lt n k\n")
    choices = [selected_graph(f"n = 1\nm = {middle}\nk = 2\n") for middle in ("1", "n")]
    check_openings(choices)

    # The opaque name cannot decide the comparison. The literal still
    # has its own checked graph and original ordinal in the same row.
    opaque = "opaque : nat\n" + lower
    plan_for(opaque)
    graph, row = selected_graph("n = 37\n")
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True, expected_graph=graph)

    # No positive check remains. A pending case cannot certify absence.
    source.write_text(opaque + "%check decide : lt n 37\n")
    run(lean, "--spine-plan", source, reject=True, reason="incomplete LF sequence")
    run(lean, "--spine-values", dag, source, reject=True, reason="incomplete LF sequence")
    plan_for(opaque + "%query lt n 10\n")
    run(lean, "--spine-proof", source, reject=True, reason="incomplete LF sequence")

    # The later fact needs a visible, explicit use at the right goal.
    for bad in (late.replace("later : mark 37\n", "") + "later : mark 37\n%check decide : lt 36 n\n",
                late.replace("%check later : mark n", "%check later : mark 37")):
        source.write_text(bad)
        run(lean, "--spine-plan", source, reject=True)
        run(lean, "--spine-values", dag, source, reject=True)

    # A lone lower bound proposes its successor. A different valid
    # value must round-trip through the same published comparison.
    plan_for(lower)
    graph, row = selected_graph("n = 38\n")
    assert readback(row, relative=True, expected_graph=graph) == "n = 38\n"

    # A fixed assumption and an arithmetic decision have different
    # obligations, even when they state the same comparison.
    code = known + "given : lt n 2\n%check given : lt n 2\n"
    plan_for(code)
    graph, row = selected_graph("n = 9\n")
    readback(row, relative=True, expected_graph=graph)
    plan_for(code.replace("%check given", "%check decide"))
    run(lean, "--spine-values", dag, source, reject=True)
    readback(relative=True)

    # A fixed dependent application can cross more alias steps on one
    # side than on the other. The direct and indirect graphs stay distinct.
    plan_for("a : type\nbase : a\n%synth y : a\n%synth x : a\n"
             "p : a -> type\nr : (0 i : a) -> p i -> type\nz : p y\n"
             "yes : r y z\n%check yes : r x z\n")
    choices = [selected_graph(f"y = base\nx = {v}\n") for v in ("base", "y")]
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    check_openings(choices)

    # A later check can force an earlier index through an intervening
    # proof. The two witnesses at that index retain distinct records.
    marks = ("mark : nat -> type\none : mark 1\ntwo : mark 2\nagain : mark 1\n"
             "%synth n : nat\n%synth ticket : mark n\n%synth m : nat\n")
    plan_for(marks + "%check decide : lt n m\n")
    choices = [selected_graph(f"n = 1\nticket = {name}\nm = 2\n") for name in ("one", "again")]
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    check_openings(choices)
    readback(relative=True)
    plan_for(marks + "%check decide : lt m n\n")
    run(lean, "--spine-values", dag, source, reject=True)

    # Each late check uses just one of two broad rows. The other
    # body stays selectable at its original ordinal.
    broad = ("a : type\nb : type\n" +
             "".join(f"x{i} : a\ny{i} : b\n" for i in range(80)) +
             "p : a -> type\nq : b -> type\npx : p x7\nqy : q y11\n"
             "%synth u : a\n%synth v : b\n")
    for assertion, pairs in (("px : p u", [(7, 0), (7, 79)]),
                             ("qy : q v", [(0, 11), (79, 11)])):
        plan_for(broad + f"%check {assertion}\n")
        choices = [selected_graph(f"u = x{x}\nv = y{y}\n") for x, y in pairs]
        check_openings(choices)
        for graph, row in choices:
            readback(row, relative=True, expected_graph=graph)
        readback(relative=True)
    # The earlier graph has no evidence for the other late check.
    source.write_text(broad + "%check px : p u\n")
    run(lean, "--spine-values", dag, source, reject=True)

    # Each assertion sees exactly the preceding declarations. The
    # second one can use ticket, and only the final query adds a root.
    plan_for("mark : nat -> type\ntwo : mark 2\n" + natural +
             "%check decide : lt 1 n\n%synth ticket : mark n\n"
             "%check ticket : mark 2\n%query lt n 3\n")
    graph, row = selected_graph("n = 2\nticket = two\n%check decide : lt n 3\n")
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True, expected_graph=graph)

    # A broad optional query window must not displace the value
    # proposed by the fixed check on the second binding.
    plan_for("a : type\n" + "".join(f"x{i} : a\n" for i in range(48)) +
             "p : nat -> type\nzero : p 0\n%synth item : a\n" + lower +
             "%query lt n 128\n")
    graph, row = selected_graph("item = x47\nn = 37\n%check decide : lt n 128\n")
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True)

    # A larger optional window splits the fixed-check replay allowance.
    # Keep all three original callers if no enlarged tuple finishes.
    plan_for("a : type\nx : a\ny : a\nz : a\n" +
             "p : " + "nat -> " * 7 + "type\nknown : p 1 1 1 1 1 1 1\n" +
             "%synth u : a\n" + natural + "%check known : p n n n n n n n\n%query lt n 1280\n")
    choices = [selected_graph(f"u = {name}\nn = 1\n%check decide : lt n 1280\n")
               for name in ("x", "y", "z")]
    check_openings(choices)
    readback(relative=True)

    # The hypothesis does not settle h. A partially resolved table
    # must retain g and its expansion, even when one is cheaper.
    # At 928 the smaller audit pays for the expansion at 1. The
    # wider one independently pays for a new direct caller at 3.
    functional = ("a : type\nx : a\ng : a -> a\nh : a -> a\np : a -> type\ny : p (g x)\n"
                  "mark : nat -> type\nknown : mark 1\n%synth f : a -> a\n" +
                  natural + "%check y : p (f x)\n" * 3)
    for bound, values in ((928, [1]), (8, [1, 3])):
        plan_for(functional + f"%query lt n {bound}\n")
        choices = [selected_graph(f"f = {f}\nn = {value}\n%check decide : lt n {bound}\n")
                   for f, value in product(("g", "i => g i"), values)]
        if bound == 928:
            choices.append(selected_graph("f = g\nn = 3\n%check decide : lt n 928\n"))
        check_openings(choices)
        for graph, row in choices:
            readback(row, relative=True, expected_graph=graph)

    # Width is measured before any enumeration. The original inventory
    # survives an enormous interval, and a narrow high interval works.
    large = 2**256 - 1
    plan_for(known + f"%query lt n {large}\n")
    graph, row = selected_graph(f"n = 9\n%check decide : lt n {large}\n")
    readback(row, relative=True, expected_graph=graph)
    plan_for(natural + f"%query lt n {large}\n%query lt {large-2} n\n")
    graph, row = selected_graph(
        f"n = {large-1}\n%check decide : lt n {large}\n%check decide : lt {large-2} n\n")
    readback(row, relative=True, expected_graph=graph)

    # The first new literal need not have an upper bound. A later
    # fact cannot occupy 2 at the earlier binding. A second decision
    # can exclude a point even when neither row has any earlier fact.
    plan_for("mark : nat -> type\n" + natural + "later : mark 2\n%query lt 1 n\n")
    graph, row = selected_graph("n = 2\n%check decide : lt 1 n\n")
    readback(row, relative=True, expected_graph=graph)
    plan_for(natural + "%synth m : nat\n%query lt n m\n%query ne n 0\n")
    graph, row = selected_graph("n = 1\nm = 2\n%check decide : lt n m\n%check decide : ne n 0\n")
    readback(row, relative=True, expected_graph=graph)

    # Two spellings with the same preimages still have different LF
    # annotations. The arithmetic check preserves the chosen fact name.
    slips = ("p : nat -> type\nfirst : p 8\nsecond : p 8\nother : p 12\nodd : p 9\n"
             "%synth n : nat\n%query p (add (mul n 2) 2)\n")
    plan_for(slips)
    choices = [selected_graph(f"n = {n}\n%check {proof} : (p {v})\n")
               for n, v, proof in ((3, 8, "first"), (3, 8, "second"), (5, 12, "other"))]
    check_openings(choices)
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    plan_for(slips.replace("add (mul n 2) 2", "mul (add n 1) 2"))
    reject_graph(choices[0][0])
    graph, row = selected_graph("n = 3\n%check first : (p 8)\n")
    readback(row, relative=True, expected_graph=graph)

    # A fact declared after n can discharge a separate query on the
    # same input. Both constraints apply to one binding.
    audit = slips + "q : nat -> type\naudit : q 15\n%query q (mul 3 n)\n"
    plan_for(audit)
    graph = run(no, "--proof-graph", source)
    dag.write_text(graph)
    row = run(lean, "--spine-values", dag, source)
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True, expected_graph=graph)
    plan_for(audit.replace("q 15", "q 12"))
    run(lean, "--spine-proof", source, reject=True)

    # Run the original literate source, retaining the unused oldSize slot.
    # Both a supplied graph and a fresh opening select seven.
    workfile = source
    source = Path(__file__).resolve().parents[1] / "examples" / "packing.lno"
    plan.write_text(run(lean, "--spine-plan", source))
    graph = run(no, "--proof-graph", source)
    dag.write_text(graph)
    row = run(lean, "--spine-values", dag, source)
    assert readback(row, relative=True, expected_graph=graph).startswith("perBox = 7\n")
    readback(relative=True, expected_graph=graph)

    # Without the audit, oldSize also fits. Its graph cannot open the
    # record for the literal four, even though both pick the red slip.
    text = source.read_text()
    source = root / "packing.lno"
    plan_for(text.replace("> %query counted", "> # %query counted"))
    red = "%check red : (shipped 14)\n"
    literal, row = selected_graph("perBox = 4\n" + red)
    readback(row, relative=True, expected_graph=literal)
    term.write_text("perBox = oldSize\n" + red)
    dag.write_text(run(check, "--compile-proof", term, source))
    run(lean, "--verify-relative", source, dag)
    full.write_text(row)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # A pin to a defined name and a check on its body both use the
    # original prefix. An unchecked or forward alias cannot supply it.
    source = workfile
    earlier = "oldSize : nat = 4\ncopy : nat = oldSize\n"
    use = "px : p copy\nfact : r copy px\n%synth n : nat\n%query r n px\n"
    plan_for("p : nat -> type\nr : (0 k : nat) -> p k -> type\n" + earlier + use)
    graph, row = selected_graph("n = copy\n%check fact : (r n px)\n")
    readback(row, relative=True, expected_graph=graph)
    checked = "%synth n : nat\n%check decide : lt copy 5\n"
    plan_for(earlier + checked)
    readback(relative=True)
    for bad in (earlier.replace("= 4", "= 5"), "copy : nat = oldSize\noldSize : nat = 4\n"):
        source.write_text(bad + checked)
        run(lean, "--spine-proof", source, reject=True)

    # An incidental literal or a different binding cannot supply n.
    for tail in ("%query lt 0 2\n",
                 "%synth m : nat\n%query lt m 2\n",
                 "p : nat -> type\nknown : p 3\n%query p n\n"):
        source.write_text(natural + tail)
        run(lean, "--spine-plan", source, reject=True)

    # The observation rules out identity. Opposite operand orders must
    # keep distinct graphs, even though they agree on every input.
    forced = "p : nat -> type\nzero : p 0\n%synth f : nat -o nat\n%query p (f 1)\n"
    plan_for(forced)
    choices = [selected_graph(f"f = x => mul {args}\n%check zero : p (f 1)\n")
               for args in ("x 0", "0 x")]
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    check_openings(choices)
    readback(relative=True)
    ordinary = run(no, "--proof-graph", source)
    dag.write_text(ordinary)
    readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=ordinary)

    # The two arguments of the selected fact constrain one function.
    # Choosing the other fact must switch off both of its demands.
    paired = ("p : nat -> nat -> type\nmark : nat -> type\ntwo : mark 2\n"
              "same : p 1 2\nlater : p 3 4\n%synth f : nat -o nat\n%query p (f 1) (f 2)\n")
    plan_for(paired)
    choices = []
    for body, fact in (("x", "same"), ("add x 2", "later"), ("add 2 x", "later")):
        graph, row = selected_graph(f"f = x => {body}\n%check {fact} : p (f 1) (f 2)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    readback(relative=True)

    # A reusable or erased input can be dropped.
    for domain in ("nat -> nat", "(0 i : nat) -> nat"):
        plan_for(forced.replace("nat -o nat", domain))
        graph, row = selected_graph("f = x => 0\n%check zero : p (f 1)\n")
        readback(row, relative=True, expected_graph=graph)

    # A matching declaration may instead use the same application
    # literally. That proof leaves the earlier function unconstrained.
    plan_for("p : nat -> type\nzero : p 0\nop : nat -o nat\n%synth f : nat -o nat\n"
             "given : p (f 1)\n%query p (f 1)\n")
    choices = []
    for body, fact in (("op", "given"), ("x => mul 0 x", "given"), ("x => mul 0 x", "zero")):
        graph, row = selected_graph(f"f = {body}\n%check {fact} : p (f 1)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # One function cannot yield two different outputs at one input.
    plan_for(paired.replace("(f 2)", "(f 1)"))
    run(lean, "--spine-values", source, reject=True)

    # The two observations share one reusable argument. The facts
    # follow the binding, so they cannot supply earlier literal operands.
    repeated = ("p : nat -> nat -> type\n%synth f : (i : nat) -> nat\n"
                "twice : p 4 6\nsquare : p 4 9\n%query p (f 2) (f 3)\n")
    plan_for(repeated)
    choices = []
    for op, fact in (("add", "twice"), ("mul", "square")):
        graph, row = selected_graph(f"f = i => {op} i i\n%check {fact} : p (f 2) (f 3)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    readback(relative=True)
    # Keep the two live reads, changing only the actual binder grade.
    for grade in ("0", "1"):
        source.write_text(repeated.replace("(i : nat)", f"({grade} i : nat)"))
        reject_graph(graph.replace("\npi w ", f"\npi {grade} "))
        run(lean, "--verify-relative", source, dag, reject=True, reason="invalid linear usage")

    # The terminal comparison tests the selected name. Search can
    # also choose a fresh literal beyond the plan's visible facts.
    numbers = "mark : nat -> type\none : mark 1\ntwo : mark 2\nq : nat -> type\n"
    plan_for(numbers + "%synth n : nat\n%query lt 1 n\n")
    at = numeric_search()
    choices = []
    for value in (2, 3):
        graph, row = selected_graph(f"n = {value}\n%check decide : lt 1 n\n")
        assert at(value) == graph
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)
    readback(relative=True)

    # Substitute the first argument before checking decide. Preserve
    # both spellings even when a nested call supplies the last proof.
    for domain, rest in (("", ""), (" -> token", " (lift (x => x))")):
        code = numbers + nested + f"accept : (0 i : nat) -> lt 1 i{domain} -> q i\n"
        plan_for(code + "%synth n : nat\n%query q n\n")
        choices = []
        for arg in ("n", "2"):
            graph, row = selected_graph(f"n = 2\n%check (accept {arg} decide{rest}) : (q n)\n")
            readback(row, relative=True, expected_graph=graph)
            choices.append((graph, row))
        check_openings(choices)
        readback(relative=True)
        plan_for(source.read_text().replace("lt 1 i", "lt 2 i"))
        reject_graph(graph)
        graph, row = selected_graph(f"n = 3\n%check (accept n decide{rest}) : (q n)\n")
        readback(row, relative=True, expected_graph=graph)

    # A large product of literal operands must not displace the named call.
    plan_for(numbers + "".join(f"m{i} : mark {i}\n" for i in range(96)) +
             "accept : (0 i : nat) -> (0 j : nat) -> lt 0 i -> q i\n%synth n : nat\n%query q n\n")
    graph, row = selected_graph("n = 95\n%check (accept n n decide) : (q n)\n")
    readback(row, relative=True, expected_graph=graph)

    # Each side can use its name or its numeral. Check that the solver
    # finds a witness and that all four original callers still round-trip.
    plan_for(numbers + "pair : nat -> nat -> type\n"
             "order : (0 i : nat) -> (0 j : nat) -> lt i j -> pair i j\n"
             "%synth n : nat\n%synth m : nat\n%query pair n m\n")
    readback(relative=True)
    choices = []
    for a, b in product(("n", "1"), ("m", "2")):
        graph, row = selected_graph(f"n = 1\nm = 2\n%check (order {a} {b} decide) : (pair n m)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # Neither comparison appears in the declarations. The second
    # binding can name the first one or spell out the same value.
    plan_for(numbers + "%synth x : nat\n%synth alias : nat\n%synth y : nat\n"
             "%query lt alias y\n%query ne y x\n")
    choices = []
    for value in ("x", "1"):
        graph, row = selected_graph(f"x = 1\nalias = {value}\ny = 2\n"
                                    "%check decide : lt alias y\n%check decide : ne y x\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # A hypothesis and a decision remain different answers. Only the
    # named assumption can answer the false proposition.
    plan_for("fact : lt 1 2\nassumed : lt 2 1\n%query lt 1 2\n%query lt 2 1\n")
    choices = []
    for proof in ("fact", "decide"):
        graph, row = selected_graph(f"%check {proof} : lt 1 2\n%check assumed : lt 2 1\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # An open operand or unrelated literal cannot supply a binding.
    for rejected in ("%query lt 2 1\n", numbers + "%query lt X 2\n%query mark X\n",
                     "%synth n : nat\n%query lt 0 1\n%query ne 0 1\n"):
        source.write_text(rejected)
        run(lean, "--spine-values", source, reject=True)

    # The guard belongs to the chosen proof. The independent arm
    # still admits zero, including when the guarded head is available.
    top = 2**256 - 1
    marks = ("mark : nat -> type\nzero : mark 0\none : mark 1\n"
             f"high : mark {top}\nq : nat -> type\n")
    plan_for(marks + "skip : q 0\n%synth n : nat\naccept : lt 0 n -> q n\n%query q n\n")
    choices = []
    for n, body in ((0, "skip"), (1, "(accept decide)"), (top, "(accept decide)")):
        graph, row = selected_graph(f"n = {n}\n%check {body} : (q n)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # A whole decision tests the resolved value of the earlier name.
    # Preserve both a direct value and a reference to another binding.
    plan_for(marks + "%synth n : nat\n%synth m : nat\n"
             "%synth test : lt 0 m\n%query mark n\n")
    choices = []
    for n, m, proof in ((1, "n", "one"), (0, "1", "zero")):
        graph, row = selected_graph(f"n = {n}\nm = {m}\ntest = decide\n%check {proof} : (mark n)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # Both tests on the same proof must hold. An opaque name cannot
    # satisfy disequality merely because its label differs from zero.
    plan_for(marks + "%synth n : nat\naccept : lt n 2 -> ne 0 n -> q n\n%query q n\n")
    graph, row = selected_graph("n = 1\n%check (accept decide decide) : (q n)\n")
    readback(row, relative=True, expected_graph=graph)
    readback(relative=True)
    for goal in ("lt n 0", f"lt {top} n", f"lt n {top + 1}"):
        source.write_text(marks + f"%synth n : nat\n%synth test : {goal}\n%query mark n\n")
        run(lean, "--spine-values", source, reject=True)
    source.write_text("mark : nat -> type\nzero : mark 0\nc : nat\n"
                      "%synth n : nat\n%synth test : ne n 0\n%query mark 0\n")
    run(lean, "--spine-values", source, reject=True)

    # Both comparison operands come from the selected history. Their
    # source order and their values can run in opposite directions.
    pair = ("mark : nat -> type\n" + f"high : mark {top}\nlow : mark 0\n"
            "goal : type\n%synth x : nat\n%synth y : nat\n")
    for op in ("lt", "ne"):
        plan_for(pair + f"%synth test : {op} x y\n%query mark x\n%query mark y\n")
        graph, row = selected_graph(f"x = 0\ny = {top}\ntest = decide\n"
                                    "%check low : (mark x)\n%check high : (mark y)\n")
        readback(row, relative=True, expected_graph=graph)
        readback(relative=True)

        # The independent arm still works when y names x.
        plan_for(pair + f"use : {op} x y -> goal\nother : goal\n%query goal\n")
        choices = []
        for y, body in ((top, "(use decide)"), (top, "other"), ("x", "other")):
            graph, row = selected_graph(f"x = 0\ny = {y}\n%check {body} : goal\n")
            readback(row, relative=True, expected_graph=graph)
            choices.append((graph, row))
        check_openings(choices)
        source.write_text(pair + f"%synth test : {op} x x\n%query mark x\n")
        run(lean, "--spine-values", source, reject=True)

    plan_for(pair + "%synth alias : nat\nuse : lt x alias -> ne alias 0 -> goal\n%query goal\n")
    graph, row = selected_graph(f"x = 0\ny = {top}\nalias = y\n%check (use decide decide) : goal\n")
    readback(row, relative=True, expected_graph=graph)

    # An oversized set of binary guards cannot displace the unary proof.
    plan_for(pair + "first : lt 0 y -> goal\n" +
             "".join(f"more{i} : lt x y -> goal\n" for i in range(96)) + "%query goal\n")
    graph, row = selected_graph(f"x = {top}\ny = x\n%check (first decide) : goal\n")
    readback(row, relative=True, expected_graph=graph)

    # Each operand can choose its own call, including an expansion of f.
    plan_for(nested + "f : u -o u\njoin : token -> token -> win\n%query win\n")
    rows = set()
    for left, right in product(("f", "(x => x)", "(x => f x)"), repeat=2):
        graph, row = selected_graph(f"%check (join (lift {left}) (lift {right})) : win\n")
        readback(row, relative=True, expected_graph=graph)
        assert row not in rows
        rows.add(row)

    # A large optional family of nested proofs cannot displace a
    # decision followed by an affordable, already available name.
    plan_for("a : type\nb : type\ncheap : b\nwin : type\n" +
             "".join(f"x{i} : a\nf{i} : a -> b\n" for i in range(96)) +
             "join : ne 2 1 -> b -> win\n%query win\n")
    graph, row = selected_graph("%check (join decide cheap) : win\n")
    readback(row, relative=True, expected_graph=graph)

    def packet(body):
        graph, row = selected_graph(f"item = red\n%check {body} : (packet item)\n")
        readback(row, relative=True, expected_graph=graph)
        return graph, row

    goals = "%synth item : tag\n%query packet item\n"
    plan_for(packets(96) + goals)
    readback(relative=True)
    choices = [packet(f"(send red s{i} k{j})") for i, j in [(0, 0), (95, 0), (95, 95)]]
    check_openings(choices)

    # Selecting a direct fact leaves no operand choices. Identify the
    # varying inputs from two actual calls, without assuming a layout.
    plan_for(packets(96) + "ready : packet red\n" + goals)
    _, direct = packet("ready")
    _, left = packet("(send red s0 k0)")
    _, right = packet("(send red s95 k95)")
    changed = False
    for active in (left, right):
        mixed = " ".join(x if a != b else d for x, a, b, d in zip(
            active.split(), left.split(), right.split(), direct.split(), strict=True)) + "\n"
        if mixed != direct:
            changed = True
            full.write_text(mixed)
            run(lean, "--link-spine", source, plan, full, reject=True)
    assert changed

    # Keep the dependent call available alongside the large family.
    # Supplying either operand of large must preserve the other one.
    for width in (45, 48, 63, 64):
        plan_for("a : type\np : a -> type\nq : a -> type\n" +
                 "".join(f"x{i} : a\n" for i in range(width)) +
                 "px : p x0\nsend : (0 i : a) -> p i -o q i\nlarge : a -> a -> q x0\n%query q X\n")
        records = set()
        for body in ("send x0 px", f"large x0 x{width-1}", f"large x{width-1} x0"):
            graph, row = selected_graph(f"%check ({body}) : (q x0)\n")
            full.write_text(row)
            run(lean, "--link-spine", source, plan, full, dag)
            assert row not in records
            records.add(row)

    # A factor for each argument keeps a long ordinary application
    # feasible. Round-trip a nonconstant choice without listing 8**40 terms.
    plan_for("token : type\npacket : type\n" +
             "".join(f"t{i} : token\n" for i in range(8)) +
             "pack : " + "token -o " * 40 + "packet\n%query packet\n")
    inputs = " ".join(f"t{i % 8}" for i in range(40))
    graph, row = selected_graph(f"%check (pack {inputs}) : packet\n")
    readback(row, relative=True, expected_graph=graph)

    # A literal from a visible fact can fill a natural binding. Require
    # readback to recover the same binding and the original query goal.
    plan_for("p : nat -> type\npy : p 1\n%synth n : nat\n%query p n\n")
    readback(relative=True, expected_graph=run(no, "--proof-graph", source))

    # The written slot stays n. The independent capture comes from
    # the same fact as the proof, even when no named natural exists.
    plan_for("a : type\nx : a\ny : a\np : nat -> a -> type\n"
             "fact : p 1 x\n%synth n : nat\n%query p n X\n")
    graph = run(no, "--proof-graph", source)
    dag.write_text(graph)
    words = run(lean, "--spine-values", dag, source)
    assert readback(words, relative=True, expected_graph=graph) == "n = 1\n%check fact : (p n x)\n"
    readback(relative=True, expected_graph=graph)

    # The chosen index and the independent arguments of a later call
    # must both survive projection, including the distinction between
    # an opaque natural and the numeral itself.
    plan_for("arg : type\nout : type\n" +
             "".join(f"a{i} : arg\n" for i in range(8)) +
             "pair : " + "arg -o " * 6 + "out\n" +
             "x : nat\np : nat -> type\nnamed : p x\nliteral : p 1\n"
             "%synth n : nat\n%query p n\n%query out\n")
    variants = []
    for (index, fact), arg in product((("x", "named"), ("1", "literal")), ("a0", "a7")):
        inputs = " ".join([arg] * 6)
        graph, row = selected_graph(
            f"n = {index}\n%check {fact} : (p n)\n%check (pair {inputs}) : out\n")
        readback(row, relative=True, expected_graph=graph)
        variants.append((graph, row))
    check_openings(variants)

    # The same proof can be checked at the original mixed goal or at
    # the form that repeats the first operand. Keep both spellings.
    observed = "p : nat -> type\nknown : p 37\nr : nat -> nat -> type\n"
    for indices, actuals in (("i 37", ("n 37", "n n")), ("37 i", ("37 n", "37 37"))):
        plan_for(observed + f"mk : (0 i : nat) -> r {indices}\n%synth n : nat\n%query r X X\n")
        choices = []
        for args in actuals:
            graph, row = selected_graph(f"n = 37\n%check (mk n) : (r {args})\n")
            readback(row, relative=True, expected_graph=graph)
            choices.append((graph, row))
        check_openings(choices)

    # One capture can simultaneously require a name equality and a
    # numeral equality, both under the same two checked definitions.
    plan_for(observed + "t : nat -> nat -> nat -> type\n%synth n : nat\n%synth m : nat\n"
             "fact : t n m 37\n%query t X X X\n")
    graph, row = selected_graph("n = 37\nm = n\n%check fact : (t n m 37)\n")
    readback(row, relative=True, expected_graph=graph)

    # The later fact cannot supply its numeral to the earlier binding.
    constrained = observed.replace("p 37", "p 41") + "%synth n : nat\nfact : r n 37\n"
    plan_for(constrained + "%query r X X\n")
    run(lean, "--spine-values", source, reject=True)
    plan_for(constrained + "%query r X _\n")
    readback(relative=True)

    # These four calls check by conversion. Projection must retain
    # both arguments exactly, including the erased natural.
    predicates = ("p : nat -> type\nq : nat -> type\nr : nat -> nat -> type\n"
                  "one : p 1\nrow : r 1 9\n")
    indexed = predicates + "use : (0 i : nat) -> p i -o q i\n%synth n : nat\n"
    plan_for(indexed + "%synth t : p n\n%query q n\n")
    choices = []
    for i, argument in product(("1", "n"), ("one", "t")):
        graph, row = selected_graph(f"n = 1\nt = one\n%check (use {i} {argument}) : (q n)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    def application_graph(program):
        plan_for(program)
        graph = run(no, "--proof-graph", source)
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), relative=True, expected_graph=graph)

    application_graph(indexed + "%query q n\n")
    application_graph(predicates + "send : p 1 -o q 1\n%synth n : nat\n%query q n\n")
    application_graph(indexed + "%query p n\n%query q 1\n")

    # The current target can supply an argument to mk, including
    # one in braces, even without an earlier fact mentioning 37.
    for binder, goals in [
        ("(0 i : nat) ->", "%query p 37\n"),
        ("{0 i : nat}.", "%query p 37\n"),
        ("(0 i : nat) ->", "%synth t : p 37\n%query p 37\n"),
    ]:
        application_graph(f"p : nat -> type\nmk : {binder} p i\n" + goals)

    # The argument 37 is available at the query. The earlier binding
    # takes its numeral from the fact visible at its own declaration.
    plan_for("p : nat -> type\none : p 1\nmk : (0 i : nat) -> p i\n"
             "%synth n : nat\n%query p 37\n")
    graph, _ = selected_graph("n = 1\n%check (mk 37) : (p 37)\n")
    readback(relative=True, expected_graph=graph)

    # Both argument choices must survive a later hidden index.
    def interior(width, sort="nat", key="37"):
        return (f"a : type\nb : type\nc : {sort} -> type\nz : c {key}\np : {sort} -> type\n" +
                "".join(f"x{i} : a\ny{i} : b\n" for i in range(width)) +
                f"mk : (0 k : {sort}) -> p k\n"
                f"send : a -o b -o {{0 k : {sort}}} -> c k -o p k\n%query p {key}\n")

    plan_for("tag : type\nred : tag\n" + interior(96, "tag", "red"))
    graph, row = selected_graph("%check (send x95 y0 {red} z) : (p red)\n")
    readback(row, relative=True, expected_graph=graph)

    plan_for(interior(96))
    choices = []
    for i, j in product((0, 95), repeat=2):
        graph, row = selected_graph(f"%check (send x{i} y{j} {{37}} z) : (p 37)\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
    check_openings(choices)

    # A large optional extension must leave the small caller available.
    plan_for(interior(1024))
    graph, row = selected_graph("%check (mk 37) : (p 37)\n")
    readback(row, relative=True, expected_graph=graph)

    # A comma inside braces preserves implicit visibility. Reusing the
    # graph should not let a plan cross a change of source bytes.
    push = ("vec : nat -> type -> type\n"
            "cons : {0 n : nat} -> {0 a : type} -> a -o vec n a -o vec (add n 1) a\n"
            "%synth push : 0 n : nat, 0 a : type. a -o vec n a -o vec (add n 1) a")
    plan_for(push)
    original = plan.read_bytes()
    reference = encode("n a x xs => cons x xs", "push")
    assert readback(opaque=True) == readback(reference[1], expected_graph=reference[0], opaque=True)
    # Stop after any proper prefix, including one that still has
    # implicit parameters. Inference and explicit braces must produce
    # the very same caller at that depth.
    prefixes = [encode(body, "push") for body in
                ("cons", "n => cons", "n a => cons", "n a x => cons x")]
    assert encode("n => cons {n}", "push") == prefixes[1]
    assert encode("n a => cons {n} {a}", "push") == prefixes[2]
    callers = prefixes + [reference]
    assert len({words for _, words in callers}) == len(callers)
    for graph, words in callers:
        readback(words, expected_graph=graph, opaque=True)
        dag.write_text(graph)
        trace = root / "prefix.events"
        trace.write_text(run(check, "--events", dag, source))
        run(lean, "--verify-events", trace, dag, source)
        for other, row in callers:
            full.write_text(row)
            run(lean, "--link-spine", source, plan, full, dag, reject=other != graph)
    for sep in (".", " ->"):
        plan_for(push.replace("{0 n : nat} -> {0 a : type} ->", "{0 n : nat, 0 a : type}" + sep))
        graph, row = encode("n a x xs => cons {n} {a} x xs", "push")
        assert (graph, row) == reference
        weakened.write_bytes(original)
        run(lean, "--link-spine", source, weakened, full, reject=True)
        reject_graph(graph.replace("implicit 0 ", "pi 0 ", 1))
    mixed = ("vec : nat -> type -> type\n"
             "cons : 0 n : nat, {0 a : type}, {0 b : type}, 1 x : a, 1 xs : vec n b. vec (add n 1) a\n"
             "%synth push : 0 n : nat, 0 a b : type, 1 x : a, 1 xs : vec n b. vec (add n 1) a")
    plan_for(mixed)
    reference = encode("n a b x xs => cons n {a} {b} x xs", "push")
    # The erased natural stays visible. Both erased type arguments are hidden.
    readback(reference[1], expected_graph=reference[0], opaque=True)
    plan_for(mixed.replace("type}, {0 b", "type, 0 b"))
    assert encode("n a b x xs => cons n {a} {b} x xs", "push") == reference

    # Each head contributes three shorter callers. At full depth both
    # orders remain available, with the two original lexical addresses.
    plan_for("v : nat -> type\n"
             "take : 0 n : nat. v n -o v n -o v n\n"
             "put : {0 n : nat}. v n -o v n -o v n\n"
             "%synth use : 0 n : nat. v n -o v n -o v n")
    orders = set()
    for head, index in (("take", "n"), ("put", "{n}")):
        start = f"{head} {index}"
        for body in (head, f"n => {start}", f"n x => {start} x",
                     f"n x y => {start} x y", f"n x y => {start} y x"):
            graph, row = encode(body)
            readback(row, expected_graph=graph, opaque=True)
            assert row not in orders
            orders.add(row)

    goal = ("a : type\nb : type\n%synth use : "
            "(1 f : a -o b -o a -o b, 1 x : a, 1 y : b, 1 z : a) -> b")
    plan_for(goal)
    graph, first, (pin, nonce, claim, proof) = prove("first", "f x y z => f x y z")
    assert full.read_text() == record("aba", (4, 2, 1))
    other, second, _ = prove("second", "f x y z => f z y x")
    dag.write_text(graph)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    dag.write_text(other)
    run(lean, "--link-spine", source, plan, first, dag, reject=True)
    dag.write_text(graph)
    assert full.read_text() == record("aba", (1, 2, 4))
    run(replay, "--verify-projection", pin, plan, second, nonce, claim, proof, reject=True)
    source.write_text(goal + "\n")
    run(lean, "--link-spine", source, plan, first, reject=True)
    source.write_text(goal)
    fields = first.read_text().split()
    for bad in [fields[:-1], [*fields, "0"], [fields[0], "3", *fields[2:]],
                [fields[0], "0" + fields[1], *fields[2:]]]:
        full.write_text(" ".join(bad) + "\n")
        run(lean, "--link-spine", source, plan, full, reject=True)
        run(lean, "--link-spine", source, plan, full, dag, reject=True)
        run(replay, "--verify-projection", pin, plan, full, nonce, claim, proof, reject=True)

    # A valid eta-short proof lies outside the chosen spine shape.
    compile_term("f => f")
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, first, dag, reject=True)
    plan_for(goal.replace("(1 ", "(").replace(", 1 ", ", "))
    repeated, _ = encode("f x y z => f x y x")
    run(lean, "--link-spine", source, plan, first, reject=True)
    plan_for(goal)
    reject_graph(repeated.replace("\npi w ", "\npi 1 "))
    for bad in [swap_vars(graph, 2, 1), graph.replace("var 3", "var 4"), graph.replace("bind use", "bind other")]:
        reject_graph(bad)

    # Swapping unlike types preserves the grand total but spoils both
    # class totals. Duplicating either a spoils just its own total.
    refute(record("aba", (2, 4, 1)), ["add", "eq"])
    for weights in [(4, 2, 4), (1, 2, 1)]:
        refute(record("aba", weights), ["add"])

    # Reusable positions 0 and 2 are table entries 0 and 1. A bare
    # de Bruijn index is not the ordinal of the second choice.
    plan_for("a : type\nb : type\n%synth use : a -> b -> a -> a")
    assert boundary("x y z => z") == ["$boundary", "0", "1"]
    assert boundary("x y z => x") == ["$boundary", "1", "0"]
    refute("$values 2 0 0\n", ["add"])

    # An inactive table admits only zero ordinal and zero slack. Give
    # the unused arm a rank, then also change its public-bound product.
    plan_for("a : type\nb : type\n%synth use : a -> b -> a -> a + a")
    _, active = encode("x y z => inl x")
    disabled = active.split()
    assert disabled[-4:-1] == ["0", "0", "0"]
    disabled[-3] = "1"
    refute(" ".join(disabled) + "\n", ["add"])
    disabled[-4] = "1"
    refute(" ".join(disabled) + "\n", ["mul"])

    # Linear choices still need weighted ranks. For the sparse mask
    # 5, quotient 3 at weight 1 needs a forbidden remainder of 2.
    plan_for("a : type\nb : type\nr : type\njoin : a -o a -o b -o r\n"
             "%synth use : a -o b -o a -o r")
    _, sparse = encode("x y z => join x z y")
    cells, add, mul, factors, change = rank_layout(sparse)
    z, = (x for x, _, _ in factors if cells[x] == 1)
    # Follow the defining equations back from the rank-zero product.
    (odd, shifted), = [(a, b) for a, x, b in mul if x == z]
    double, = (a for a, _, b in add if b == odd)
    high, = (a for a, x, b in add if b == double and a == x)
    (lo, mask), = [(x, b) for a, x, b in add if a == shifted]
    succ, = (b for a, _, b in add if a == lo)
    q = 3
    rem = cells[mask] - q * cells[z]
    refute(change({high: q // 2, double: q - 1, odd: q, shifted: q * cells[z],
                   lo: rem, succ: rem + 1}), ["add"])

    # Sparse masks 18 and 9 share the power for rank 4, including
    # the smaller mask's read of rank zero.
    plan_for("a : type\nb : type\nc : type\nr : type\nf : a -o a -o b -o b -o c -o r\n"
             "%synth use : a -o b -o c -o a -o b -o r")
    _, both = encode("x y z u v => f x u y v z")
    cells, _, _, factors, _ = rank_layout(both)
    ranks = (4, 1, 3, 0)
    power = 1 << max(ranks)
    shared, = {k for _, _, k in factors}
    assert cells[shared] == power
    assert sorted((cells[x], cells[y]) for x, y, _ in factors) == sorted(
        (1 << j, power >> j) for j in ranks)
    encode("x y z u v => f u x v y z")

    # Offsets 0..2 in a linear interval at ranks 1..3 use factors
    # of four. Change the factors while preserving the total weight.
    plan_for("a : type\nb : type\nr : type\njoin : b -o a -o a -o a -o r\n"
             "%synth use : a -o a -o a -o b -o r")
    _, shifted = encode("x y z w => join w x y z")
    cells, _, _, factors, change = rank_layout(shifted)
    (z, w), = [(x, y) for x, y, _ in factors if cells[x] == 1 << (3 - 1)]
    refute(change({z: cells[w], w: cells[z]}), ["mul"])

    # 3 + 2 + 2 = 7. Every weight is at most four, but three cannot divide four.
    plan_for("a : type\n%synth use : (a -o a -o a -o a) -o a -o a -o a -o a")
    refute(record("aaa", (3, 2, 2)), ["mul"])

    # Two sparse classes have independent intermediate sums. The
    # nearest binder is a b, although the first argument asks for a.
    plan_for("a : type\nb : type\nr : type\n%synth use : "
             "(a -o b -o a -o b -o a -o b -o r) -o a -o b -o a -o b -o a -o b -o r")
    compact = boundary("f x y z u v w => f v u x w z y")
    weights = (2, 4, 32, 1, 8, 16)
    assert full.read_text() == record("ababab", weights)
    assert compact == record("ababab", weights, compact=True).split()

    # The domains differ only in the grade of a nested arrow.
    plan_for("a : type\nb : type\nr : type\n%synth use : "
             "((a -> b) -o (a -o b) -o r) -o (a -o b) -o (a -> b) -o r")
    nested, _ = encode("f x y => f y x")
    reject_graph(swap_vars(nested, 0, 1))

    # Matching arity alone cannot justify restricting arguments to bare variables.
    plan_for("a : type\nb : type\nr : type\n%synth use : (a -o r) -o (a & b) -o r")
    projected, _ = encode("f p => f (fst p)")
    reject_graph(projected.replace("\nfst ", "\nsnd "))

    # Two different application trees use the same three binders under one plan.
    plan_for("a : type\nb : type\nc : type\nr : type\n%synth use : "
             "((a -o b -o r) & (c -o r)) -o (a & (b -o c)) -o b -o r")
    wide, _, (pin, nonce, claim, proof) = prove("wide", "f p x => (fst f) (fst p) x")
    _, deep, _ = prove("deep", "f p x => (snd f) ((snd p) x)")
    run(replay, "--verify-projection", pin, plan, deep, nonce, claim, proof, reject=True)
    reject_graph(wide.replace("\nfst ", "\nsnd ", 1))

    # Same binder, same type, different projection or injection. Use an
    # unrestricted binder so only the selector sum rules out both on or off.
    for target, sides in [("(a & a) -> a", ("fst", "snd")), ("a -> a + a", ("inl", "inr"))]:
        plan_for(f"a : type\n%synth use : {target}")
        left, right = [encode(f"x => {side} x")[1].split()[1:] for side in sides]
        for x, y in [(left, right), (right, left)]:
            assert x[0] == y[1] != x[1]
            assert x[2:] == y[2:]  # Both addresses are forced.
            merged = [x[0], y[1], *x[2:]]
            refute("$values " + " ".join(merged) + "\n", ["add"])

    # Elimination needs both handlers. Both capture x in the valid term,
    # while replacing just the second arm can drop or duplicate x.
    captured = ("a : type\nb : type\njoin : a -o a -o b\none : a -o b\nthree : a -o a -o a -o b\n"
                "%synth use : (1 x : a, 1 s : a + a) -> b")
    source.write_text(captured.replace("(1 x", "(x"))
    invalid = [compile_term(f"x s => cases s (u => join x u) (v => {body})")
               for body in ("one v", "three v x x")]
    plan_for(captured)
    encode("x s => cases s (u => join x u) (v => join v x)")
    for graph in invalid:
        reject_graph(graph.replace("\npi w ", "\npi 1 "))

    # The inner case and payloads are shared in the DAG. The same raw
    # index denotes a different binder each time we enter an arm.
    plan_for("a : type\nb : type\njoin : a -o a -o b\n%synth use : (a + a) -o (a + a) -o b")
    arm = "x => cases t (u => join x u) (v => join v x)"
    encode(f"s t => cases s ({arm}) ({arm})")
    plan_for("a : type\nb : type\n%synth use : a + b -o b + a")
    tagged, _, _ = prove("sum", "s => cases s (x => inr x) (y => inl y)")
    reject_graph(tagged.replace("inl ", "tmp ").replace("inr ", "inl ").replace("tmp ", "inr "))

    # The two paths have the same head and the same sum type. Their
    # openings still identify different projections under one public plan.
    branch = ("a : type\nb : type\nc : type\nr : type\n"
              "f : a -o r\ng : b -o r\n%synth use : ")
    plan_for(branch + "((a + b) & (a + b)) -o r")
    left, right = [boundary(f"p => cases ({side} p) f g") for side in ("fst", "snd")]
    assert left != right

    # Continue eliminating through a projection, an application and
    # another projection. Both the function and its argument are linear.
    plan_for(branch + "((c -o (a + b) & c) & b) -o c -o r")
    mixed, _, _ = prove("mixed", "k x => cases (fst ((fst k) x)) f g")
    reject_graph(mixed.replace("\nfst ", "\nsnd ", 1))

    # An out-of-scope variable cannot alias the first global.
    plan_for("a : type\nc : a\n%synth use : a -> a -> a")
    local, x = encode("x y => x")
    assert len({x, encode("x y => y")[1], encode("x y => c")[1]}) == 3
    reject_graph(local.replace("\nvar 1\n", "\nvar 2\n"))

    # Both occurrences of x shadow the global. The annotation uses
    # the nearest binder, whereas a global read skips both lambdas.
    plan_for("a : type\nx : a\n%synth use : a -> a -> a")
    assert encode("x x => x")[1] == encode("u v => v")[1] != encode("u v => x")[1]

    # The same projections and handlers can require different
    # annotations when a type is explicitly grouped on the right.
    for domain, body in [
        ("a & b & c -o a", "p => fst (fst p)"),
        ("a & (b & c) -o b", "p => fst (snd p)"),
        ("a + a + b -o a + b",
         "s => cases s (p => cases p (x => inl x) (y => inl y)) (z => inr z)"),
        ("a + (a + b) -o a + b",
         "s => cases s (x => inl x) (p => cases p (y => inl y) (z => inr z))"),
    ]:
        plan_for(f"a : type\nb : type\nc : type\n%synth use : {domain}")
        encode(body)

    # The second function may copy its argument. A linear input cannot flow there.
    plan_for("a : type\nb : type\n%synth use : ((a -o b) & (a -> b)) -o a -o b")
    linear, _ = encode("f x => (fst f) x")
    reject_graph(linear.replace("\nfst ", "\nsnd "))

    # Additive arms can use the same inputs in different orders. Neither
    # arm may drop or duplicate a linear input, even if the other is valid.
    pair = "a : type\nb : type\nf : a -o a -o b\ng : a -o b\n%synth use : (1 x y : a) -> b & b"
    source.write_text(pair.replace("(1 ", "("))
    invalid = [compile_term(f"x y => <f x y, {arm}>") for arm in ("g x", "f x x")]
    plan_for(pair)
    xy = boundary("x y => <f x y, f x y>")
    yx = boundary("x y => <f x y, f y x>")
    for graph in invalid:
        reject_graph(graph.replace("\npi w ", "\npi 1 "))
    # Only two same-typed reads in the right arm differ. Replace one
    # read, letting the compact checker reconstruct its downstream sums.
    for bad in [splice_reads(xy, yx), splice_reads(yx, xy)]:
        full.write_text(" ".join(bad) + "\n")
        run(lean, "--link-spine", source, plan, full, reject=True)
        run(lean, "--spine-proof", full, source, reject=True)

    # Direct and expanded reads of a single offer remain distinct,
    # even when both components have the same type.
    plan_for("a : type\n%synth use : (1 p : a & a) -> a & a")
    callers = [encode(body) for body in ("p => p", "p => <fst p, snd p>", "p => <snd p, fst p>")]
    assert len({row for _, row in callers}) == len(callers)
    for graph, row in callers:
        readback(row, expected_graph=graph)
    graph, row = callers[0]
    reject_graph(graph.replace("\npi 1 ", "\narrow 1 "))
    for bad in (row + " 0", row.rsplit(" ", 1)[0], "$values bad"):
        full.write_text(bad)
        run(lean, "--spine-proof", full, source, reject=True)

    # A declaration at the same type as a local is a different slot.
    # Neither caller makes that assumption a closed definition.
    plan_for("a : type\npanel : a & a\n%synth use : (a & a) -> a")
    for body in ("p => snd p", "p => snd panel"):
        graph, row = encode(body)
        readback(row, expected_graph=graph, opaque=True)

    # An unused pair must not be the switch for source-only search.
    for extra in ("", "panel : a & a\n"):
        plan_for(f"a : type\n{extra}%synth use : a -o a")
        graph, row = encode("x => x")
        assert run(lean, "--spine-values", source) == row
        readback(expected_graph=graph, opaque=bool(extra))

    # Recovering a visible body cannot discard an unsupported signature.
    plan_for("a : type\np : nat -> type\n%synth use : (a & a) -o a")
    encode("x => fst x")
    run(lean, "--spine-values", source, reject=True)
    run(lean, "--spine-proof", full, source, reject=True)

    # A cyclic head needs a base. The bounded plan accepts finite
    # applications up to its nesting limit, even though LF goes deeper.
    loop = "a : type\nk : a -o a\n%synth use : a"
    source.write_text(loop)
    run(lean, "--spine-plan", source, reject=True)
    plan_for(loop.replace("%synth", "c : a\n%synth"))
    encode("k (k (k (k c)))")
    compile_term("k (k (k (k (k c))))")
    run(lean, "--spine-values", dag, source, reject=True)

    # Both the chosen global and its unrestricted head can lie
    # beyond rank 255, even beneath a separate linear binder.
    declarations = "".join(f"c{i} : a\n" for i in range(257))
    plan_for(f"a : type\nb : type\n{declarations}f : a -o a -o b\n%synth use : a -o b")
    assert boundary("x => f x c0") != boundary("x => f x c256")

    # With a forced reusable read, even the root's resource total is
    # computed by the plan. Nothing needs to be transmitted.
    plan_for("a : type\n%synth use : a -> a")
    _, empty, _ = prove("singleton", "x => x")
    assert empty.read_text().split() == ["$boundary"]

    # A wide tree of forced reads fits. With two matching binders,
    # a tree of 2,048 reads needs 4,096 private words alone.
    tree = "a"
    for _ in range(9):
        tree = f"({tree} & {tree})"
    plan_for(f"a : type\n%synth use : a -o {tree}")
    twice = f"({tree} & {tree})"
    source.write_text(f"a : type\n%synth use : a -> a -> ({twice} & {twice})")
    run(lean, "--spine-plan", source, reject=True)

    # Later erased binders shift both indices in x's type. They do
    # not occupy positions in the linear permutation.
    plan_for("src : nat -> type -> type\nout : nat -> type -> type\n"
             "send : {0 k : nat} -> {0 t : type} -> src k t -o t -o out k t\n"
             "%synth use : (0 n : nat, 0 a : type, 1 x : src n a, "
             "0 b : type, 0 m : nat, 1 y : a) -> out n a")
    assert encode("n a x b m y => send x y")[1] == record("xy", (2, 1))

    # Conversion alone permits a different erased argument. The
    # source-only plan inferred the literal and has no choice for it.
    families = "p : nat -> type\nq : nat -> type\n"
    plan_for(families + "f : p 3 -o q 3\nk : (0 n : nat) -> p n -o q n\n"
             "%synth use : p 3 -o q 3")
    assert encode("x => f x")[1] != encode("x => k 3 x")[1]
    compile_term("x => k (add 1 2) x")
    run(lean, "--spine-values", dag, source, reject=True)

    # A concrete type has its own header slot. Neither preceding names
    # nor a hidden argument change which type the caller supplies.
    for declarations, ty in [("", "nat"), ("", "int"), ("pear : type\nfruit : type\n", "fruit")]:
        for binder, arg in [("0 b : type.", ty), ("{0 b : type}.", f"{{{ty}}}")]:
            plan_for(declarations + f"%synth use : ({binder} b -o b) -o {ty} -o {ty}")
            graph, row = encode(f"h x => h {arg} x")
            assert readback(expected_graph=graph) == readback(row, expected_graph=graph)

    # The local type shadows a declaration. Reprinting under a fresh
    # name must retain the bound reference in the actual graph.
    plan_for("fruit : type\n%synth use : 0 fruit : type. (0 b : type. b -o b) -o fruit -o fruit")
    graph, row = encode("fruit h x => h fruit x")
    readback(row, expected_graph=graph)

    # One specialization selects leaf first, the other seed. Even
    # when the total demand agrees, words from one cannot open the other.
    plan_for("leaf : type\nseed : type\nfruit : type\n"
             "%synth use : (0 a : type, {0 b : type}. a -o b -o fruit) -o leaf -o seed -o fruit")
    left, xs = encode("f x y => f leaf {seed} x y")
    right, ys = encode("f x y => f seed {leaf} y x")
    assert xs != ys
    readback(xs, expected_graph=left)
    readback(ys, expected_graph=right)
    dag.write_text(left)
    full.write_text(ys)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # Equal function types permit either order. Each projection is
    # chosen separately, and the two additive arms may choose again.
    step = "(p i -o p i) & (p i -o p i)"
    prefix = f"%synth use : 0 i : nat, 1 f g : {step}, 1 x : p i. "
    plan_for(families + prefix + "p i")
    calls = [encode(f"i f g x => {l} {a} ({r} {b} x)")
             for (a, b), l, r in product(("fg", "gf"), ("fst", "snd"), ("fst", "snd"))]
    assert len(set(row for _, row in calls)) == len(calls)
    for graph, row in calls:
        readback(row, expected_graph=graph)
    dag.write_text(calls[0][0])
    full.write_text(calls[1][1])
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    plan_for(families + prefix + "p i & p i")
    graph, row = encode("i f g x => <fst f (snd g x), snd g (fst f x)>")
    readback(row, expected_graph=graph)
    readback()

    # The first branch needs p i. Reading p j instead is ill typed
    # despite the shared family name. A reusable offer has no live slot.
    plan_for(families + "%synth use : 0 i j : nat, "
             "d : (p i -o q j) & ((p j -o q i) & (p j -> q i)), 1 x : p j. q i")
    graph, row = encode("i j d x => fst (snd d) x")
    readback(row, expected_graph=graph)
    reject_graph(graph.replace("\nfst ", "\nsnd "))

    # Applying the selected function pays for both computed-index
    # operands in addition to the function and the ordinary premise.
    function = "((1 k : nat) -> p k -o q k)"
    plan_for(families + f"%synth use : 1 i j : nat, 1 d : {function} & {function}, "
             "1 x : p (add (mul i 2) j). q (add (mul i 2) j)")
    body = "i j d x => fst d (add (mul i 2) j) x"
    graph, row = encode(body)
    readback(row, expected_graph=graph)
    assert row != encode(body.replace("fst", "snd"))[1]

    # An existing direct head keeps its plan. A valid projection alone
    # cannot broaden the public alternatives after publication.
    plan_for(families + "pick : 0 i : nat. p i & p i -o p i\n"
             "%synth use : 0 i : nat, 1 d : p i & p i. p i")
    graph, row = encode("i d => pick i d")
    readback(row, expected_graph=graph, opaque=True)
    compile_term("i d => fst d")
    run(lean, "--spine-values", dag, source, reject=True)

    # Reopen the chosen tree, including the computed visible index
    # before a hidden type. Neither order of the two inputs is preferred.
    plan_for("p : nat -> type -> type\nq : nat -> type -> type\n"
             "seal : 0 k : nat, {0 b : type}. p k b -o p k b -o q k b\n"
             "%synth use : 0 i : nat, 0 a : type, 0 j : nat, "
             "1 x y : p (add (mul i 2) j) a. q (add (mul i 2) j) a")
    head = "i a j x y => seal (add (mul i 2) j) {a} "
    choices = [encode(head + order) for order in ("x y", "y x")]
    for graph, row in choices:
        readback(row, expected_graph=graph, opaque=True)
    dag.write_text(choices[0][0])
    full.write_text(choices[1][1])
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    full.write_text(choices[1][1].rstrip() + " 0")
    run(lean, "--spine-proof", full, source, reject=True)

    # A closed subtree folded by the plan is printed as stored. The
    # definitionally equal expanded graph cannot stand in for it.
    plan_for(families + "seal : {0 k : nat}. p k -o q k\n"
             "%synth use : 0 i : nat, 1 x : p (add i (add 1 1)). q (add i (add 1 1))")
    graph, row = encode("i x => seal {add i 2} x")
    assert readback(opaque=True) == readback(row, expected_graph=graph, opaque=True)
    compile_term("i x => seal {add i (add 1 1)} x")
    run(lean, "--spine-values", dag, source, reject=True)

    # Instantiating t at nat turns the ordinary argument of k into a
    # nondependent natural input. Its producer still spends x once.
    plan_for("a : type\np : type -> type\nk : (0 t : type) -> t -o p t\n"
             "c : a -o nat\n%synth use : a -o p nat")
    encode("x => k nat (c x)")

    # The result leaves the erased index open. Both literals in the
    # type yield partial applications, each with its own exact graph.
    plan_for(families + "k : (0 n : nat) -> p 3 -o q 0\n%synth use : p 3 -o q 0")
    choices = [encode(body) for body in ("k 0", "k 3", "x => k 0 x", "x => k 3 x")]
    # Rust offers both exact applications, alongside expanded terms.
    # Compare graphs directly so neither solver's traversal order matters.
    rows = run(no, "--bit-depth", "4", source).splitlines()
    assert "unresolved" in rows
    graphs = [run(no, "--proof-graph", "--range", "--bits", row.split()[0], source)
              for row in rows if ") use = " in row]
    for graph, _ in choices:
        assert graphs.count(graph) == 1
    check_openings(choices)
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    readback(relative=True)
    # Adding lambdas cannot introduce a fresh numeral.
    for body in ("k 1", "x => k 1 x"):
        outside_plan(body, *(row for _, row in choices))

    # Each initial segment of the residual telescope has its own
    # caller. Preserve erased, linear and unrestricted fields in order.
    plan_for(families + "k : (0 n : nat) -> (0 unused : p 3) -> p 3 -o p 3 -> q 0\n"
             "%synth use : (0 unused : p 3) -> p 3 -o p 3 -> q 0")
    choices = [encode(body) for body in (
        "k 0", "x => k 0 x", "x y => k 0 x y", "x y z => k 0 x y z")]
    check_openings(choices)
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)

    # The original partial application depends on an earlier selection.
    # Its expanded form must require exactly the same conversion.
    plan_for("a : type\nx : a\ny : a\np : a -> type\npy : p y\nu : type\nv : type\n"
             "k : {0 s : a}. p s -> u -o v\n%synth sel : a\n%synth use : u -o v\n")
    choices = []
    for body in ("k {sel} py", "x => k {sel} py x"):
        graph, row = selected_graph("sel = y\nuse = " + body + "\n")
        readback(row, relative=True, expected_graph=graph)
        choices.append((graph, row))
        term.write_text("sel = x\nuse = " + body + "\n")
        run(check, "--compile-proof", term, source, reject=True)
    check_openings(choices)

    # The callback keeps its own binder inside the new introduction.
    # The actual applied comparison still bounds the hidden index.
    plan_for("u : type\nv : type\nx : u\n"
             "k : {0 n : nat}, {0 f : u -o u}. lt n 3 -> u -o v\n%synth use : u -o v\n")
    choices = [encode(f"a => k {{2}} {{b => {body}}} decide a") for body in ("b", "x")]
    check_openings(choices)
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)

    # Widening every short application would exceed the layout.
    # Keep both ends of the existing row along with each numeric choice.
    plan_for(families + "".join(f"k{i} : (0 n : nat) -> p 3 -o q 0\n"
                                for i in range(800)) + "%synth use : p 3 -o q 0")
    for body in ("k0 0", "k0 3", "k799 0", "k799 3"):
        graph, row = encode(body)
        readback(row, relative=True, expected_graph=graph)

    # A choice can fill the entire proof, with no linear inputs. Both
    # openings link to the plan. Only the first opens its commitment.
    plan_for("p : nat -> type\nx : p 0\ny : p 0\n%synth use : p 0")
    _, first, (pin, nonce, claim, proof) = prove("constant", "x")
    assert first.read_text().split() == ["$boundary", "0", "1"]
    assert encode("y")[1].split() == ["$values", "1", "0"]
    run(replay, "--verify-projection", pin, plan, full, nonce, claim, proof, reject=True)

    # A generated case declaration does not turn two constructors
    # with the same type into the same choice.
    plan_for("%data tag : type -> type where\n"
             "  left : (0 t : type) -> t -o tag t\n"
             "  right : (0 t : type) -> t -o tag t\n"
             "%synth use : (0 a : type) -> a -o tag a")
    assert encode("a x => left a x")[1] != encode("a x => right a x")[1]

    # The generated ordinary eliminator is a checked source object.
    # Its result type comes from the goal, its other erased arguments
    # from the exposed subject. Both live arguments recover their ranks.
    data = ("a : type\n"
            "q : nat -> type\n"
            "%data box : nat -> type where\n"
            "  wrap : a -o box 3\n")
    plan_for(data + "%synth use : box 3 -o (a -o q 5) -o q 5")
    graph, short, _ = prove("case", "x h => box_case {q 5} {3} x h")
    assert short.read_text() == record("xh", (2, 1), compact=True)
    reject_graph(swap_arguments(graph, 1, 2))
    compile_term("x h => box_case {q 5} {add 1 2} x h")
    run(lean, "--spine-values", dag, source, reject=True)

    plan_for(data + "%synth use : (0 n : nat, 0 t : type, "
             "1 x : box n, 1 h : a -o t) -> t")
    encode("n t x h => box_case {t} {n} x h")
    plan_for("a : type\n"
             "q : nat -> type\n"
             "%data box : nat -> type -> type where\n"
             "  wrap : a -o box 3 a\n"
             "%synth use : box 3 a -o (a -o q 5) -o q 5")
    encode("x h => box_case {q 5} {3} {a} x h")

    # At a closed index the constant and identity motive would give
    # the very same fibers. Distinct-variable abstraction is unavailable.
    plan_for(data + "%synth use : box 3 -o (a -o q 3) -o q 3")
    encode("x h => box_case {q 3} {3} x h")
    compile_term("x h => box_caseDep (i b => q i) {3} x h")
    run(lean, "--spine-values", dag, source, reject=True)

    # A projected product follows the earlier family's generated slots.
    # The subject exposes a and b, the handler fixes the reversed fiber,
    # and m remains an outer variable under both formals.
    point = ("p : nat -> nat -> nat -> type\n"
             "%data point : nat -> nat -> type where\n"
             "  origin : point 0 1\n")
    indexed = "%synth use : (0 m a b : nat) -> point a b -o "
    body = "m a b x h => point_caseDep (i j s => p m j i) {a} {b} x h"
    plan_for(data + point + indexed + "p m 1 0 -o p m b a")
    graph, short, _ = prove("projected", body)
    assert short.read_text() == record("xh", (2, 1), compact=True)
    reject_graph(swap_arguments(graph, 1, 2))
    reject_graph(graph.replace("const point_caseDep ", "const point_ind "))
    plan_for(point + "mark : (0 m : nat) -> p m 1 0\n" + indexed + "p m b a")
    method = "m a b x => point_caseDep (i j s => p m j i) {a} {b} x (mark m)"
    assert boundary(method) != boundary(method.replace("_caseDep", "_ind"))

    # The same operator can require two different abstractions in a
    # single application. Exchanging them preserves every input type.
    plan_for(point + "result : nat -> nat -> nat -> type\n"
             "join : (0 m a b : nat) -> p m b a -o p m b a -o result m a b\n"
             "%synth use : (0 m a b : nat) -> point a b -o point b a -o "
             "p m 1 0 -o p m 0 1 -o result m a b")
    left = "(point_caseDep (i j s => p m j i) {a} {b} x h)"
    right = "(point_caseDep (i j s => p m i j) {b} {a} y k)"
    join = "m a b x y h k => join m a b"
    assert boundary(f"{join} {left} {right}") != boundary(f"{join} {right} {left}")

    # Both choices are valid at the same subject, handler and goal.
    # The graph independently determines which declaration it used.
    plan_for(data + "%synth use : (0 n : nat) -> box n -o (a -o q 9) -o q 9")
    ordinary = boundary("n x h => box_case {q 9} {n} x h")
    projected = boundary("n x h => box_caseDep (i s => q 9) {n} x h")
    assert ordinary != projected and ordinary[3:] == projected[3:]

    # The generic telescope handles a user-declared motive too. The
    # declaration has no erased subject binder in its motive argument.
    plan_for("q : nat -> type\ntoken : nat -> type\n"
             "k : (0 p : nat -> type, 0 n : nat) -> token n -o p n\n"
             "%synth use : (0 n : nat) -> token n -o q n")
    encode("n x => k (i => q i) n x")
    compile_term("n x => k (i => q n) n x")
    run(lean, "--spine-values", dag, source, reject=True)

    # The projected type alone would fit here. Its raw declaration
    # still requires a motive with a final erased subject binder.
    product_ty = "(0 p : nat -> type, 0 n : nat) -> box n -o (a -o p 3) -o p n"
    demand = (f"take : (0 t : nat) -> ({product_ty}) -o box t -o q t\n"
              "%synth use : (0 t : nat) -> box t -o q t")
    source.write_text(data + demand)
    term.write_text("use = t x => take t box_caseDep x")
    run(check, "--compile-proof", term, source, reject=True)
    # The full lambda supplies the missing binder and a checked motive.
    wrapper = "t x => take t (p n y h => box_caseDep (i b => p i) {n} y h) x"
    plan_for(data + demand)
    encode(wrapper)
    plan_for(data + f"legal : {product_ty}\n" + demand)
    assert boundary("t x => take t legal x") != boundary(wrapper)

    # The subject exposes the two erased parameters. Each method
    # introduces a type, a natural and a family. Its field types
    # can become arguments to sink in either order.
    packet = ("%data packet : nat -> type -> type where\n"
              "  pack : (0 t : type, 0 i : nat, 0 p : nat -> type) -> "
              "p i -o t -o packet i t\n")
    query = "%synth use : (0 n : nat, 0 b : type) -> packet n b -o "
    start = "n b x => packet_case {o} {n} {b} x (t i p u v => "
    plan_for("o : type\nsink : (0 a b : type) -> a -o b -o o\n" + packet + query + "o")
    _, left, _ = prove("method", start + "sink (p i) t u v)")
    assert left.read_text().split() != boundary(start + "sink t (p i) v u)")

    # cell i t fixes both arguments independently of the hidden
    # family. Its actual application exposes p i. Capturing i instead
    # of abstracting it gives the same instance but different evidence.
    sink = "o : type\nsink : (0 t : type, 0 p : nat -> type, 0 i : nat) -> "
    tagged = packet.replace("p i -o", "cell i t -o p i -o")
    plan_for("cell : nat -> type -> type\n" + sink + "cell i t -o p i -o t -o o\n" +
             tagged + query + "o")
    call = start.replace("p u v", "p e u v") + "sink t (j => p j) i e u v)"
    prove("anchored", call)
    compile_term(call.replace("j => p j", "j => p i"))
    run(lean, "--spine-values", dag, source, reject=True)

    # With no independent occurrence of i, the planner cannot tell
    # which lexical natural to abstract.
    source.write_text(sink + "p i -o t -o o\n" + packet + query + "o")
    compile_term(start + "sink t (j => p j) i u v)")
    run(lean, "--spine-plan", source, reject=True)

    # Each side of the family binder can contain both erased and
    # ordinary operands. Both exposed instances remain distinguishable.
    plan_for("o : type\ntag : nat -> type\n"
             "sink : (0 i : nat, 1 e : tag i, 0 f : nat -> type, 0 t : type) -> f i -o t -o o\n"
             "%synth use : (0 n : nat, 0 p q : nat -> type) -> tag n -o p n -o q n -o o")
    left = boundary("n p q e x y => sink n e (j => p j) (q n) x y")
    right = boundary("n p q e x y => sink n e (j => q j) (p n) y x")
    assert left != right

    # Reordering the two lexical inputs changes both the motive and
    # the addresses that witness it. Swapping only the indices fails.
    plan_for("cell : nat -> type -> type\no : type\n"
             "sink : (0 t : type, 0 p : nat -> nat -> type, 0 i j : nat) -> "
             "cell i t -o cell j t -o p j i -o t -o o\n"
             "%synth use : (0 n m : nat, 0 b : type, 0 q : nat -> nat -> type) -> "
             "cell n b -o cell m b -o q n m -o b -o o")
    invoke = "n m b q x y z r => sink b "
    graph, first = encode(invoke + "(i j => q j i) n m x y z r")
    assert first != encode(invoke + "(i j => q i j) m n y x z r")[1]
    reject_graph(swap_arguments(graph, 2, 3))

    # The only c is already required by g. A method needing that
    # same c cannot prevent the local p 3 from determining i.
    plan_for("c : nat -> type\np : nat -> type\nq : nat -> type\n"
             "identity : (0 t : type) -> t -o t\n"
             "f : (0 m : nat -> type, 0 j : nat) -> c j -o m j -o p 0\n"
             "g : (0 j : nat, 1 i : nat) -> p i -o c j -o q j\n"
             "%synth use : (0 n : nat) -> p 3 -o c n -o q n")
    encode("n x y => g n 3 x y")

    # With a spare c, both choices of its original address work.
    plan_for("c : nat -> type\np : nat -> type\nq : nat -> type\nd : nat -> type\n"
             "f : (0 m : nat -> type, 0 j : nat) -> c j -o m j -o p j\n"
             "g : (1 i : nat) -> p i -o c i -o q 0\n"
             "%synth use : (1 n : nat) -> c n -o c n -o d n -o q 0")
    assert len({tuple(boundary(f"n x y z => g n (f (k => d k) n {a} z) {b}"))
                for a, b in permutations("xy")}) == 2

    # An entire rigid marker class determines the hidden tuple up
    # to order. The family has to reverse that permutation. Moving
    # the declaration arguments preserves all physical addresses.
    def symmetric(n, order, capture=False):
        names = lambda x, js=range(n): " ".join(f"{x}{j}" for j in js)
        kind = "nat -> " * n + "type"
        fields = lambda x: "".join(f"tag {x}{j} -o " for j in range(n))
        plan_for(f"tag : nat -> type\no : type\nsink : (0 f : {kind}, "
                 f"0 {names('i')} : nat) -> {fields('i')}f {names('i')} -o o\n"
                 f"%synth use : (0 {names('n')} : nat, 0 p : {kind}) -> "
                 f"{fields('n')}p {names('n')} -o o")
        inverse = [order.index(i) for i in range(n)]
        args = names("n") if capture else names("a", inverse)
        return (f"{names('n')} p {names('x')} y => sink ({names('a')} => p {args}) "
                f"{names('n', order)} {names('x', order)} y")

    n = 5
    order = (1, 3, 0, 2, 4)
    graph, short, _ = prove("symmetric", symmetric(n, order))
    first = short.read_text().split()
    other = boundary(symmetric(n, tuple(reversed(order))))
    assert first != other and first[-2*(n+1):] == other[-2*(n+1):]
    reject_graph(swap_arguments(graph, 1, 2))
    compile_term(symmetric(n, order, capture=True))
    run(lean, "--spine-values", dag, source, reject=True)
    encode(symmetric(32, tuple(range(31, -1, -1))))

    def check_payload_position():
        # Specializing f to nat inserts a genuine natural binder. All
        # later markers must retain their original lexical positions.
        for slot in range(6):
            fields = [f"tag {i}" for i in "ijklm"]
            fields.insert(slot, "f i j k l m")
            plan_for("tag : nat -> type\no : type\n"
                     "sink : (0 f : nat -> nat -> nat -> nat -> nat -> type, 0 i j k l m : nat) -> "
                     + " -o ".join(fields) + " -o o\n"
                     "%synth use : (0 a b c d e : nat) -> "
                     "tag a -o tag b -o tag c -o tag d -o tag e -o nat -o o")
            args = list("vwzyx")
            args.insert(slot, "n")
            body = "a b c d e x y z w v n => sink (i j k l m => nat) e d c b a " + " ".join(args)
            graph, _ = encode(body)
            opening = run(replay, "--boundary", plan, full).split()
            weights = [2, 4, 8, 16, 32]
            weights.insert(slot, 1)
            assert opening[-12:] == record(range(6), weights, compact=True).split()[1:]
            if slot == 2:
                reject_graph(swap_arguments(graph, 6 + slot, 7 + slot))

        # A second occurrence inserts a second binder. The marker
        # after both still reads c. Exchanging the two naturals leaves
        # all five marker arguments in their declared positions.
        plan_for("tag : nat -> type\no : type\n"
                 "sink : (0 f : nat -> nat -> nat -> nat -> nat -> type, 0 i j k l m : nat) -> "
                 "f i j k l m -o tag i -o tag j -o f i j k l m -o tag k -o tag l -o tag m -o o\n"
                 "%synth use : (0 a b c d e : nat) -> "
                 "tag a -o tag b -o tag c -o tag d -o tag e -o nat -o nat -o o")
        start = "a b c d e x y z w v u t => sink (i j k l m => nat) e d c b a "
        for left, right in permutations("ut"):
            first, second = (2, 1) if left == "u" else (1, 2)
            weights = (first, 4, 8, second, 16, 32, 64)
            opening = boundary(start + f"{left} v w {right} z y x")
            assert opening[-14:] == record("nABnCDE", weights, compact=True).split()[1:]

        # Swapping both observed indices changes the payload. The
        # general matcher preserves both possible family bodies here.
        plan_for("tag : nat -> type\no : type\nk : (0 f : nat -> nat -> type, 0 i j : nat) -> "
                 "f i j -o tag i -o f j i -o tag j -o o\n"
                 "%synth use : (0 n m : nat, 0 p : nat -> nat -> type) -> "
                 "tag n -o tag m -o p n m -o p m n -o o")
        start = "n m p x y a b => k "
        assert boundary(start + "(i j => p i j) n m a x b y") != \
            boundary(start + "(i j => p j i) n m b x a y")

    check_payload_position()

    # The last three indices carry both tag and flag. Neither tag
    # alone nor a count of attached keys describes the legal orders.
    # Interleave the markers and leave a gap between lexical indices.
    plan_for("tag : nat -> type\nflag : nat -> type\no : type\n"
             "sink : (0 f : nat -> nat -> nat -> nat -> nat -> type, 0 i j k l m : nat) -> "
             "flag m -o tag j -o tag l -o flag k -o tag k -o tag i -o flag l -o tag m -o "
             "f i j k l m -o o\n"
             "%synth use : (0 n0 n1 : nat, skip : nat, 0 n2 n3 n4 : nat, "
             "0 p : nat -> nat -> nat -> nat -> nat -> type) -> "
             "tag n0 -o tag n1 -o tag n2 -o tag n3 -o tag n4 -o flag n2 -o flag n3 -o flag n4 -o "
             "p n0 n1 n2 n3 n4 -o o")
    prefix = "n0 n1 skip n2 n3 n4 p x0 x1 x2 x3 x4 h2 h3 h4 y => sink "

    def overlap(order):
        args = " ".join(f"n{j}" for j in order)
        inverse = " ".join(f"a{order.index(j)}" for j in range(5))
        i, j, k, l, m = order
        return (prefix + f"(a0 a1 a2 a3 a4 => p {inverse}) {args} "
                f"h{m} x{j} x{l} h{k} x{k} x{i} h{l} x{m} y")

    orders = [u + v for u in permutations(range(2)) for v in permutations(range(2, 5))]
    graph, short, _ = prove("overlap", overlap(orders[-1]))
    records = [boundary(overlap(order)) for order in orders]
    assert len({tuple(r[1:7]) for r in records}) == len(orders)
    assert all(r[7:] == records[0][7:] for r in records)
    reject_graph(swap_arguments(graph, 1, 3))
    compile_term(overlap(orders[0]).replace("p a0 a1 a2 a3 a4", "p n0 n1 n2 n3 n4"))
    run(lean, "--spine-values", dag, source, reject=True)

    # The two occurrences of tag j can exchange physical inputs
    # regardless of which index plays j. Equal numbers of markers
    # attached to different families still demand different labels.
    plan_for("tag : nat -> type\nflag : nat -> type\no : type\n"
             "k : (0 f : nat -> nat -> nat -> type, 0 i j l : nat) -> "
             "tag i -o flag i -o tag j -o tag j -o tag l -o tag l -o f i j l -o o\n"
             "%synth use : (0 a b c : nat, 0 p : nat -> nat -> nat -> type) -> "
             "tag a -o flag a -o tag b -o tag b -o tag c -o tag c -o p a b c -o o")
    records = set()
    for bx, cx in product(permutations("uv"), permutations("rs")):
        left, right = " ".join(bx), " ".join(cx)
        for f, args, inputs in [("j l", "b c", f"{left} {right}"), ("l j", "c b", f"{right} {left}")]:
            records.add(tuple(boundary("a b c p x y u v r s z => "
                                       f"k (i j l => p i {f}) a {args} x y {inputs} z")))
    assert len(records) == 8

    def check_payload_choices():
        # Two distinct motive instances can spend exactly the same inputs.
        # Their erased arguments restore the original payload, even when
        # the corresponding physical input is used by a sibling instead.
        signature = ("tag : nat -> type\np : nat -> type\nq : nat -> type\n"
                     "o : type\nr : nat -> type\n"
                     "up : (0 n : nat) -> p n\nuq : (0 n : nat) -> q n\n"
                     "sink : (0 f : nat -> nat -> nat -> nat -> nat -> type, 0 i j k l m : nat) -> "
                     "tag i -o tag j -o tag k -o tag l -o tag m -o f i j k l m -o o\n"
                     "join : (0 n : nat) -> o -o p n -o q n -o r n\n"
                     "%synth use : (0 a b c d e : nat) -> "
                     "tag a -o tag b -o tag c -o tag d -o tag e -o p a -o q a -o r a")
        plan_for(signature)
        prefix = "a b c d e x y z w t u v => join a "
        hidden = "sink (i j k l m => {} m) e d c b a t w z y x "
        first = hidden.format("p") + "(up a)"
        second = hidden.format("q") + "(uq a)"
        choices = [f"({first}) u v", f"({second}) u v",
                   f"({hidden.format('p')}u) (up a) v", f"({hidden.format('q')}v) u (uq a)"]
        assert len({tuple(boundary(prefix + body)) for body in choices}) == 4
        compile_term(prefix + choices[0].replace("p m", "p a"))
        run(lean, "--spine-values", dag, source, reject=True)

        # An additive sibling can independently choose both the instance
        # and the erased order while sharing the original marker addresses.
        plan_for(signature.replace("o -o p n", "(o & o) -o p n"))
        second = "sink (i j k l m => q i) a b c d e x y z w t (uq a)"
        assert len({tuple(boundary(prefix + f"<{x}, {y}> u v"))
                    for x, y in product([first, second], repeat=2)}) == 4

    check_payload_choices()

    # An ordinary declaration may solve the same goal. All three
    # forms coexist under one choice of head and its own subchoices.
    symmetric_head = ("tag : nat -> type\no : type\np : nat -> nat -> type\n"
                      "sink : (0 f : nat -> nat -> type, 0 i j : nat) -> "
                      "tag i -o tag j -o f i j -o o\n")
    plan_for(symmetric_head + "plain : (0 n m : nat) -> tag n -o tag m -o p n m -o o\n"
             "%synth use : (0 n m : nat) -> tag n -o tag m -o p n m -o o")
    assert len({tuple(boundary("n m x y z => " + term)) for term in
                ("plain n m x y z", "sink (i j => p i j) n m x y z",
                 "sink (i j => p j i) m n y x z")}) == 3

    # Either the payload or its sibling can use the sole local v.
    # This choice is independent of the order of the two markers.
    plan_for(symmetric_head + "v : type\nr : type\nz : v\njoin : o -o v -o r\n"
             "%synth use : (0 n m : nat) -> tag n -o tag m -o v -o r")
    assert len({tuple(boundary(f"n m x y a => join (sink (i j => v) {args} {left}) {right}"))
                for args in ("n m x y", "m n y x") for left, right in permutations("az")}) == 4

    # Two sibling positions require tag e and tag a. Reserving the
    # counts leaves a complete orbit and both physical copies of a
    # remain eligible for either role, in either erased order.
    plan_for("tag : nat -> type\no : type\nr : nat -> nat -> type\n"
             "k : (0 f : nat -> nat -> nat -> nat -> type, 0 i j u v : nat) -> "
             "tag i -o tag j -o tag u -o tag v -o f i j u v -o o\n"
             "join : (0 i j : nat) -> tag i -o o -o tag j -o r i j\n"
             "%synth use : (0 a b c d e : nat, 0 p : nat -> nat -> nat -> nat -> type) -> "
             "tag a -o tag b -o tag c -o tag d -o tag e -o tag a -o p a b c d -o r e a")
    records = set()
    for x, t in permutations("xt"):
        for call in [f"(i j u v => p i j u v) a b c d {x} y z w",
                     f"(i j u v => p v u j i) d c b a w z y {x}"]:
            records.add(tuple(boundary("a b c d e p x y z w s t q => "
                                       f"join e a s (k {call} q) {t}")))
    assert len(records) == 4

    # A closed leaf makes the minimum zero. Either the sibling or
    # the marker premise can supply the one actual read of x.
    plan_for(symmetric_head + "fresh : (0 n : nat) -> tag n\n"
             "out : nat -> type\njoin : (0 n : nat) -> o -o tag n -o out n\n"
             "%synth use : (0 n m : nat) -> tag n -o tag m -o p n m -o out n")
    assert len({tuple(boundary(f"n m x y z => join n (sink (i j => p i j) n m {a} y z) {b}"))
                for a, b in permutations(["x", "(fresh n)"])}) == 2

    # A distinct extra marker can go to a sibling. Duplicate
    # formals alone still cannot identify a unique abstraction.
    plan_for(symmetric_head + "out : nat -> type\nuseBoth : (0 j : nat) -> o -o tag j -o out j\n"
             "%synth use : (0 n m c : nat) -> tag n -o tag m -o tag c -o p n m -o out c")
    encode("n m c x y u z => useBoth c (sink (i j => p j i) m n y x z) u")
    # The repeated index does not determine an abstraction. Both
    # the explicit family and its eta expansion are legal callers.
    plan_for(symmetric_head + "%synth use : (0 n : nat) -> tag n -o tag n -o p n n -o o")
    distinguish_callers("n x y z => sink p n n x y z",
                        "n x y z => sink (i j => p i j) n n x y z")

    def check_marker_producers():
        # A generated proof and a local read can trade places. Even
        # the last family instance can come from this same observation.
        # Only flag requires a separate local marker on each occurrence.
        sig = ("tag : nat -> type\nflag : nat -> type\no : type\n"
               "fresh : (0 i : nat) -> tag i\n")
        plan_for(sig + "k : (0 f : nat -> nat -> nat -> nat -> nat -> type, 0 i j s l m : nat) -> "
                 "tag i -o tag j -o tag s -o tag l -o tag m -o flag i -o flag s -o f i j s l m -o o\n"
                 "%synth use : (0 a b c d e : nat) -> tag a -o tag b -o tag c -o tag d -o tag e -o "
                 "flag a -o flag c -o o")
        start = "a b c d e x y z u v g h => k (i j s l m => tag "
        records = set()
        for lhs, rhs in permutations(["x", "(fresh a)"]):
            for args in [f"i) a b c d e {lhs} y z u v g h", f"s) c e a d b z v {lhs} u y h g"]:
                records.add(tuple(boundary(start + args + " " + rhs)))
        assert len(records) == 4
        compile_term(start + "a) a b c d e x y z u v g h (fresh a)")
        run(lean, "--spine-values", dag, source, reject=True)

        # Reusing the first example twice does not give a common
        # exchange of ports. Keep both concrete specialized orders.
        plan_for(sig + "k : (0 f : nat -> nat -> type, 0 i j : nat) -> "
                 "tag i -o tag i -o tag j -o f i j -o o\n"
                 "%synth use : (0 a b : nat, 0 p : nat -> nat -> type) -> tag a -o tag b -o p a b -o o")
        start = "a b p x y z => k "
        assert boundary(start + "(i j => p i j) a b x (fresh a) y z") != \
            boundary(start + "(i j => p j i) b a y (fresh b) x z")

        # A provider alone does not choose the second observation.
        source.write_text(sig + "k : (0 f : nat -> nat -> type, 0 i j : nat) -> "
                          "tag i -o tag j -o f i j -o o\n%synth use : (0 a b : nat) -> tag a -o o")
        compile_term("a b x => k (i j => tag i) a b x (fresh b) (fresh a)")
        run(lean, "--spine-plan", source, reject=True)

    check_marker_producers()

    def check_remaining_markers():
        # No label outside the marker family supplies the payload.
        # Any of the five names can stay ambient in the motive while
        # the four others become its ordered formals.
        head = ("tag : nat -> type\no : type\n"
                "k : (0 f : nat -> nat -> nat -> nat -> type, 0 i j l m : nat) -> "
                "f i j l m -o tag i -o tag j -o tag l -o tag m -o o\n")
        goal = ("%synth use : (0 a b c d e : nat) -> "
                "tag a -o tag b -o tag c -o tag d -o tag e -o o")
        plan_for(head + goal)
        start = "a b c d e x y z u v => k (i j l m => tag "
        choices = set()
        for name, address in zip("abcde", "xyzuv"):
            slots = " ".join("abcde".replace(name, ""))
            args = " ".join("xyzuv".replace(address, ""))
            choices.add(tuple(boundary(start + f"{name}) {slots} {address} {args}")))
        assert len(choices) == 5

        # An observed name needs a formal reference. The payload
        # and its marker can still exchange the two physical reads.
        plan_for(head + goal.replace("tag e", "tag a"))
        assert len({tuple(boundary(start + f"i) a b c d {x} {v} y z u"))
                    for x, v in permutations("xv")}) == 2
        compile_term(start + "a) a b c d x v y z u")
        run(lean, "--spine-values", dag, source, reject=True)

        # Two samples need two remaining copies of the same type.
        both = head.replace("tag j -o tag l", "tag j -o f i j l m -o tag l")
        plan_for(both + goal.replace("tag e -o", "tag e -o tag e -o"))
        first = "a b c d e x y z u v w => k (i j l m => tag e) a b c d "
        assert len({tuple(boundary(first + f"{v} x y {w} z u")) for v, w in permutations("vw")}) == 2
        source.write_text(both + goal.replace("d e :", "d e s :").replace("tag e -o", "tag e -o tag s -o"))
        run(lean, "--spine-plan", source, reject=True)

    check_remaining_markers()

    def check_observed_tuple():
        # The marker order is b d a c e. The family sees only e d.
        # Its body must abstract those names and keep a b c ambient.
        sig = ("tag : nat -> type\no : type\n"
               "k : (0 f : nat -> nat -> type, 0 i j l m n : nat) -> "
               "tag i -o tag j -o f n j -o tag l -o tag m -o tag n -o o\n")
        plan_for(sig + "%synth use : (0 a b c d e : nat, "
                 "0 p : nat -> nat -> nat -> nat -> nat -> type) -> "
                 "tag a -o tag b -o tag c -o tag d -o tag e -o p a b c d e -o o")
        term = "a b c d e p x y z w v q => k (s t => p a b c t s) b d a c e y w q x z v"
        encode(term)
        compile_term(term.replace("c t s", "c d s"))
        run(lean, "--spine-values", dag, source, reject=True)

        # The same two positions also identify the payload when all
        # choices draw the same local addresses. Fresh may fill either
        # occurrence of the selected tag.
        fresh = ("fresh : (0 i : nat) -> tag i\n%synth use : (0 a b c d e : nat) -> "
                 "tag a -o tag b -o tag c -o tag d -o tag e -o o")
        plan_for(sig + fresh)
        start = "a b c d e x y z w v => k "
        bodies = ["(s t => tag s) a b c d e x y v z w (fresh e)",
                  "(s t => tag t) a b c d e x y (fresh b) z w v",
                  "(s t => tag a) a b c d e (fresh a) y x z w v"]
        assert len({tuple(boundary(start + body)) for body in bodies}) == 3
        compile_term(start + bodies[0].replace("tag s", "tag e"))
        run(lean, "--spine-values", dag, source, reject=True)

        # Repeating a position alone cannot identify the body.
        source.write_text(sig.replace("f n j", "f n n") + fresh)
        compile_term(start + bodies[0])
        run(lean, "--spine-plan", source, reject=True)

    check_observed_tuple()

    def check_observation_agreement():
        # Only the flagged slot reaches the payload. All other names
        # may exchange, including the two at the differing arguments.
        sig = ("tag : nat -> type\nflag : nat -> type\no : type\np : nat -> nat -> type\n"
               "k : (0 f : nat -> nat -> type, 0 i j l m n : nat) -> "
               "tag i -o tag j -o tag l -o tag m -o tag n -o f i j -o flag i -o f i n -o o\n")
        plan_for(sig + "%synth use : (0 a b c d e z : nat) -> "
                 "tag a -o tag b -o tag c -o tag d -o tag e -o flag a -o p a z -o p a z -o o")
        start = "a b c d e z x y u v w g h q => k (s t => p s z) "
        assert len({tuple(boundary(start + args + f" {h} g {q}"))
                    for args in ["a b c d e x y u v w", "a e d c b x w v u y"]
                    for h, q in permutations("hq")}) == 4
        compile_term(start.replace("p s z", "p a z") + "a b c d e x y u v w h g q")
        run(lean, "--spine-values", dag, source, reject=True)

        # Seeing the same payload at one order is insufficient. In
        # another order c can reach the changed position. This body
        # remains canonical at the second observation only.
        short = sig.replace("m n : nat", "m : nat").replace("tag n -o ", "").replace("f i n", "f i m")
        plan_for(short + "%synth use : (0 a b c d z : nat) -> "
                 "tag a -o tag b -o tag c -o tag d -o flag a -o p c z -o p c z -o o")
        encode("a b c d z x y u v g h q => k (s t => p c z) a c b d x u y v h g q")

        # Different tuples can leave different rigid labels. Removing
        # two copies of one payload in advance would lose both terms.
        plan_for("tag : nat -> type\no : type\nk : (0 f : nat -> nat -> type, 0 i j : nat) -> "
                 "tag i -o f i j -o tag j -o f j i -o o\n"
                 "%synth use : (0 a b : nat) -> tag a -o tag a -o tag b -o tag b -o o")
        start = "a b x u y v => k "
        assert boundary(start + "(i j => tag i) a b x u y v") != \
            boundary(start + "(i j => tag j) a b x v y u")

    check_observation_agreement()

    def check_forced_positions():
        # The second arguments at j and n must be b and e in one
        # of the two orders. The other unflagged names can exchange.
        sig = ("tag : nat -> type\nflag : nat -> type\no : type\np : nat -> nat -> type\n"
               "k : (0 f : nat -> nat -> type, 0 i j l m n : nat) -> "
               "tag i -o tag j -o tag l -o tag m -o tag n -o f i j -o flag i -o f i n -o o\n")
        header = "%synth use : (0 a b c d e z : nat)"
        goal = ("tag a -o tag b -o tag c -o tag d -o tag e -o "
                "flag a -o p b z -o p e z -o o")
        plan_for(sig + f"{header} -> {goal}")
        start = "a b c d e z x y u v w g h q => k (s t => p t z) "
        records = [tuple(boundary(start + args)) for args in
                   ["a b c d e x y u v w h g q", "a b d c e x y v u w h g q",
                    "a e c d b x w u v y q g h", "a e d c b x w v u y q g h"]]
        assert len(set(records)) == 4
        # The flag cannot occupy either forced position. Losing this
        # declaration leaves any other applicable head available.
        blocked = goal.replace("flag a", "flag b")
        source.write_text(sig + f"{header} -> {blocked}")
        run(lean, "--spine-plan", source, reject=True)
        plan_for(sig + f"{header[:-1]}, direct : {blocked}) -> {blocked}")
        encode("a b c d e z direct x y u v w g h q => direct x y u v w g h q")

        # Both input types contain b and e. Only the places where
        # these names occur distinguish them. Either body can use
        # either marker order when the source also swaps j and n.
        swap = sig.replace("f i j", "f j n").replace("f i n", "f n j")
        pair = goal.replace("p b z", "p b e").replace("p e z", "p e b")
        plan_for(swap + f"{header} -> {pair}")
        start = "a b c d e z x y u v w g h q => k "
        records = set()
        for order, left, right in [("a b c d e x y u v w", "h", "q"),
                                   ("a e c d b x w u v y", "q", "h")]:
            for body, l, r in [("p s t", left, right), ("p t s", right, left)]:
                records.add(tuple(boundary(start + f"(s t => {body}) {order} {l} g {r}")))
        assert len(records) == 4

        # One-way substitution collapses two names. Only the
        # uncollapsed observation determines the canonical body.
        # Either type order can use that observation.
        plan_for("tag : nat -> type\nflag : nat -> type\no : type\np : nat -> nat -> type\n"
                 "k : (0 f : nat -> nat -> type, 0 i j l : nat) -> "
                 "tag i -o tag j -o tag l -o f i j -o flag i -o f i l -o o\n"
                 "%synth use : (0 a b c : nat) -> tag a -o tag b -o tag c -o "
                 "flag a -o p b c -o p c c -o o")
        start = "a b c x y z g h q => k (s t => p t c) "
        assert boundary(start + "a b c x y z h g q") != boundary(start + "a c b x z y q g h")

    check_forced_positions()

    def check_connected_positions():
        base = ("tag : nat -> type\np : nat -> nat -> type\no : type\n"
                "k : (0 f : nat -> nat -> type, 0 i j l m n : nat) -> "
                "tag i -o tag j -o tag l -o tag m -o tag n -o ")
        goal = ("%synth use : (0 a b c d e : nat) -> tag a -o tag b -o tag c -o "
                "tag d -o tag e -o ")
        start = "a b c d e x y z u v h q => k "

        # The middle name in the first observation must start the
        # second one. Either type order still leaves d and e free.
        plan_for(base + "f i j -o f j l -o o\n" + goal + "p a b -o p b c -o o")
        records = set()
        for tail, args in [("d e", "u v"), ("e d", "v u")]:
            records.add(tuple(boundary(start + f"(s t => p s t) a b c {tail} x y z {args} h q")))
            records.add(tuple(boundary(start + f"(s t => p t s) c b a {tail} z y x {args} q h")))
        assert len(records) == 4

        # The final c in the first type is ambient, but in the second
        # type it coincides with the second formal. Recover the same
        # body whether the informative observation is first or last.
        chain = base.replace("p : nat", "p : nat -> nat") + "f i j -o f j l -o o\n"
        plan_for(chain + goal + "p a b c -o p b c c -o o")
        records = set()
        for tail, args in [("d e", "u v"), ("e d", "v u")]:
            records.add(tuple(boundary(start + f"(s t => p s t c) a b c {tail} x y z {args} h q")))
            records.add(tuple(boundary(start + f"(s t => p t s c) c b a {tail} z y x {args} q h")))
        assert len(records) == 4

        # Two distinct moving names cannot enter the very same
        # position in an injective tuple. Check both type orders.
        for left, right in permutations(["p a b c", "p c c c"]):
            source.write_text(chain + goal + f"{left} -o {right} -o o")
            run(lean, "--spine-plan", source, reject=True)

        # Two observed coordinates suffice to place an entire cycle.
        # The first payload omits b, which is visible in the second.
        plan_for(base.replace("f : nat", "f : nat -> nat") + "f i j l -o f j l i -o o\n" +
                 goal + "p a c -o p b a -o o")
        records = set()
        for order in permutations("abc"):
            names = " ".join(order)
            inputs = " ".join("xyz"["abc".index(i)] for i in order)
            first, tail = ("ac", "h q") if names in ("a b c", "b c a", "c a b") else ("ba", "q h")
            body = " ".join("str"[order.index(i)] for i in first)
            for rest, args in [("d e", "u v"), ("e d", "v u")]:
                records.add(tuple(boundary(start + f"(s t r => p {body}) {names} {rest} "
                                            f"{inputs} {args} {tail}")))
        assert len(records) == 12

        # A marked starting point can also fix two independent paths.
        plan_for("tag : nat -> type\nflag : nat -> type\np : nat -> nat -> type\no : type\n"
                 "k : (0 f : nat -> nat -> type, 0 i j l m : nat) -> "
                 "tag i -o tag j -o tag l -o tag m -o flag i -o f i j -o f l m -o o\n"
                 "%synth use : (0 a b c d : nat) -> tag a -o tag b -o tag c -o tag d -o "
                 "flag a -o p a b -o p c d -o o")
        encode("a b c d x y z v g h q => k (i j => p i j) a b c d x y z v g h q")

    check_connected_positions()

    def check_disjoint_paths():
        # i → j and l → m can trade places only as whole paths.
        # The free pair e,z exchanges independently.
        base = ("tag : nat -> type\nflag : nat -> type\np : nat -> nat -> type\no : type\n"
                "k : (0 f : nat -> nat -> type, 0 i j l m n t : nat) -> "
                "tag i -o tag j -o tag l -o tag m -o tag n -o tag t -o ")
        goal = ("f i l -o f j m -o o\n%synth use : (0 a b c d e z : nat) -> "
                "tag a -o tag b -o tag c -o tag d -o tag e -o tag z -o ")
        samples = "p a c -o p b d -o o"
        start = "a b c d e z x y u v w g "
        plan_for(base + goal + samples)
        records = set()
        for order, body, payloads in [("abcd", "s t", "h q"), ("cdab", "t s", "h q"),
                                      ("badc", "s t", "q h"), ("dcba", "t s", "q h")]:
            names = " ".join(order)
            ports = " ".join("xyuv"["abcd".index(a)] for a in order)
            for free, inputs in [("e z", "w g"), ("z e", "g w")]:
                records.add(tuple(boundary(start + f"h q => k (s t => p {body}) "
                                            f"{names} {free} {ports} {inputs} {payloads}")))
        assert len(records) == 8

        # Equal lengths and equal first roles do not suffice. Only
        # the path ending at d can supply a flagged second position.
        plan_for(base + "flag j -o " + goal + "flag d -o " + samples)
        encode(start + "r h q => k (s t => p t s) c d a b e z u v x y w g r h q")

        # The two declared paths each have a flagged endpoint.
        # Both flags lie on the same observed path in either orientation.
        source.write_text(base + "flag j -o flag m -o " + goal + "flag a -o flag b -o " + samples)
        run(lean, "--spine-plan", source, reject=True)

    check_disjoint_paths()

    def check_disjoint_cycles():
        # The two directed cycles can exchange. Each can also choose
        # its own starting name, independently of the payload order.
        base = ("tag : nat -> type\nflag : nat -> type\no : type\n"
                "p : nat -> nat -> nat -> nat -> type\n"
                "k : (0 f : nat -> nat -> nat -> nat -> type, 0 i j l m : nat) -> "
                "tag i -o tag j -o tag l -o tag m -o ")
        goal = ("f i j l m -o f j i m l -o o\n%synth use : (0 a b c d : nat) -> "
                "tag a -o tag b -o tag c -o tag d -o ")
        samples = "p a b c d -o p b a d c -o o"
        start = "a b c d x y u v h q => k "
        plan_for(base + goal + samples)
        records = set()
        for left, right in permutations(("ab", "cd")):
            for first, second in product((left, left[::-1]), (right, right[::-1])):
                order = first + second
                names = " ".join(order)
                inputs = " ".join("xyuv"["abcd".index(a)] for a in order)
                for shape, ports in [("abcd", "h q"), ("badc", "q h")]:
                    body = " ".join("strw"[order.index(a)] for a in shape)
                    records.add(tuple(boundary(start + f"(s t r w => p {body}) {names} {inputs} {ports}")))
        assert len(records) == 16

        # The markers force a different cut on the second cycle.
        plan_for(base + "flag i -o flag l -o " + goal + "flag a -o flag d -o " + samples)
        encode("a b c d x y u v g j h q => k (s t r w => p s t w r) a b d c x y v u g j h q")
        source.write_text(base + "flag i -o flag j -o " + goal + "flag a -o flag d -o " + samples)
        run(lean, "--spine-plan", source, reject=True)

    check_disjoint_cycles()

    def check_partial_edges():
        # The two cycles each omit a closing edge. Its endpoints
        # agree at every possible start of the observed path.
        plan_for("tag : nat -> type\np : nat -> nat -> nat -> nat -> type\no : type\n"
                 "k : (0 f : nat -> nat -> nat -> nat -> nat -> nat -> type, "
                 "0 i j l m n t : nat) -> tag i -o tag j -o tag l -o tag m -o tag n -o tag t -o "
                 "f i j l m n t -o f j l i n t m -o o\n"
                 "%synth use : (0 a b c d e z : nat) -> tag a -o tag b -o tag c -o tag d -o "
                 "tag e -o tag z -o p a b d e -o p b c e z -o o")
        start = "a b c d e z x y u v w g h q => k "
        direct = boundary(start + "(r s t i j l => p r s i j) a b c d e z x y u v w g h q")
        turned = boundary(start + "(r s t i j l => p t r j l) b c a z d e y u x g v w h q")
        assert direct != turned

        # The body ignores a pair of endpoints. Their marker
        # classes identify them without assigning the free pair.
        plan_for("tag : nat -> type\nflag : nat -> type\nmark : nat -> type\n"
                 "p : nat -> type\no : type\n"
                 "k : (0 f : nat -> nat -> type, 0 i j l m n t : nat) -> "
                 "tag i -o tag j -o tag l -o tag m -o tag n -o tag t -o "
                 "flag j -o mark m -o f i j -o f l m -o o\n"
                 "%synth use : (0 a b c d e z : nat) -> tag a -o tag b -o tag c -o tag d -o "
                 "tag e -o tag z -o flag b -o mark d -o p a -o p c -o o")
        start = "a b c d e z x y u v w g fb md h q => k (s t => p s) "
        assert boundary(start + "a b c d e z x y u v w g fb md h q") != boundary(
            start + "c b a d z e u y x v g w fb md q h")

        # The only residual name can be on either side of the
        # observed edge. Keep both embeddings of this shorter path.
        plan_for("tag : nat -> type\np : nat -> type\no : type\n"
                 "k : (0 f : nat -> nat -> type, 0 i j l : nat) -> "
                 "tag i -o tag j -o tag l -o f i j -o f j l -o o\n"
                 "%synth use : (0 a b c : nat) -> tag a -o tag b -o tag c -o p a -o p b -o o")
        start = "a b c x y z h q => k "
        assert boundary(start + "(s t => p s) a b c x y z h q") != boundary(
            start + "(s t => p t) c a b z x y h q")

    check_partial_edges()

    def check_partial_layouts():
        # The observation can occupy i → l or j → m. The other
        # three names can exchange, including across the old slots.
        base = ("tag : nat -> type\nflag : nat -> type\no : type\n"
                "p : nat -> type\nk : (0 f : nat -> nat -> type, 0 i j l m n : nat) -> "
                "tag i -o tag j -o tag l -o tag m -o tag n -o ")
        goal = ("%synth use : (0 a b c d e : nat) -> tag a -o tag b -o tag c -o "
                "tag d -o tag e -o ")
        plan_for(base + "f i j -o f l m -o o\n" + goal + "p a -o p c -o o")
        start = "a b c d e x y z u v h q => k "
        answers = set()
        for position, order, tail in [("s", "abcde", "h q"), ("s", "ceabd", "q h"),
                                      ("t", "badce", "h q"), ("t", "ecbad", "q h")]:
            names = " ".join(order)
            ports = " ".join("xyzuv"["abcde".index(n)] for n in order)
            answers.add(tuple(boundary(start + f"(s t => p {position}) {names} {ports} {tail}")))
        assert len(answers) == 4

        # The unobserved slots could affect an ambient name. A
        # distinct marker isolates e from both moving positions.
        prefix = base.replace("p : nat", "p : nat -> nat")
        plan_for(prefix + "flag n -o f i j -o f j l -o o\n" + goal + "flag e -o p a e -o p b e -o o")
        start = "a b c d e x y z u v g h q => k "
        assert boundary(start + "(s t => p s e) a b c d e x y z u v g h q") != boundary(
            start + "(s t => p t e) c a b d e z x y u v g h q")

        # Both possible starting slots are flagged. Neither
        # observed endpoint can fit there.
        source.write_text(base + "flag i -o flag j -o f i j -o f j l -o o\n" + goal +
                          "flag a -o flag b -o p c -o p e -o o")
        run(lean, "--spine-plan", source, reject=True)

    check_partial_layouts()

    def check_placement_terms(terms):
        first = None
        records = set()
        for term in terms:
            graph, words = encode(term)
            dag.write_text(graph)
            run(lean, "--link-spine", source, plan, full, dag)
            if first is None:
                first = graph
            else:
                dag.write_text(first)
                run(lean, "--link-spine", source, plan, full, dag, reject=True)
            records.add(words)
        assert len(records) == len(terms)

    def check_joint_placements(size, candidates):
        # Two observed edges can leave further edges in both cycles
        # undetermined. Recover each placement and every free name.
        n = 2 * size
        slots = list(range(n))

        def names(prefix, order):
            return " ".join(prefix + str(i) for i in order)

        def markers(prefix):
            return "".join(f"tag {prefix}{i} -o " for i in slots)

        shifted = [(i // size) * size + (i + 1) % size for i in slots]
        family = "nat -> " * n + "type"
        plan_for("tag : nat -> type\np : nat -> nat -> type\no : type\n"
                 f"k : (0 f : {family}, 0 {names('i', slots)} : nat) -> "
                 f"{markers('i')}f {names('i', slots)} -o f {names('i', shifted)} -o o\n"
                 f"%synth use : (0 {names('n', slots)} : nat) -> "
                 f"{markers('n')}p n0 n{size} -o p n1 n{size+1} -o o")
        start = f"{names('n', slots)} {names('x', slots)} h q => k "
        terms = []
        for order, reverse in candidates:
            a, b, tail = (1, size + 1, "q h") if reverse else (0, size, "h q")
            body = f"({names('s', slots)} => p s{order.index(a)} s{order.index(b)})"
            terms.append(start + f"{body} {names('n', order)} {names('x', order)} {tail}")
        check_placement_terms(terms)

    check_joint_placements(3, [([0, 1, 2, 3, 4, 5], False),
                               ([1, 2, 0, 5, 3, 4], False),
                               ([3, 4, 2, 0, 1, 5], False),
                               ([1, 0, 2, 4, 3, 5], True)])
    # Both observed edges may fit in one square at opposite positions.
    check_joint_placements(4, [([0, 1, 2, 3, 4, 5, 6, 7], False),
                               ([0, 1, 4, 5, 2, 3, 6, 7], False)])

    def check_seven_cycle(pinned):
        slots = range(7)

        def names(prefix, order):
            return " ".join(f"{prefix}{i}" for i in order)

        def markers(prefix):
            tags = "".join(f"tag {prefix}{i} -o " for i in slots)
            return tags + (f"red {prefix}0 -o blue {prefix}3 -o " if pinned else "")

        plan_for("tag : nat -> type\nred : nat -> type\nblue : nat -> type\n"
                 "p : nat -> nat -> nat -> type\no : type\n"
                 f"k : (0 f : {'nat -> ' * len(slots)}type, 0 {names('i', slots)} : nat) -> "
                 f"{markers('i')}f {names('i', slots)} -o f {names('i', [*slots[1:], 0])} -o o\n"
                 f"%synth use : (0 {names('n', slots)} : nat) -> "
                 f"{markers('n')}p n0 n2 n4 -o p n1 n3 n5 -o o")
        pins = "r b " if pinned else ""
        start = f"{names('n', slots)} {names('x', slots)} {pins}h q => k "
        terms = []
        for step, tail in [(1, "h q"), (-1, "q h")]:
            # Red fixes n0 at 0 and blue fixes n3 at 3. Without
            # either pin, sample two distances from the first edge.
            # Distance two leaves two choices for the third edge,
            # distance three leaves just one, in either orientation.
            seconds = [3 - step] if pinned else [2 * step, 3 * step]
            for j, i in product(seconds, slots):
                # Positions of n0 through n5, then the sole unused slot.
                at = [0, step % 7, j % 7, (j + step) % 7, i, (i + step) % 7]
                if len(set(at)) != len(at):
                    continue
                at.extend(set(slots) - set(at))
                order = [at.index(j) for j in slots]
                args = at[:6:2] if step == 1 else at[1:6:2]
                body = f"({names('s', slots)} => p {names('s', args)})"
                terms.append(start + f"{body} {names('n', order)} {names('x', order)} {pins}{tail}")
        assert len(terms) == (3 if pinned else 6)
        check_placement_terms(terms)

    check_seven_cycle(pinned=True)
    check_seven_cycle(pinned=False)

    # The last occurrence of c can coincide with either argument
    # position. The general matcher retains both canonical readings.
    plan_for("tag : nat -> type\np : nat -> nat -> type\no : type\n"
             "k : (0 f : nat -> nat -> type, 0 i j l : nat) -> "
             "tag i -o tag j -o tag l -o f i j -o f j l -o o\n"
             "%synth use : (0 a b c : nat) -> tag a -o tag b -o tag c -o p a c -o p b c -o o")
    start = "a b c x y z h q => k "
    assert boundary(start + "(s t => p s c) a b c x y z h q") != boundary(
        start + "(s t => p t c) c a b z x y h q")

    def check_graph_attribution():
        # Equal-typed arguments exchange under one plan. Both openings
        # establish inhabitation. Only the matching DAG has the original
        # annotated application and its corresponding input vector.
        plan_for("tag : nat -> type\nflag : nat -> type\np : nat -> type\no : type\n"
                 "k : (0 f : nat -> nat -> nat -> nat -> type, 0 i j l m : nat) -> "
                 "tag i -o tag j -o tag l -o tag m -o flag i -o f i j l m -o f j l m i -o o\n"
                 "%synth use : (0 a b c d : nat) -> tag a -o tag b -o tag c -o tag d -o "
                 "flag a -o p a -o p b -o o")
        start = "a b c d x y u v g h q => k (s t r w => p s) a b "
        left = encode(start + "c d x y u v g h q")
        right = encode(start + "d c x y v u g h q")
        assert left[1] != right[1]
        compact = root / "linked.open"
        for (own, words), (other, _) in [(left, right), (right, left)]:
            full.write_text(words)
            compact.write_text(run(replay, "--boundary", plan, full))
            for opening in [full, compact]:
                dag.write_text(own)
                run(lean, "--link-spine", source, plan, opening, dag)
                dag.write_text(other)
                run(lean, "--link-spine", source, plan, opening, dag, reject=True)
        dag.write_text(right[0].replace("bind use", "bind other"))
        run(lean, "--link-spine", source, plan, compact, dag, reject=True)

    check_graph_attribution()

    # Two family arguments are separated by an erased index and a
    # linear input. The cell supplies i and t. One link supplies both
    # family observations in a single row inside the generated method.
    plan_for("o : type\ncell : nat -> type -> type\ntie : type -> type -> type\n"
             "sink : (0 t : type, 0 f : nat -> type, 0 i : nat, 1 u : f i, "
             "0 g : nat -> type) -> cell i t -o g i -o tie (f i) (g i) -o o\n"
             "%data packet : nat -> type -> type where\n"
             "  pack : (0 t : type, 0 i : nat, 0 p q : nat -> type) -> "
             "cell i t -o p i -o q i -o tie (p i) (q i) -o packet i t\n"
             + query + "o")
    body = ("n b x => packet_case {o} {n} {b} x "
            "(t i p q e u v z => sink t (j => p j) i u (j => q j) e v z)")
    prove("joint-method", body)
    compile_term(body.replace("j => q j", "j => q i"))
    run(lean, "--spine-values", dag, source, reject=True)

    # The same two labels support two orders. Taking a field from
    # each label cannot supply tie (p n) (p n).
    links = ("tag : nat -> type\no : type\ntie : type -> type -> type\n"
             "k : (0 i : nat, 0 f g : nat -> type, 0 a : type) -> "
             "tag i -o tie (f i) (g i) -o a -o f i -o g i -o o\n"
             "%synth use : (0 n : nat, 0 p q : nat -> type) -> "
             "tag n -o tie (p n) (q n) -o tie (q n) (p n) -o p n -o q n -o o")
    plan_for(links)
    start = "n p q e a b x y => k n "
    assert boundary(start + "(i => p i) (j => q j) (tie (q n) (p n)) e a b x y") != \
        boundary(start + "(i => q i) (j => p j) (tie (p n) (q n)) e b a y x")
    source.write_text(links.replace("p n -o q n -o o", "p n -o p n -o o"))
    run(lean, "--spine-plan", source, reject=True)

    # A whole result can fix one motive while a premise fixes another
    # at a different arity. The latter reverses the two indices.
    plan_for("pair : nat -> nat -> type\nk : (0 f : nat -> type, 0 i : nat, "
             "0 g : nat -> nat -> type, 0 j : nat) -> pair i j -o f j -o g i j -o f i\n"
             "%synth use : (0 n m : nat, 0 p : nat -> type, 0 q : nat -> nat -> type) -> "
             "pair n m -o p m -o q m n -o p n")
    encode("n m p q e u v => k (i => p i) n (i j => q j i) m e u v")

    # A repeated formal cannot identify a body, but remains an
    # obligation after another occurrence provides an inverse.
    plan_for("pair : nat -> nat -> type\no : type\ntie : type -> type\n"
             "k : (0 f : nat -> nat -> type, 0 i j : nat) -> pair i j -o f i j -o tie (f i i) -o o\n"
             "%synth use : (0 n m : nat, 0 p : nat -> nat -> type) -> "
             "pair n m -o p n m -o tie (p n n) -o o")
    encode("n m p e x y => k (a b => p a b) n m e x y")

    # Every field type is visible separately, but the single link
    # fixes the whole tuple. Do not enumerate all field orders.
    n = 16
    formals = " ".join(f"f{i}" for i in range(n))
    actuals = " ".join(f"p{i}" for i in range(n))
    fields = " ".join(f"x{i}" for i in range(n))
    premises = "".join(f"f{j} i -o " for j in range(n))
    inputs = "".join(f"p{j} n -o " for j in range(n))
    linked = " ".join(f"(f{j} i)" for j in range(n))
    labels = " ".join(f"(p{j} n)" for j in range(n))
    plan_for("tag : nat -> type\no : type\nlink : " + "type -> " * n + "type\n"
             f"k : (0 i : nat, 0 {formals} : nat -> type) -> tag i -o {premises}link {linked} -o o\n"
             f"%synth use : (0 n : nat, 0 {actuals} : nat -> type) -> tag n -o {inputs}link {labels} -o o")
    methods = " ".join(f"(j => p{i} j)" for i in range(n))
    encode(f"n {actuals} e {fields} y => k n {methods} e {fields} y")

    # Even the unobserved family g contributes to the caller. The
    # two local families can be eta expanded independently.
    plan_for("tag : nat -> type\no : type\nk : (0 i : nat, "
             "0 f g : nat -> type) -> tag i -o f i -o o\n"
             "%synth use : (0 n : nat, 0 p q : nat -> type) -> tag n -o p n -o o")
    distinguish_callers("n p q e x => k n p p e x",
                        "n p q e x => k n p q e x",
                        "n p q e x => k n (i => p i) q e x",
                        "n p q e x => k n p (i => q i) e x",
                        "n p q e x => k n (i => p i) (i => q i) e x")

    # The method and the subject can use distinct copies of one label.
    # The same search must still reject a repeated address.
    sink = "o : type\nsink : (0 a b c : type) -> a -o b -o c -o o\n"
    plan_for(sink + packet + query + "packet n b -o o")
    def capture_method(x, y):
        return (f"n b x y => packet_case {{o}} {{n}} {{b}} {x} (t i p u v => "
                f"sink (p i) t (packet n b) u v {y})")
    first, second = (encode(capture_method(x, y))[1].split() for x, y in permutations("xy"))
    refute(" ".join(splice_reads(first, second)) + "\n")

    # A sibling which can use a global has no guaranteed capture.
    # Whichever operand consumes x must leave it out of the other one.
    plan_for("p : nat -> type\no : type\ndefault : p 0\none : (0 b : type) -> b -o o\n"
             "two : (0 b : type) -> b -o p 0 -o o\n"
             "take : p 0 -o ((0 b : type) -> b -o o) -o o\n%synth use : p 0 -o o")
    assert len({tuple(boundary(body)) for body in
                ("x => take x (b t => one b t)", "x => take default (b t => two b t x)",
                 "x => one (p 0) x")}) == 3

    # No declaration is selected by a guessed ordering of equal
    # variables. The ordered LF graph is still well typed.
    source.write_text(point + "%synth use : (0 m a : nat) -> point a a -o p m 1 0 -o p m a a")
    compile_term("m a x h => point_caseDep (i j s => p m j i) {a} {a} x h")
    run(lean, "--spine-plan", source, reject=True)

    # At an unrestricted site only fresh linear inputs may be spent.
    # The hypotheses have different grades and arrive after the fields
    # whose indices they refer to. Only the outer subject is captured.
    plan_for("p : nat -> type\nz : p 0\n"
             "join : (0 i j : nat) -> p i -o p (add j 1) -> p (add i j)\n"
             "%data tree : nat -> type where\n"
             "  leaf : tree 0\n"
             "  fork : (0 i : nat, 1 l : tree i, 0 j : nat, r : tree (add j 1)) -> "
             "tree (add i j)\n"
             "%synth use : (0 n : nat) -> tree n -o p n")
    prove("induction", "n x => tree_ind (i b => p i) {n} x <z,i l j r a b => join i j a b>")

    # The child and its induction hypothesis both have type chain 0.
    # Reading the erased child preserves types and the linear footprint.
    plan_for("%data chain : nat -> type where\n"
             "  seed : chain 0\n"
             "  next : chain 0 -> chain 1\n"
             "%synth use : (0 n : nat) -> chain n -o chain (add n 0)")
    prefix = "n x => chain_ind (i t => chain (add i 0)) {n} x <seed,"
    graph, read_ih = encode(prefix + "child ih => next ih>")
    assert len({read_ih, encode(prefix + "child ih => next seed>")[1],
                encode(prefix + "child => next>")[1]}) == 3
    magic, *nodes = graph.splitlines()
    step = next(i for i, row in enumerate(nodes) if row.startswith("const next "))
    app = nodes.index(f"app {step} {nodes.index('var 0')}")
    nodes[app] = f"app {step} {nodes.index('var 1')}"
    reject_graph("\n".join([magic, *nodes]) + "\n")

    # Both an unrestricted lexical handler and its eta expansion can
    # fill this method. A linear handler cannot be promoted.
    methods = data + "%synth use : (0 n : nat, 1 x : box n, h : a -o q 3) -> q n"
    plan_for(methods)
    start = "n x h => box_ind (i b => q i) {n} x "
    graph, bare = encode(start + "h")
    projected = start.replace("_ind", "_caseDep")
    assert len({bare, encode(start + "(y => h y)")[1], encode(projected + "h")[1],
                encode(projected + "(y => h y)")[1]}) == 4
    plan_for(methods.replace(", h :", ", 1 h :"))
    reject_graph(graph.replace("\npi w ", "\npi 1 "))

    # Identical premises share one search. Each occurrence still
    # chooses its own operator, method and subject independently.
    def method_plan(n):
        names = " ".join(f"x{i}" for i in range(n))
        plan_for(data + "out : nat -> type\njoin : (0 n : nat) -> " + "q n -o " * n +
                 f"out n\n%synth use : (0 n : nat, 1 {names} : box n, "
                 "h : a -o q 3) -> out n")
        return f"n {names} h => join n"

    def method_call(i, choice):
        op = ("box_caseDep", "box_ind")[choice // 2]
        handler = ("h", "(y => h y)")[choice % 2]
        return f"({op} (j b => q j) {{n}} x{i} {handler})"

    start = method_plan(2)
    records = {}
    for order in permutations(range(2)):
        for choices in product(range(4), repeat=2):
            args = " ".join(map(method_call, order, choices))
            records[order, choices] = encode(f"{start} {args}")[1]
    assert len(set(records.values())) == len(records) == 32
    # Keep both method choices. Stealing the other subject duplicates
    # one real address and drops the other.
    first, second = (records[order, (0, 0)].split() for order in permutations(range(2)))
    refute(" ".join(splice_reads(first, second)) + "\n")

    # Re-solving every child independently exhausts the search budget
    # on this family even though there is only one premise type.
    n = 96
    start = method_plan(n)
    args = " ".join(method_call(n-i-1, i % 4) for i in range(n))
    encode(f"{start} {args}")

    # Exchange works on grade and type together. Both heads spend
    # the same sole address. Swapping the grades loses that witness.
    mixed = (families + "c : p 3\nf : p 3 -> p 3 -o q 0\ng : p 3 -o p 3 -> q 0\n"
             "%synth use : (1 x : p 3) -> q 0")
    source.write_text(mixed.replace("(1 x", "(x"))
    bad = compile_term("x => f x c")
    plan_for(mixed)
    assert boundary("x => f c x") != boundary("x => g x c")
    reject_graph(bad.replace("\npi w ", "\npi 1 "))

    # Under a fresh lambda a captured reusable x is legal. Changing
    # x to linear leaves one syntactic occurrence of every binder,
    # but the handler would make the capture available repeatedly.
    nested = ("a : type\nb : type\nq : nat -> type\nf : a -o a -o b\ng : a -o b\n"
              "join : a -o a -o a\nk : (a -o b) -> a -o q 0\n"
              "%synth use : (1 x : a, 1 y : a) -> q 0")
    plan_for(nested.replace("(1 x", "(x"))
    capture, _ = encode("x y => k (z => f x z) y")
    plan_for(nested)
    encode("x y => k (z => g z) (join x y)")
    reject_graph(capture.replace("\npi w ", "\npi 1 "))

    # The lexical head keeps n across its own natural and motive
    # binders. An unrestricted index has no linear address either.
    plan_for("p : nat -> nat -> type\nq : nat -> nat -> type\n"
             "%synth use : (0 n : nat, f : (0 r : nat -> type, 0 j : nat) -> "
             "p n j -o r j, 0 i : nat, 1 x : p n i) -> q n i")
    encode("n f i x => f (m => q n m) i x")
    plan_for("a : type\nq : nat -> type\nk : nat -> a -o q 0\nc : nat\n"
             "%synth use : (n : nat, 1 x : a, 0 j : nat, v : nat) -> q 0")
    assert len({encode(f"n x j v => k {i} x")[1] for i in ("n", "v", "c")}) == 3

    # Each branch sees the same input. A local matching the result
    # cannot discharge the subject on its own.
    plan_for("q : nat -> type\n"
             "%data flag : type where\n"
             "  first : flag\n"
             "  second : flag\n"
             "%synth use : flag -o q 3 -o q 3")
    encode("x z => flag_case {q 3} x <z,z>")
    shared = ("a : type\n"
              "q : nat -> type\n"
              "%data box : nat -> type where\n"
              "  left : a -o box 3\n"
              "  right : a -o box 4\n"
              "join : q 5 -o q 5 -o q 6\n"
              "%synth use : (1 x y : box 3, 1 h j : a -o q 5) -> q 6")
    good = "x y h j => join (box_case {q 5} {3} x <h,h>) (box_case {q 5} {3} y <j,j>)"
    source.write_text(shared.replace(", 1 h j :", ", h j :"))
    reusable = compile_term(good)
    wrong = compile_term(good.replace("<h,h>", "<h,j>").replace("<j,j>", "<j,h>"))
    plan_for(shared)
    assert reusable.replace("pi w ", "pi 1 ") == compile_term(good)
    reject_graph(wrong.replace("pi w ", "pi 1 "))
    openings = set()
    for (x, y), (h, j) in product(permutations("xy"), permutations("hj")):
        left = f"box_case {{q 5}} {{3}} {x} <{h},{h}>"
        right = f"box_case {{q 5}} {{3}} {y} <{j},{j}>"
        openings.add(tuple(boundary(f"x y h j => join ({left}) ({right})")))
    assert len(openings) == 4

    # Different specializations of one ordinary declaration can
    # consume exactly the same labels, in opposite orders.
    plan_for(families + "f : (0 i j : nat) -> p i -o p j -o q 0\n"
             "%synth use : p 3 -o p 4 -o q 0")
    assert boundary("x y => f 3 4 x y") != boundary("x y => f 4 3 y x")
    plan_for("a : type\nb : type\nq : nat -> type\n"
             "f : (0 r s : type) -> r -o s -o q 0\n%synth use : a -o b -o q 0")
    assert boundary("x y => f a b x y") != boundary("x y => f b a y x")

    # A polymorphic eliminator can be the only producer of p. An
    # unrelated case or identity adds no new p labels for pruning.
    plan_for(data + "p : nat -> type\ng : (1 i : nat) -> p i -o q 0\n"
             "%synth use : (1 j : nat, 1 x : box 3, 1 h : a -o p j) -> q 0")
    encode("j x h => g j (box_case {p j} {3} x h)")
    plan_for(data + "p : nat -> type\nidentity : (0 t : type) -> t -o t\n"
             "g : (1 i : nat) -> p i -o q 0\n%synth use : p 3 -o q 0")
    encode("x => g 3 x")

    # Solving a function premise can introduce a fresh linear object.
    # When the required function is available, use it directly.
    closure = ("a : type\nb : type\nc : type\np : nat -> type\n"
               "pair : a -o c -o b\nk : {0 n : nat} -> (a -o b) -o p n\n")
    plan_for(closure + "%synth use : c -o p 3")
    prove("closure", "y => k (x => pair x y)")
    plan_for(closure + "%synth use : (a -o b) -o p 3")
    encode("f => k f")

    # Each child binds one of its own two a leaves. A fresh binder is
    # local even if its type and de Bruijn index match its sibling's.
    siblings = ("a : type\nb : type\np : nat -> type\npair : a -o a -o b\n"
                "k : {0 n : nat} -> ((1 z : a) -> b) -o ((1 z : a) -> b) -o p n\n"
                "%synth use : a -o a -o p 3")
    plan_for(siblings)
    closures = set()
    for x, y in permutations("xy"):
        for first, second in product(permutations("u"+x), permutations("v"+y)):
            left = f"(u => pair {' '.join(first)})"
            right = f"(v => pair {' '.join(second)})"
            closures.add(tuple(boundary(f"x y => k {left} {right}")))
    assert len(closures) == 8
    encode("x y => k (u => pair u x) (v => pair y v)")
    duplicate = full.read_text().split()
    duplicate[-2:] = duplicate[-4:-2]
    refute(" ".join(duplicate) + "\n", ["add"])

    # Global counts can balance while one child drops its local and
    # another copies its own. Retag an otherwise valid reusable graph.
    source.write_text(siblings.replace("(1 z :", "(z :"))
    wrong = compile_term("x y => k (u => pair x y) (v => pair v v)")
    good = compile_term("x y => k (u => pair u x) (v => pair y v)")
    plan_for(siblings)
    assert good.replace("pi w ", "pi 1 ") == compile_term(
        "x y => k (u => pair u x) (v => pair y v)")
    reject_graph(wrong.replace("pi w ", "pi 1 "))

    # The arms share a captured variable and a fresh local. Their
    # orders vary independently. A sibling uses the other outer input.
    shared = ("a : type\nb : type\nc : type\np : nat -> type\n"
              "f : a -o a -o b\ng : a -o a -o c\n"
              "k : {0 n : nat} -> (a -o (b & c)) -o a -o p n\n"
              "%synth use : (1 x y : a) -> p 3")
    plan_for(shared)
    seen = set()
    for x, y in permutations("xy"):
        for left, right in product(permutations("u" + x), repeat=2):
            body = f"x y => k (u => <f {' '.join(left)}, g {' '.join(right)}>) {y}"
            seen.add(tuple(boundary(body)))
    assert len(seen) == 8
    right_first = "x y => k (u => <f u x, g x u>) y"
    prove("shared", right_first)
    # The right-hand permutation has just two choices.
    damaged = full.read_text().split()
    damaged[3:5] = ["2", "0"]
    refute(" ".join(damaged) + "\n", ["add"])

    # Keeping the same counts and types cannot authorize the right
    # arm to spend the sibling's input instead of the chosen capture.
    source.write_text(shared.replace("(1 x y :", "(x y :"))
    good = compile_term(right_first)
    cross = compile_term("x y => k (u => <f u x, g y u>) y")
    plan_for(shared)
    assert good.replace("pi w ", "pi 1 ") == compile_term(right_first)
    reject_graph(cross.replace("pi w ", "pi 1 "))

    # Match different argument orders before selecting from repeated
    # types. A different multiset of leaves cannot share that selection.
    aligned = (families + "f : p 1 -o p 2 -o p 1 -o q 3\n"
               "g : p 2 -o p 1 -o p 1 -o q 4\nk : (q 3 & q 4) -o q 0\n"
               "%synth use : p 1 -o p 2 -o p 1 -o q 0")
    plan_for(aligned)
    encode("x y z => k <f x y z, g y z x>")
    source.write_text(aligned.replace("g : p 2 -o p 1", "g : p 2 -o p 2"))
    run(lean, "--spine-plan", source, reject=True)

    # An arm with 64! orders still has at most 64 choices per digit.
    args = "a -o " * 64
    plan_for(f"a : type\nb : type\nc : type\np : nat -> type\nf : {args}b\n"
             f"g : {args}c\nk : (b & c) -o p 0\n%synth use : {args}p 0")
    names = [f"x{i}" for i in range(64)]
    forward, backward = " ".join(names), " ".join(reversed(names))
    encode(f"{forward} => k <f {forward}, g {backward}>")

    # Nested introductions can also lie under a whole-tree choice.
    # Their two ordinals and the direct head pack together in one word.
    plan_for("a : type\nb : type\np : nat -> type\ntriple : a -o a -o a -o b\n"
             "f : a -o p 3\nk : {0 n : nat} -> (a -o a -o b) -o p n\n"
             "%synth use : a -o p 3")
    ways = ["x => f x", *(f"x => k (u v => triple {' '.join(order)})"
                         for order in permutations("xuv"))]
    assert len({tuple(boundary(body)) for body in ways}) == len(ways)

    # The result fixes the erased argument of f, so the public
    # declaration has no matching direct prefix.
    # Two direct heads or two consumers of two constructors. The
    # constructor tree visits y before x; its ordinal moves those
    # addresses back to the same two typed ports as the direct tree.
    alternatives = (families + "d : nat -> type\n"
                    "f : {0 n : nat}. p 1 -o p 2 -o q n\n"
                    "g : (0 n : nat) -> d n -o q n\n"
                    "direct : p 2 -o p 1 -o q 3\n"
                    "make : p 2 -o p 1 -o d 3\n"
                    "seal : d 3 -o q 3\njoin : p 1 -o p 2 -o d 3\n"
                    "%synth use : p 1 -o p 2 -o q 3")
    plan_for(alternatives)
    ways = ["f x y", "direct y x"]
    ways.extend(f"{f} ({arg})" for f, arg in product(("g 3", "seal"), ("make y x", "join x y")))
    ports = record("ab", (2, 1), compact=True).split()[1:]
    ranks = set()
    for body in ways:
        _, j, slack, *rest = boundary(f"x y => {body}")
        assert rest == ports and int(j) + int(slack) == len(ways) - 1
        ranks.add(int(j))
    assert ranks == set(range(len(ways)))
    graph, _, _ = prove("shape", "x y => g 3 (make y x)")
    reject_graph(swap_vars(graph, 0, 1))
    compile_term("x y => g (add 1 2) (make y x)")
    run(lean, "--spine-values", dag, source, reject=True)
    refute(f"$values {len(ways)} 0 " + " ".join(ports) + "\n", ["add"])
    refute(f"$values 0 {len(ways)-1} " + " ".join(record("ab", (1, 2)).split()[1:])
           + "\n", ["eq", "eq"])

    # An impossible multiplicity removes only the affected shape.
    plan_for(alternatives.replace("p 2 -o p 1 -o d", "p 1 -o p 1 -o d"))
    assert sum(map(int, boundary("x y => g 3 (join x y)")[1:3])) == 3
    # Recursion and an unresolved index each block the original plan.
    # The partial application remains available, but neither newly
    # introduced caller belongs to the replacement plan.
    for changed, body in (
            (alternatives.replace("make :", "loop : q 3 -o d 3\nmake :"),
             "x y => seal (loop (direct y x))"),
            (alternatives.replace("seal :", "extra : (0 n : nat) -> d 3 -o q 3\nseal :"),
             "x y => extra 3 (join x y)")):
        plan_for(changed)
        graph, row = encode("f {3}")
        readback(row, relative=True, expected_graph=graph)
        outside_plan(body, row)

    # Each declared family occupies one lexical slot. Grouped and
    # implicit binders keep their own arities across erased naturals.
    mixed = ("mix : type -> type -> type -> type\n"
             "%synth use : (0 i : nat, 0 p q : nat -> nat -> type, "
             "0 g : nat -> type, 0 j : nat, "
             "1 x : mix (p i j) (q j i) (g j)) -> mix (p i j) (q j i) (g j)")
    plan_for(mixed)
    explicit = boundary("i p q g j x => x")
    plan_for(mixed.replace("(0 i : nat, 0 p q : nat -> nat -> type,",
                           "{0 p q : nat -> nat -> type} -> (0 i : nat,"))
    assert boundary("p q i g j x => x") == explicit

    # A repeated domain lifts every argument under the new object.
    plan_for("box : type -> type\npack : (0 t : type) -> t -o t -o box t\n"
             "%synth use : (0 p : nat -> nat -> type, 1 x y : p 2 3) -> box (p 2 3)")
    assert encode("p x y => pack (p 2 3) y x")[1] == record("xx", (1, 2))

    # The two positions must determine the same erased argument of h.
    hidden = ("out : type -> type\na : type\nh : (0 n : nat) -> "
              "a -o out ((0 p : nat -> nat -> type) -> p n n)\n")
    plan_for(hidden + "%synth use : a -o out ((0 p : nat -> nat -> type) -> p 2 2)")
    prove("motive-index", "x => h 2 x")
    source.write_text(hidden + "%synth use : a -o out ((0 p : nat -> nat -> type) -> p 2 3)")
    run(lean, "--spine-plan", source, reject=True)

    # The nearest declaration fixes arity. A missing argument cannot
    # turn a binary family back into a global unary one.
    plan_for("p : nat -> type\n%synth use : (0 p : nat -> nat -> type, "
             "1 x : p 2 3) -> p 2 3")
    encode("p x => x")
    for malformed in [
        "p : nat -> type\n%synth use : (0 p : nat -> nat -> type, 1 x : p 2) -> p 2",
        "%synth use : (0 p : nat -> type, 1 x : p 2 3) -> p 2 3",
        "%synth use : (0 p : nat -> nat -> type, 0 a : type, 1 x : p a 3) -> p a 3",
        "out : type -> type\na : type\nh : a -o out ((0 p : nat -> type) -> a)\n"
        "%synth use : a -o out ((0 p : nat -> nat -> type) -> a)",
    ]:
        source.write_text(malformed)
        run(lean, "--spine-plan", source, reject=True)

    # A single ordinal can select the last of 1+2^128 shapes without
    # enumerating proofs. The cap affects just such a packed choice.
    wide = "a : p 1\nb : p 1\nmake : " + "p 1 -o " * 128 + "q 1\n%synth use : q 1"
    flag = "flag : q 1\n"
    plan_for(families + flag + wide)
    assert boundary("flag") == ["$boundary", "0", str(2**128)]
    assert boundary("make" + " b" * 128) == ["$boundary", str(2**128), "0"]
    four = "c : p 1\nd : p 1\n" + wide
    # With four choices per argument, the packed union overflows.
    # The one-row plan can still witness flag independently.
    plan_for(families + flag + four)
    graph, row = encode("flag")
    readback(row, relative=True, expected_graph=graph)
    outside_plan("make" + " d" * 128, row)
    plan_for(families + four)
    encode("make" + " d" * 128)

    # A selected head can reorder whole subtrees. The two occurrences
    # of p 3 keep their relative positions, including across the nested
    # choice of k or j, and g retains its own erased argument.
    plan_for(families + "k : p 5 -o p 4\nj : p 5 -o p 4\n"
             "f : p 3 -o p 4 -o p 3 -o q 3\n"
             "g : (0 n : nat) -> p 4 -o p n -o p n -o q n\n"
             "%synth use : p 3 -o p 5 -o p 3 -o q 3")
    openings = set()
    for a, b in permutations("xz"):
        for op in ("k", "j"):
            nested = f"({op} y)"
            first = boundary(f"x y z => f {a} {nested} {b}")
            moved = boundary(f"x y z => g 3 {nested} {a} {b}")
            # Only the outer head's ordinal and slack change.
            assert first[3:] == moved[3:]
            openings.update((tuple(first), tuple(moved)))
    assert len(openings) == 8
    graph, _, _ = prove("reordered", "x y z => g 3 (j y) z x")
    reject_graph(swap_vars(graph, 0, 1))
    compile_term("x y z => g (add 1 2) (j y) z x")
    run(lean, "--spine-values", dag, source, reject=True)

    # The two premise types differ only in a nested binder grade.
    # Exchanging them must also exchange their lexical addresses.
    plan_for(families + "f : (p 3 -o p 4) -o (p 3 -> p 4) -o q 3\n"
             "g : (p 3 -> p 4) -o (p 3 -o p 4) -o q 3\n"
             "%synth use : (p 3 -o p 4) -o (p 3 -> p 4) -o q 3")
    first = boundary("x y => f x y")
    moved = boundary("x y => g y x")
    assert first != moved and first[3:] == moved[3:]

    # Both n occurrences refer to the erased parameter, even under
    # the live natural binder. Removing the latter shifts n back.
    plan_for(families + "c : p 1 -o nat\n"
             "f : (0 n : nat) -> nat -o p n -o q n\n"
             "g : {0 n : nat} -> p n -o nat -o q n\n"
             "%synth use : p 1 -o p 3 -o q 3")
    first = boundary("x y => f 3 (c x) y")
    moved = boundary("x y => g y (c x)")
    assert first != moved and first[3:] == moved[3:]

    # With no producer for p, the local label can force a literal
    # directly or through a closed arithmetic target.
    plan_for(families + "g : (1 n : nat) -> p n -o q 0\n%synth use : p 3 -o q 0")
    assert encode("x => g 3 x")[1] == record("x", (1,))
    plan_for(families + "g : (1 n : nat) -> p (add n 1) -o q 0\n"
             "%synth use : p 4 -o q 0")
    graph, _, _ = prove("inverse", "x => g 3 x")
    assert "num 3\n" in graph
    reject_graph(graph.replace("num 3\n", "num 2\n", 1))

    # Repeated occurrences are one unknown. A zero product alone
    # supplies no value, but another observation may still fix it.
    plan_for(families + "g : (1 n : nat) -> p (mul n 0) -o "
             "q (add (mul n n) (mul 2 n))\n%synth use : p 0 -o q 15")
    encode("x => g 3 x")
    plan_for(families + "g : (1 n : nat) -> p (mul 7 n) -o q 0\n"
             "%synth use : p 0 -o q 0")
    encode("x => g 0 x")
    plan_for(families + "g : (1 n m : nat) -> p m -o q (add n m)\n"
             "%synth use : p 4 -o q 7")
    encode("x => g 3 4 x")

    # A gap in the image excludes that branch alone. The sibling
    # consumes the odd input while g takes the even one.
    plan_for(families + "g : (1 n : nat) -> p (mul 2 n) -o q 0\n"
             "h : q 0 -o p 3 -o q 1\n%synth use : p 3 -o p 4 -o q 1")
    encode("x y => h (g 2 y) x")

    # A wide square has a unique inverse. A mathematically innocent
    # zero factor cannot conceal an overflowing intermediate in replay.
    r = (1 << 128) - 1
    plan_for(families + "g : (1 n : nat) -> p (mul n n) -o q 0\n"
             f"%synth use : p {r*r} -o q 0")
    encode(f"x => g {r} x")
    for expr, target in [("add n 1", 0), ("mul n 3", 7), ("mul n n", 8),
                         ("mul 0 n", 1), ("add n (mul (mul n 2) 0)", 1 << 255)]:
        source.write_text(families + f"g : (1 n : nat) -> p ({expr}) -o q 0\n"
                          f"%synth use : p {target} -o q 0")
        run(lean, "--spine-plan", source, reject=True)

    # Open terms match by structure, without commuting the addends.
    open_sum = (families + "g : (1 n : nat) -> p (add n 1) -o q 0\n"
                "%synth use : (1 i : nat, 1 x : p (add i 1)) -> q 0")
    plan_for(open_sum)
    encode("i x => g i x")
    source.write_text(open_sum.replace("add i 1", "add 1 i"))
    run(lean, "--spine-plan", source, reject=True)

    # Do not choose among several compatible constants.
    source.write_text(families + "g : (1 n : nat) -> p (mul n 0) -o q 0\n"
                      "%synth use : p 0 -o q 0")
    compile_term("x => g 0 x")
    compile_term("x => g 7 x")
    run(lean, "--spine-plan", source, reject=True)
    source.write_text(families + "g : (1 n m : nat) -> p (add n m) -o q 0\n"
                      "%synth use : p 4 -o q 0")
    compile_term("x => g 1 3 x")
    compile_term("x => g 2 2 x")
    run(lean, "--spine-plan", source, reject=True)

    # The residual product fixes the two literals in declaration
    # order. Reordering the premises needs a different proof term.
    plan_for(families + "g : (1 n m : nat) -> p n -o p m -o q 0\n"
             "%synth use : p 3 -o p 4 -o q 0")
    choices = [encode(body) for body in ("g 3 4", "x => g 3 4 x", "x y => g 3 4 x y")]
    check_openings(choices)
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    outside_plan("x y => g 4 3 y x", *(row for _, row in choices))

    # Neither the rigid premise nor the result fixes a literal alone.
    # Together they force i=4 and j=3, in the original binder order.
    joint = (families + "g : (1 i j : nat) -> p (add i j) -o q (add i (mul 2 j))\n"
             "%synth use : p 7 -o q 10")
    plan_for(joint)
    graph, _, _ = prove("joint", "x => g 4 3 x")
    reject_graph(swap_arguments(graph, 0, 1))

    # Open expressions still compare in the original operand order.
    open_joint = (families + "g : (1 i j : nat) -> p (add i j) -o q (add i (mul 2 j))\n"
                  "%synth use : (1 n m : nat, 1 x : p (add n m)) -> q (add n (mul 2 m))")
    plan_for(open_joint)
    encode("n m x => g n m x")
    source.write_text(open_joint.replace("p (add n m)", "p (add m n)"))
    run(lean, "--spine-plan", source, reject=True)

    # A rank-deficient pair of linear equations isolates i. That
    # makes the last product unary and determines the remaining slots.
    triple = ("a : type\nr : nat -> nat -> nat -> type\n"
              "f : (1 i j k : nat) -> a -o r (add (add i j) k) (add j k) (mul i j)\n")
    plan_for(triple + "%synth use : a -o r 10 6 12")
    encode("x => f 4 3 3 x")
    plan_for("a : type\nr : nat -> nat -> type\n"
             "f : (1 i j k : nat) -> a -o r (add i j) (add i k)\n"
             "%synth use : a -o r 0 7")
    encode("x => f 0 0 7 x")

    # The first observation is shared by two labels, but their
    # respective live variables must remain distinct alternatives.
    parallel = ("p : nat -> nat -> type\nq : nat -> type\nr : nat -> type\n"
                "g : (1 i j k : nat) -> p (add i j) k -o q (add i (mul 2 j))\n"
                "h : q 10 -o q 10 -o r 0\n"
                "%synth use : (1 u v : nat, 1 x : p 7 u, 1 y : p 7 v) -> r 0")
    plan_for(parallel)
    assert boundary("u v x y => h (g 4 3 u x) (g 4 3 v y)") != boundary(
        "u v x y => h (g 4 3 v y) (g 4 3 u x)")
    # With distinct first observations neither one is mandatory.
    source.write_text(parallel.replace("p 7 v", "p 8 v"))
    compile_term("u v x y => h (g 4 3 u x) (g 6 2 v y)")
    run(lean, "--spine-plan", source, reject=True)

    prefix = "a : type\nr : nat -> nat -> type\n"
    def system(second, x, y):
        return (prefix + f"f : (1 i j : nat) -> a -o r (add i j) ({second})\n"
                f"%synth use : a -o r {x} {y}")
    # Dependent observations leave both choices valid. Duplicating
    # an equation cannot supply a missing pivot.
    source.write_text(system("mul 2 (add i j)", 7, 14))
    compile_term("x => f 3 4 x")
    compile_term("x => f 4 3 x")
    run(lean, "--spine-plan", source, reject=True)

    # Nonintegral, contradictory, negative, and hidden overflow cases.
    maximum = (1 << 256) - 1
    for sig in [system("add i (mul 3 j)", 7, 10), system("mul 2 (add i j)", 7, 16),
                system("add i (mul 2 j)", 10, 7),
                system(f"add (add i (mul 2 j)) (mul (mul i {maximum}) 0)", 7, 10)]:
        source.write_text(sig)
        run(lean, "--spine-plan", source, reject=True)

    # Ruling out one declaration still leaves an independent choice.
    valid = system("add i (mul 2 j)", 7, 10)
    impossible = "bad : (1 i j : nat) -> a -o r (add i j) (add i (mul 3 j))\n"
    plan_for(valid.replace("f : (1 i j :", impossible + "f : (1 i j :"))
    encode("x => f 4 3 x")
    # A huge coefficient can still multiply a genuine zero.
    plan_for(system(f"add (mul (mul i {maximum}) {maximum}) j", 5, 5))
    encode("x => f 0 5 x")

    # A producer for p can supply a different label. Restricting
    # both positions to the one local label would lose both proofs.
    plan_for(families + "c : {0 n : nat} -> p n\n"
             "g : (1 n m : nat) -> p n -o p m -o q 0\n"
             "%synth use : (1 i j : nat, 1 x : p i) -> q 0")
    assert boundary("i j x => g i j x c") != boundary("i j x => g j i c x")

    # A path determines all live arguments, even with the odd and
    # even slots far apart and a different local declaration order.
    # Closing it into a directed cycle preserves every rotation.
    def links(n, cycle, component=None):
        width = component or n
        count = n if cycle else n - 1
        names = [f"i{i}" for i in range(n)]
        order = [*range(0, n, 2), *range(1, n, 2)]
        walk = names[::2][::-1] + names[1::2]
        variables = " ".join(f"v{i}" for i in order)
        edges = [f"e{i}" for i in range(count)]
        args = "".join(f"arc v{i} v{(i+1)%n} -o " for i in range(count))
        # Two later index binders shift the slots of every premise.
        succ = [i - width + 1 if (i+1) % width == 0 else i+1 for i in range(count)]
        supply = ", ".join(f"1 {e} : arc {walk[i]} {walk[succ[i]]}"
                          for i, e in enumerate(edges))
        sig = ("arc : nat -> nat -> type\nq : nat -> type\n"
               f"g : (1 {variables} : nat) -> {args}((0 z : nat) -> nat -o q z)\n"
               f"%synth use : (1 {' '.join(names)} : nat, 0 t : type, "
               f"0 z : nat, 1 k : nat, {supply}) -> q 3")

        def body(start):
            operands = [walk[(i+start)%n] for i in order] + edges[start:] + edges[:start]
            binders = [*names, "t", "z", "k", *edges]
            return " ".join(binders) + " => g " + " ".join([*operands, "3", "k"])
        return sig, body

    path, walk = links(10, False)
    plan_for(path)
    graph, _ = encode(walk(0))
    reject_graph(swap_arguments(graph, 0, 1))
    ring, rotate = links(5, True)
    plan_for(ring)
    choices = set()
    for i in range(5):
        _, j, slack, *_ = boundary(rotate(i))
        assert int(j) + int(slack) == 4
        choices.add(j)
    assert len(choices) == 5
    graph, _, (pin, nonce, claim, proof) = prove("ring", rotate(0))
    reject_graph(swap_arguments(graph, 0, 1))
    encode(rotate(1))
    run(replay, "--verify-projection", pin, plan, full, nonce, claim, proof, reject=True)

    # Two disjoint triangles have the same local degree counts as
    # a single six-cycle, but no assignment can traverse both.
    disconnected, _ = links(6, True, component=3)
    source.write_text(disconnected)
    run(lean, "--spine-plan", source, reject=True)

    # Linear ranks count both object and natural binders. In the
    # natural context i is at 3, while j and the object x each have
    # index zero in their own contexts. The erased n is used separately.
    mixed = ("a : type\np : nat -> type\n"
             "k : {0 n : nat} -> nat -o a -o nat -o p n\n"
             "%synth use : (1 i : nat, 0 n : nat, 0 t : type, "
             "1 x : a, 0 m : nat, 0 r : nat -> type, 1 j : nat) -> p n")
    plan_for(mixed)
    graph, first = encode("i n t x m r j => k i x j")
    assert first == record("nan", (4, 2, 1))
    assert encode("i n t x m r j => k j x i")[1] == record("nan", (1, 2, 4))
    reject_graph(swap_vars(graph, 0, 3))
    reject_graph(swap_vars(graph, 0, 4))
    refute(record("nan", (2, 4, 1)), ["add", "eq"])
    refute(record("nan", (4, 2, 4)), ["add"])
    prove("scoped", "i n t x m r j => k j x i")
    plan_for("p : nat -> type\n%synth use : (0 n : nat, 1 i : nat) -> nat")
    encode("n i => i")

    # The lambda consumes a direct natural in its own scope, while
    # the sibling consumes a computed natural under the same signature.
    both = ("a : type\nb : type\np : nat -> type\nconsume : nat -o b\n"
            "make : a -o nat\nk : {0 n : nat} -> (nat -o b) -o nat -o p n\n"
            "%synth use : a -o p 3")
    body = "x => k (i => consume i) (make x)"
    plan_for(both)
    graph, _, _ = prove("mixed-natural", body)
    dag.write_text(graph)
    trace = root / "mixed.events"
    trace.write_text(run(check, "--events", dag, source))
    run(lean, "--verify-events", trace, dag, source)
    reject_graph(swap_vars(graph, 0, 1))

    # Capture the object under a new index. Its type still refers to
    # the earlier erased n under the fresh natural i.
    plan_for(families + "out : nat -> type\n"
             "step : {0 n : nat} -> p n -o nat -o q n\n"
             "k : {0 n : nat} -> (nat -o q n) -o out n\n"
             "%synth use : (0 n : nat, 1 x : p n, 0 a : type, 0 m : nat) -> out n")
    encode("n x a m => k (i => step x i)")

    # A single index determines both later premises and the result.
    # The same proof passes event replay and compact projection.
    dependent = Path(__file__).resolve().parents[1] / "examples" / "dependent.no"
    plan_for(dependent.read_text())
    graph, short, _ = prove("dependent", "n p q => build n p q", "intro")
    first = full.read_text()
    shown = readback(first, relative=True, expected_graph=graph)
    assert shown == run(lean, "--spine-proof", short, source)
    prefixes = [encode(body, "intro")[1] for body in ("build", "n => build n", "n p => build n p")]
    assert len(set([first, *prefixes])) == 4
    assert readback(relative=True) == shown
    dag.write_text(graph)
    trace.write_text(run(check, "--events", dag, source))
    run(lean, "--verify-events", trace, dag, source)

    # Neither the live index's lexical position (3) nor its term
    # position (5) is its linear rank (2). The result alone does not
    # identify the right input here. The later p n premise does.
    later = (families + "f : (1 n : nat) -> p n -o nat -o q 3\n"
             "%synth use : (1 i : nat, 0 j : nat, 0 a : type, "
             "1 x : p i, 0 m : nat, 1 k : nat) -> q 3")
    plan_for(later)
    graph, vals = encode("i j a x m k => f i x k")
    assert vals == record("ixk", (4, 2, 1))
    assert readback(opaque=True) == readback(vals, expected_graph=graph, opaque=True)
    reject_graph(swap_arguments(graph, 0, 2))
    refute(record("ixk", (1, 2, 4)), ["eq", "eq"])

    # A specialized leaf can also compete with a direct local.
    # It spends i exactly once or consumes a result-fixed literal.
    joint = (families + "f : (1 n : nat) -> p n\n"
             "k : {0 i : nat} -> p i -o p i -o q i\n%synth use : ")
    plan_for(joint + "(1 i : nat, 1 x : p i) -> q i")
    assert boundary("i x => k x (f i)") != boundary("i x => k (f i) x")
    plan_for(joint + "p 3 -o q 3")
    calls = [encode(body) for body in ("x => k x (f 3)", "x => k (f 3) x")]
    literals = []
    for graph, row in calls:
        readback(row, expected_graph=graph, opaque=True)
        full.write_text(row)
        literals.append(run(replay, "--boundary", plan, full).split())
    assert literals[0] != literals[1]
    full.write_text(run(lean, "--spine-values", source))
    assert run(replay, "--boundary", plan, full).split() in literals

    # One head and the same set of addresses. The dependency still
    # distinguishes these two applications before the last operand.
    plan_for(families + "c : {0 n : nat} -> p n\n"
             "f : (1 n : nat) -> p n -o nat -o q 3\n%synth use : nat -o nat -o q 3")
    left = boundary("i k => f i c k")
    right = boundary("i k => f k c i")
    assert left[1:3] != right[1:3] and left[3:] == right[3:]

    # Consecutive dependent binders use different levels. Matching
    # the same variable at both would spend it twice.
    twice = (families + "r : nat -> nat -> type\n"
             "f : (1 n m : nat) -> p n -o p m -o r n m\n"
             "%synth use : (1 i j : nat, 1 x : p i, 1 y : p j) -> r i j")
    plan_for(twice)
    graph, vals = encode("i j x y => f i j x y")
    assert vals != encode("f")[1]
    reject_graph(swap_arguments(graph, 0, 1))
    source.write_text(twice.replace("r i j", "r i i"))
    run(lean, "--spine-plan", source, reject=True)

    # A literal fixed by the result consumes no rank. Its position
    # in a mixed prefix can precede or follow a linear index.
    heads = twice.split("%synth")[0]
    for i, j in (("n", "3"), ("3", "n")):
        plan_for(heads + f"%synth use : (1 n : nat, 1 x : p {i}, 1 y : p {j}) -> r {i} {j}")
        assert encode(f"n x y => f {i} {j} x y")[1] == record("nxy", (4, 2, 1))

    # An erased or reusable index cannot discharge a required linear
    # address. A required linear use may occur beneath arithmetic.
    for clause in [
        "(0 i : nat, 1 j : nat) -> p i",
        "(i : nat, 1 j : nat) -> p i",
    ]:
        source.write_text(families + "f : (1 n : nat) -> p n\n%synth use : " + clause)
        run(lean, "--spine-plan", source, reject=True)

    plan_for(families + "f : (1 n : nat) -> p n\n%synth use : (1 i : nat) -> p (add i 1)")
    graph, row = encode("i => f (add i 1)")
    readback(row, expected_graph=graph, opaque=True)

    # The result fixes the expression. Its live leaves reserve their
    # own addresses in expression order, even in a product with zero.
    def live_index(binders, expr, grade="1 "):
        return (families + f"seal : {grade}k : nat. p k -o q k\n"
                f"%synth use : {binders}, 1 x : p {expr}. q {expr}")

    nested = "(add (mul i 2) j)"
    for binders, names, expr, labels, weights in [
        ("1 i j : nat", "i j", nested, "ijx", (4, 2, 1)),
        ("1 i j : nat", "i j", "(add (mul j 2) i)", "ijx", (2, 4, 1)),
        ("1 i : nat, j : nat", "i j", nested, "ix", (2, 1)),
        ("1 i : nat", "i", "(mul i 0)", "ix", (2, 1)),
        ("i : nat", "i", "(add i i)", "x", (1,)),
    ]:
        plan_for(live_index(binders, expr))
        graph, row = encode(f"{names} x => seal {expr} x")
        assert row == record(labels, weights)
        assert readback(opaque=True) == readback(row, expected_graph=graph, opaque=True)

    plan_for(live_index("i j : nat", nested, ""))
    graph, row = encode(f"i j x => seal {nested} x")
    readback(row, expected_graph=graph, opaque=True)

    # A legal independent computation still cannot stand in for the
    # single lexical natural that this earlier plan actually selected.
    plan_for("o : nat -> type\ntake : nat -o o 0\n%synth use : nat -o o 0")
    encode("i => take i")
    compile_term("i => take (add i 1)")
    run(lean, "--spine-values", dag, source, reject=True)

    # Closed subtrees are folded at planning time. A convertible
    # argument with a different tree cannot replace the recorded one.
    plan_for(live_index("1 i : nat", "(add i (add 1 1))"))
    encode("i x => seal (add i 2) x")
    compile_term("i x => seal (add i (add 1 1)) x")
    run(lean, "--spine-values", dag, source, reject=True)

    live = live_index("1 i j : nat", nested)
    plan_for(live)
    refute(record("ijx", (2, 4, 1)), ["eq", "eq"])
    # An existing direct plan keeps its caller family. A second legal
    # proof cannot enlarge the plan during projection.
    direct = f"direct : 1 i j : nat. p {nested} -o q {nested}\n"
    plan_for(live.replace("%synth", direct + "%synth"))
    encode("i j x => direct i j x")
    compile_term(f"i j x => seal {nested} x")
    run(lean, "--spine-values", dag, source, reject=True)

    for sig in [live_index("0 i : nat, 1 j : nat", nested),
                live_index("1 i : nat", "(add i i)"),
                live_index("1 i j : nat", "(add i 2)"),
                live_index("1 i : nat, j : nat", nested, "")]:
        source.write_text(sig)
        run(lean, "--spine-plan", source, reject=True)

    # Two computed arguments must also be disjoint from each other.
    pair = (families + "r : nat -> nat -> type\n"
            "take : 1 k l : nat. p k -o q l -o r k l\n"
            "%synth use : 1 i j : nat, 1 x : p (add i 1), 1 y : q (mul j 2). "
            "r (add i 1) (mul j 2)")
    plan_for(pair)
    encode("i j x y => take (add i 1) (mul j 2) x y")
    source.write_text(pair.replace("mul j 2", "mul i j"))
    run(lean, "--spine-plan", source, reject=True)

    # Even an exact premise does not authorize inventing syntax for
    # a live index left open by the result.
    source.write_text(live.replace("q k", "q 0").replace(f"q {nested}", "q 0"))
    compile_term(f"i j x => seal {nested} x")
    run(lean, "--spine-plan", source, reject=True)

    # Reusable naturals may specialize dependent products repeatedly.
    # Their lexical indices still cross erased binders. The sole
    # linear natural must remain at the grade-one argument.
    intro = ("a : type\np : nat -> type\nq : nat -> type\n"
             "c : (0 h : nat) -> p h\n"
             "f : (i : nat, 1 j : nat, k : nat) -> p i -o p j -o p k -o a -o q 0\n"
             "%synth use : (u : nat, 0 v : nat, 1 n : nat, m : nat) -> a -o q 0")
    def apply_indices(i, j, k):
        return f"u v n m x => f {i} {j} {k} (c {i}) (c {j}) (c {k}) x"

    plan_for(intro)
    graph, short, _ = prove("dependent-reuse", apply_indices("u", "n", "u"))
    choices = {tuple(boundary(apply_indices(i, "n", k))) for i, k in product("um", repeat=2)}
    assert len(choices) == 4 and tuple(short.read_text().split()) in choices

    # The graph's types and argument positions still agree after
    # changing u to an erased binder. The only remaining legal
    # specialization uses m for both unrestricted arguments.
    plan_for(intro.replace("(u :", "(0 u :"))
    encode(apply_indices("m", "n", "m"))
    magic, *nodes = graph.splitlines()
    goal_id = int(nodes[-1].split()[2])
    assert nodes[goal_id].startswith("pi w ")
    nodes[goal_id] = nodes[goal_id].replace("pi w ", "pi 0 ")
    reject_graph("\n".join([magic, *nodes]) + "\n")

    # The declaration uses three natural arguments among a type
    # parameter and an object. The two free reads spend no rank.
    plan_for("r : nat -> nat -> nat -> type\n"
             "f : (i : nat, 0 t : type, 1 x : t, 1 j : nat, k : nat) -> r i j k\n"
             "%synth use : (n : nat, 0 a : type, 1 x : a, 0 p : nat -> type, "
             "1 j : nat, 0 z : nat, k : nat) -> r n j k")
    encode("n a x p j z k => f n a x j k")

    # A unique arithmetic inverse is available at either live grade.
    plan_for("a : type\nr : nat -> nat -> type\n"
             "f : (i j : nat) -> a -o r (add i j) (add i (mul 2 j))\n"
             "%synth use : a -o r 7 10")
    encode("x => f 4 3 x")
    schema = families + "f : (i j : nat) -> p i -o p j -o q 0\n"
    plan_for(schema + "%synth use : p 3 -o p 3 -o q 0")
    assert boundary("x y => f 3 3 x y") != boundary("x y => f 3 3 y x")
    plan_for(schema + "%synth use : p 1 -o p 2 -o q 0")
    choices = [encode(body) for body in ("f 1 2", "x => f 1 2 x", "x y => f 1 2 x y")]
    check_openings(choices)
    for graph, row in choices:
        readback(row, relative=True, expected_graph=graph)
    outside_plan("x y => f 2 1 y x", *(row for _, row in choices))

    # Erased parameters can precede a live index. A nested natural
    # binder can supply its own live argument in an extended scope.
    plan_for("vec : nat -> type -> type\nout : nat -> nat -> type -> type\n"
             "f : {0 t : type} -> {0 i : nat} -> (1 j : nat) -> vec i t -o out j i t\n"
             "%synth use : (0 a : type, 0 i : nat, 1 j : nat, 1 x : vec i a) -> out j i a")
    encode("a i j x => f j x")
    plan_for(families + "out : nat -> type\nf : (1 n : nat) -> p n -o q n\n"
             "g : {0 i : nat} -> p i\nk : ((1 m : nat) -> q m) -o p 0 -o out 3\n"
             "%synth use : p 0 -o out 3")
    encode("x => k (i => f i g) x")

    # A bound natural may be used at grade zero as well as grade one.
    plan_for(families + "f : {0 i : nat} -> nat -o p i\ng : (1 i : nat) -> p i\n"
             "%synth use : (1 i : nat) -> p i")
    assert boundary("i => f i") != boundary("i => g i")

    # Unrelated dependent declarations do not separate the ordinary
    # nat permutation. Only the actually selected level is distinguished.
    # 64! exceeds a single ordinal. The original permutation layout
    # must remain available when adding prefixes cannot fit.
    tail = "nat -o " * 64
    names = [f"x{i}" for i in range(64)]
    inputs = " ".join(names)
    reverse = " ".join(reversed(names))
    ordinary = f"f : {tail}q 3\n%synth use : {tail}q 3"
    plan_for(families + ordinary)
    plain = boundary(f"{inputs} => f {reverse}")
    plan_for(families + "other : (1 i : nat) -> p i\n" + ordinary)
    assert boundary(f"{inputs} => f {reverse}") == plain
    plan_for(families + f"f : (1 i : nat) -> {tail}q i\n"
             f"%synth use : (1 j : nat) -> {tail}q j")
    # Adding one outer rank doubles the product. Existing ranks stay
    # put and their complementary factors double.
    extended = boundary(f"j {inputs} => f j {reverse}")
    assert extended[1:3] == [str(1 << len(names)), "1"]
    assert extended[3::2] == plain[1::2]
    assert extended[4::2] == [str(2 * int(w)) for w in plain[2::2]]

    # Ordinary arguments can precede the dependent one. The selected
    # declaration restores its own order without another permutation.
    ordered = (families + "a : type\nf : a -o ((1 n : nat) -> p n -o q n)\n"
               "g : (1 n : nat) -> p n -o a -o q n\n")
    plan_for(ordered + "%synth use : (1 i : nat, 1 u : a, 1 x : p i) -> q i")
    graph, first, _ = prove("telescope", "i u x => f u i x")
    other = boundary("i u x => g i x u")
    first = first.read_text().split()
    assert first[:3] != other[:3] and first[3:] == other[3:]
    reject_graph(swap_arguments(graph, 0, 1))
    plan_for(ordered + "%synth use : a -o p 3 -o q 3")
    encode("u x => f u 3 x")

    # Two live indices with an independent natural between them.
    # Changing just the second live argument keeps the natural count
    # but invalidates its uses in the final premise and result.
    plan_for("p : nat -> type\nq : nat -> nat -> type\n"
             "f : (1 i : nat) -> p i -o nat -o ((1 j : nat) -> p j -o q i j)\n"
             "%synth use : (1 n : nat, 0 z : nat, 1 x : p n, "
             "1 m : nat, 1 y : p m, 1 k : nat) -> q n m")
    graph, _ = encode("n z x m y k => f n x k m y")
    reject_graph(swap_arguments(graph, 2, 3))

    # Type substitution creates a new independent nat binder. It
    # must not displace the later source slots for i and j.
    mixed_order = ("a : type\nb : type\np : nat -> type\nout : type -> nat -> nat -> type\n"
                   "make : b -o nat\nf : a -o ((0 t : type) -> t -o "
                   "((0 i : nat) -> p i -o ((1 j : nat) -> p j -o out t i j)))\n")
    plan_for(mixed_order + "%synth use : (1 n m : nat, 0 i : nat, "
             "1 u : a, 1 x : p i, 1 y : p m) -> out nat i m")
    graph, _ = encode("n m i u x y => f u nat n i x m y")
    reject_graph(swap_arguments(graph, 2, 5))

    # The sole index m is reserved for the later dependent argument.
    # The earlier natural must come from make, even though both
    # operands have type nat. An alternative erased expression may
    # convert to 3 but is absent from the selected telescope.
    plan_for(mixed_order + "%synth use : (1 m : nat, 1 u : a, 1 v : b, "
             "1 x : p 3, 1 y : p m) -> out nat 3 m")
    encode("m u v x y => f u nat (make v) 3 x m y")
    compile_term("m u v x y => f u nat (make v) (add 1 2) x m y")
    run(lean, "--spine-values", dag, source, reject=True)

    # A reservation also crosses a lambda in a different operand.
    plan_for(families + "a : type\nmake : a -o nat\n"
             "f : (a -o nat) -o ((1 n : nat) -> p n -o q n)\n"
             "%synth use : (1 i : nat, 1 x : p i) -> q i")
    encode("i x => f (a => make a) i x")

    # A closed constant does not discharge the linear input.
    identity = families + "f : p 3\n%synth use : (1 x : p 3) -> p 3"
    source.write_text(identity.replace("(1 x :", "(x :"))
    unused = compile_term("x => f")
    plan_for(identity)
    encode("x => x")
    reject_graph(unused.replace("pi w ", "pi 1 "))
    # Either slot may use a constant. Only the original address is
    # permuted, even when a declaration can instantiate at that type.
    plan_for(families + "f : p 3\ng : {0 n : nat} -> p n\n"
             "k : p 3 -o p 3 -o q 3\n%synth use : p 3 -o q 3")
    ports = record("a", (1,), compact=True).split()[1:]
    seen = set()
    for c in ("f", "g"):
        for first, last in permutations((c, "x")):
            _, j, slack, *reads = boundary(f"x => k {first} {last}")
            assert reads == ports and int(j) + int(slack) == 3
            seen.add(j)
    assert len(seen) == 4
    refute("$values 4 0 " + " ".join(ports) + "\n", ["add"])

    # The same natural slot can take a direct variable or a global
    # value. They have distinct application forms in the event graph.
    plan_for(families + "zero : nat\nf : nat -o nat -o p 0\n%synth use : nat -o p 0")
    assert boundary("i => f i zero") != boundary("i => f zero i")

    # Count vectors distinguish two one-input arguments of different
    # types. All four partitions recover the original lexical inputs.
    plan_for(families + "a : p 1\nb : p 2\nf : p 1 -o p 2 -o q 1\n"
             "k : q 1 -o q 1 -o q 2\n%synth use : p 1 -o p 2 -o q 2")
    seen = {tuple(boundary(f"x y => k (f {i} {j}) (f {u} {v})"))
            for i, u in permutations("ax") for j, v in permutations("by")}
    assert len(seen) == 4

    # The additive premise can share one capture or both, despite
    # having different numbers of slots in each arm. Another input
    # of exactly the same type cannot stand in for a shared capture.
    partial = (families + "c : p 3\nf : p 3 -o p 3 -o q 1\n"
               "g : p 3 -o p 3 -o p 3 -o q 2\nk : (q 1 & q 2) -o p 3 -o q 3\n"
               "%synth use : (1 x y : p 3) -> q 3")
    one = "x y => k <f c x, g x c c> y"
    source.write_text(partial.replace("(1 x y :", "(x y :"))
    good = compile_term(one)
    cross = compile_term("x y => k <f c x, g y c c> y")
    plan_for(partial)
    assert good.replace("pi w ", "pi 1 ") == compile_term(one)
    reject_graph(cross.replace("pi w ", "pi 1 "))
    prove("competition", one)
    assert sum(map(int, boundary("x y => k <f x y, g c y x> c")[1:3])) == 11

    # Interleaved classes have independent choices. Each appears
    # twice, so a flat table of possible suffix profiles is huge.
    n = 32
    labels = [f"p {i}" for i in range(n)]
    constants = [f"c{i}" for i in range(n)]
    locals_ = [f"x{i}" for i in range(n)]
    declarations = "".join(f"{c} : {a}\n" for c, a in zip(constants, labels))

    def interleaved(domains):
        supply = " -o ".join([*labels, "q 0"])
        forward = " -o ".join([*domains, *domains, "q 0"])
        reverse = " -o ".join([*reversed(domains), *domains, "q 0"])
        return (families + declarations + f"k : {forward}\nj : {reverse}\n"
                f"%synth use : {supply}")

    plan_for(interleaved(labels))
    names = " ".join(locals_)
    first = boundary(f"{names} => k {' '.join(constants)} {names}")
    other = boundary(f"{names} => j {' '.join(reversed(constants))} {names}")
    assert first[:3] != other[:3] and first[3:] == other[3:]
    source.write_text(interleaved(labels[:-1] + labels[:1]))
    run(lean, "--spine-plan", source, reject=True)

    # A repeated type has one choice of positions plus a real
    # address permutation. Duplicate constants have no linear ranks.
    head = "k : " + "p 0 -o " * 64 + "q 0\n"
    plan_for(families + "a : p 0\nb : p 0\n" + head + "%synth use : "
             + "p 0 -o " * n + "q 0")
    vals = boundary(f"{' '.join(locals_)} => k " + "b " * n + " ".join(locals_))
    assert sum(map(int, vals[1:3])) + 1 == comb(64, n) * 2**n
    assert len(vals) == 3 + 2*n

    # 128 choices of local position and 4^127 choices of reusable
    # heads would overflow a single conditional ordinal.
    source.write_text(families + four.replace("use : q 1", "use : p 1 -o q 1"))
    run(lean, "--spine-plan", source, reject=True)

    # A linear closure can consume h once, even though its bound x
    # is reusable. Changing g to accept a reusable argument forbids that capture.
    plan_for(families + "g : (p 3 -> p 4) -o q 3\n%synth use : (p 3 -o p 4) -o q 3")
    graph, row = encode("h => g (x => h x)")
    readback(row, expected_graph=graph, opaque=True)

    # Other declarations cannot force an impossible grade or count
    # on the valid choice. Each bad declaration also fails on its own.
    for clause, arg in [
        ("f : p 3 -o p 4 -o q 3\ng : p 4 -o p 4 -o q 3\n"
         "%synth use : p 3 -o p 4 -o q 3", "x y => f x y"),
        ("f : (p 3 -o p 4) -o q 3\ng : (p 3 -> p 4) -> q 3\n"
         "%synth use : (p 3 -o p 4) -o q 3", "x => f x"),
    ]:
        plan_for(families + clause)
        encode(arg)
        source.write_text(families + clause.split("\n", 1)[1])
        run(lean, "--spine-plan", source, reject=True)

    # Matching result types are insufficient. Multiplicities and
    # grades inside the premises also matter.
    # Four demands for three inputs must fail before a carry can make
    # 1 + 1 + 1 + 4 look like 1 + 2 + 4.
    for clause in [
        "k : (0 n : nat) -> p n -o q n\n%synth use : p 4 -o q 3",
        "k : (0 n : nat) -> p n -> q n\n%synth use : p 3 -o q 3",
        "k : (0 n : nat) -> q (add n 1) -o q n\n%synth use : q 0",
        "k : (0 n : nat) -> p n -o p n -o p n -o p n -o q n\n"
        "%synth use : p 3 -o p 3 -o p 3 -o q 3",
    ]:
        source.write_text(families + clause)
        run(lean, "--spine-plan", source, reject=True)

    # Extend Route with interleaved declarations. Each arm chooses a
    # finish operation and a packing operation in that order. The dense
    # ordinals skip unrelated declarations and preserve erased arguments.
    route = Path(__file__).resolve().parents[1] / "examples" / "route.no"
    extra = ("collect : {0 a : type} -> {0 n : nat} -> vec n a -o vec n a -o chunk n a\n"
             "seal : (0 a : type, 0 n : nat) -> vec n a -o chunk n a -o out n a\n"
             "glue : (0 n : nat, 0 a : type) -> vec n a -o vec n a -o chunk n a\n")
    plan_for(route.read_text().replace("%synth", extra + "%synth"))
    body = "n a x y z => <seal a n z (collect x y), finish (glue n a z y) x>"
    graph, short, _ = prove("choices", body, "route")
    readback(full.read_text(), expected_graph=graph, opaque=True)
    for path, compact in ((full, False), (short, True)):
        left = record("aaa", (4, 2, 1), compact=compact).split()[1:]
        right = record("aaa", (1, 2, 4), compact=compact).split()[1:]
        assert path.read_text().split()[1:] == ["1", "0", "1", "1", *left, "0", "1", "2", "0", *right]
    bad = full.read_text().split()
    bad[3:5] = ["3", "0"]  # Only ordinals 0 through 2 can choose a packer.
    refute(" ".join(bad) + "\n", ["add"])

    # The source fixes both pack/finish trees. Enumerate the independent
    # input permutations, with the nearest binder z at weight one.
    source = route
    plan.write_text(run(lean, "--spine-plan", source))
    opening = root / "route.boundary"
    arms = {f"finish (pack {x} {y}) {z}": tuple(1 << "zyx".index(v) for v in (x, y, z))
            for x, y, z in permutations("xyz")}
    choices = {}
    for left, right in product(arms, repeat=2):
        graph, values = encode(f"n a x y z => <{left}, {right}>", "route")
        choices[values] = graph
        assert values == record("aaa", arms[left], arms[right])
        opening.write_text(record("aaa", arms[left], arms[right], compact=True))
        run(lean, "--link-spine", source, plan, opening)
    chosen = run(lean, "--spine-values", source)
    readback(opaque=True, expected_graph=choices[chosen])
    # Totals of six and eight compensate globally. Each arm needs seven.
    refute(record("aaa", (1, 1, 4), (2, 2, 4)), ["add", "add"])
    graph, _, _ = prove("route", "n a x y z => <finish (pack x y) z, finish (pack z y) x>", "route")
    readback(full.read_text(), expected_graph=graph, opaque=True)
    # A different choice in only one arm must survive compact expansion.
    other, values = encode("n a x y z => <finish (pack y x) z, finish (pack z y) x>", "route")
    readback(values, expected_graph=other, opaque=True)
    dag.write_text(graph)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    for bad in (values + " 0", values.rsplit(" ", 1)[0]):
        full.write_text(bad)
        run(lean, "--spine-proof", full, source, reject=True)

    # Read the original literate file. Swapping methods changes the
    # opening even though the result type and public plan stay fixed.
    source = route.with_name("theme.lno")
    plan.write_text(run(lean, "--spine-plan", source))
    first, left = encode("<foreground, background>", "swatch")
    second, right = encode("<background, foreground>", "swatch")
    assert first != second and left != right
    assert readback(left, expected_graph=first) != readback(right, expected_graph=second)
    dag.write_text(second)
    run(lean, "--link-spine", source, plan, full, dag)
    dag.write_text(first)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    full.write_text(left)
    run(lean, "--link-spine", source, plan, full, dag)

    # A single call suffices in either arm. The right arm alone
    # must still carry its own instance when the left is a constructor.
    one = []
    for body in ("<foreground, black>", "<black, foreground>"):
        graph, values = encode(body, "swatch")
        dag.write_text(graph)
        run(lean, "--link-spine", source, plan, full, dag)
        one.append(values)
    assert len({left, right, *one}) == 4

    # Rust accepts a pair of constructors. The class proof must
    # actually call a method or helper.
    compile_term("<black, white>", "swatch")
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # The first call may also occur in the second argument of a
    # linear function. Neither argument alone must contain a call.
    source = root / "apply.no"
    plan_for("""%data flag : type where
  high : flag
  low : flag
%class bounds a where
  upper : a
  lower : a
%instance bounds flag where
  upper = high
  lower = low
%synth use : 1 f : flag -o flag -o flag. flag
""")
    _, left = encode("f => f upper low")
    _, right = encode("f => f low upper")
    assert left != right
    compile_term("f => f high low")
    run(lean, "--spine-values", dag, source, reject=True)

    readback(left)
    readback(right)

    # Bare and applied class heads keep their exact caller and hidden
    # evidence order. Source-only readback uses the same full record.
    source = route.with_name("dispenser.lno")
    plan.write_text(run(lean, "--spine-plan", source))
    callers = set()
    for body in ("readLamp", "afterFeed", "x => readLamp x", "x => afterFeed x"):
        graph, values = encode(body, "inspect")
        shown = readback(values, expected_graph=graph)
        assert "{dispenser}" in shown and "@" not in shown
        callers.add(shown)
    assert len(callers) == 4
    values = run(lean, "--spine-values", source)
    assert readback() == readback(values)
    full.write_text(values.rstrip() + " 0\n")
    run(lean, "--spine-proof", full, source, reject=True)

    # A mixed package keeps the chosen payload, even when the
    # source-only search would choose a shorter chain.
    source = route.with_name("winch.lno")
    plan.write_text(run(lean, "--spine-plan", source))
    shown = set()
    for caller in ("reversed", "x => reversed x", "x => readHook (invert x)"):
        term_body = f"r k => k ({caller}) <p h => h, <p h => h, p h => h>>"
        actual, values = encode(term_body, "test")
        shown.add(readback(values, expected_graph=actual))
    assert len(shown) == 3
    assert readback() == readback(run(lean, "--spine-values", source))
    full.write_text(values.rstrip() + " 0\n")
    run(lean, "--spine-proof", full, source, reject=True)

    # A complete set of open equations yields a public caller only.
    source = route.with_name("ticket.lno")
    term.write_text(run(lean, "--spine-proof", source))
    dag.write_text(run(check, "--compile-proof", term, source))
    run(lean, "--verify-closed", source, dag)
    for args in [("--spine-plan",), ("--spine-values",), ("--spine-values", dag),
                 ("--spine-proof", full)]:
        run(lean, *args, source, reject=True, reason="no private choice")

    # The log order is compulsory. Both sign choices round-trip through
    # the same plan with different full and compact records.
    source = route.with_name("drift.lno")
    article = source.read_text()
    plan.write_text(run(lean, "--spine-plan", source))
    choices = [encode(f"d x y => <fst d y x, snd d {order}>", "sample")
               for order in ("x y", "y x")]
    assert choices[0][1] != choices[1][1]
    for i, (graph, row) in enumerate(choices):
        readback(row, expected_graph=graph)
        dag.write_text(graph)
        full.write_text(choices[1-i][1])
        run(lean, "--link-spine", source, plan, full, dag, reject=True)
    assert readback() == readback(run(lean, "--spine-values", source))
    full.write_text(choices[0][1])
    dag.write_text(choices[0][0])
    # The same filename and one bind graph cannot hide a changed law.
    source = root / "drift.lno"
    source.write_text(article.replace("(fst d y x)", "(fst d x y)"))
    assert run(lean, "--spine-plan", source) != plan.read_text()
    run(lean, "--verify-closed", source, dag, reject=True)
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, full, reject=True)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # A dependent projection retains the index under a type alias.
    source = root / "branch.no"
    plan_for("""%use foundation
ticket : nat -> type
seat : nat -> type
desk : type = (0 n : nat. ticket n -o seat n) & (0 j : nat. ticket j -o seat j)
%synth use : 0 i : nat, 1 f : desk, 1 x : ticket i. seat i & seat i
first : 0 i : nat, 0 f : desk, 0 x : ticket i.
  eq (seat i) (fst (use i f x)) (fst f i x) = n h u => refl (seat n) (fst h n u)
""")
    for side in ("fst", "snd"):
        graph, row = encode(f"i f x => <fst f i x, {side} f i x>")
        readback(row, expected_graph=graph)

    # A swapped call relates the first two leaves. The last choice stays
    # independent even though all three leaves have identical types.
    source = root / "comparison.no"
    prefix = """%use foundation
sample : type
reading : type
reader : type = sample -o sample -o reading
%synth use : 1 f : reader, 1 x y : sample. reading & (reading & reading)
"""
    equation = """related : 0 f : reader, 0 x y : sample.
  eq reading (fst (use f x y)) (fst (snd (use f y x))) =
    f x y => refl reading (fst (use f x y))
"""
    plan_for(prefix + equation)
    orders = ("x y", "y x")
    choices = [encode(f"f x y => <f {a}, <f {b}, f {c}>>")
               for a, b in permutations(orders) for c in orders]
    assert len({row for _, row in choices}) == 4
    for graph, row in choices:
        readback(row, expected_graph=graph)
    dag.write_text(choices[0][0])
    full.write_text(choices[1][1])
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    assert readback() == readback(run(lean, "--spine-values", source))

    # The literal can be on the left. Under the reversed call, its
    # matching caller must use the second lexical address first.
    pin = """fixed : 0 f : reader, 0 x y : sample.
  eq reading (f x y) (snd (snd (use f y x))) = f x y => refl reading (f x y)
"""
    plan_for(prefix + equation + pin)
    for graph, _ in choices[::2]:
        reject_graph(graph)
    for graph, _ in choices[1::2]:
        dag.write_text(graph)
        readback(run(lean, "--spine-values", dag, source), expected_graph=graph)

    # A contradiction still has a public plan. Neither asking the
    # solver nor reusing a previously accepted witness can satisfy it.
    same = equation.replace("related", "same").replace("use f y x", "use f x y")
    plan_for(prefix + equation + same)
    run(lean, "--spine-values", source, reject=True, reason="no caller in this plan")
    reject_graph(choices[0][0])

    # Each index appears once under erasure and once live. Rotate the
    # samples while exchanging i and j. Both positions of the erased
    # argument must follow the original binder names under substitution.
    source = root / "probe.no"
    samples = [f"x{k}" for k in range(7)]
    xs = " ".join(samples)
    shifted = " ".join(samples[1:] + samples[:1])
    inverse = " ".join(samples[-1:] + samples[:-1])
    probe = "0 k : nat. nat -o nat -o " + "sample -o " * len(samples)
    domains = f"0 d : probe, 0 i j : nat, 0 {xs} : sample"
    args = f"d i j {xs}"
    left = f"(fst (meter {args}))"
    right = f"(snd (meter d j i {shifted}))"
    rotating = f"""%use foundation
sample : type
voltage : nat -> type
fault : nat -> type
probe : type = ({probe}voltage k) & ({probe}fault k)
%synth meter : 1 d : probe, 1 i j : nat, 1 {xs} : sample. voltage i & voltage j
rotation : {domains}.
  eq (voltage i) {left} {right} = {args} => refl (voltage i) {right}
"""
    plan_for(rotating)
    choices = [encode(f"{args} => <fst d i {a} {xs}, fst d j {b} {inverse}>", "meter")
               for a, b in permutations(("i j", "j i"))]
    assert choices[0][1] != choices[1][1]
    for graph, row in choices:
        readback(row, expected_graph=graph)
    dag.write_text(choices[0][0])
    full.write_text(choices[1][1])
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    assert readback() == readback(run(lean, "--spine-values", source))

    # A pin on one projection fixes the whole connected component.
    source.write_text(rotating + f"""fixed : {domains}.
  eq (voltage i) (fst d i i j {xs}) {left} = {args} => refl (voltage i) {left}
""")
    term.write_text(run(lean, "--spine-proof", source))
    assert run(check, "--compile-proof", term, source) == choices[0][0]
    run(lean, "--spine-plan", source, reject=True, reason="no private choice")
    run(lean, "--verify-closed", source, dag)
    dag.write_text(choices[1][0])
    run(lean, "--verify-closed", source, dag, reject=True)

    # A recursive operand may run before its sibling spends a token.
    # Both concrete addresses remain eligible in either argument order.
    for ty, nested in [("a -o token -o a", "f (f u {x}) {y}"),
                       ("token -o a -o a", "f {x} (f {y} u)")]:
        first = nested.format(x="v", y="w")
        plan_for(f"""%use foundation
a : type
token : type
%synth use : f : ({ty}), 1 u : a, 1 v w : token. a & a
tip : 0 f : ({ty}), 0 u : a, 0 v w : token.
  eq a (fst (use f u v w)) ({first}) = f u v w => refl a ({first})
""")
        second = nested.format(x="w", y="v")
        orders = [encode(f"f u v w => <{first}, {body}>") for body in (first, second)]
        assert orders[0][1] != orders[1][1]
        readback(orders[1][1], expected_graph=orders[1][0])
    # A cycle with no seed cannot fill the unobserved component.
    source.write_text("""%use foundation
a : type
b : type
%synth use : f : (b -o b), 1 x : a. a & b
tip : 0 f : (b -o b), 0 x : a. eq a (fst (use f x)) x = f x => refl a x
""")
    run(lean, "--spine-plan", source, reject=True)

    # Only step is available. Compute its positive paths from red
    # independently of the planner. Returning to red takes all three
    # steps in the first system. In the second, amber is unreachable.
    source = root / "findAction.no"
    states = ("red", "green", "amber")
    cycle = {"red": "green", "green": "amber", "amber": "red"}
    for successor in (cycle, {**cycle, "green": "red", "amber": "amber"}):
        cases = "".join(f"    {x} => {y}\n" for x, y in successor.items())
        prefix = """%use foundation
%data color : type where
  red : color
  green : color
  amber : color
%class action a where
  step : a -o a
%instance action color where
  step x = case x of
""" + cases
        plans = {}
        for target in states:
            predicate = f"f => eq color (f red) {target}"
            text = prefix + f"%synth findAction : refine (color -o color) ({predicate})\n"
            plan_for(text)
            public = plan.read_text()
            assert public.startswith("NO-NAT-1 ") and "\nv\n" in public
            plans[target] = text, public, predicate

        actual, body, traces = "red", "x", []
        for _ in states:
            actual, body = successor[actual], f"step ({body})"
            text, public, predicate = plans[actual]
            source.write_text(text)
            plan.write_text(public)
            package = (f"pack (color -o color) ({predicate}) "
                       f"(x => {body}) (refl color {actual})")
            graph, values = encode(package, "findAction")
            dag.write_text(graph)
            run(lean, "--link-spine", source, plan, full, dag)
            run(replay, "--boundary", plan, full)
            traces.append((actual, values))
        assert len({values for _, values in traces}) == len(states)

        if successor == cycle:
            twice = "twice : [action A]. A ⊸ A = x => step (step x)\n"
            observation = plans["amber"][0].replace("%instance", twice + "%instance")
            # The identity reaches red without calling a class method.
            compile_term(package.replace(body, "x"), "findAction")
            run(lean, "--spine-values", dag, source, reject=True)

            # The final proof is erased. Its endpoint and the foundation
            # binder still have to match, as does pack's argument order.
            lines = graph.splitlines()
            root_app = lines[1 + int(lines[-1].split()[-1])]
            proof_app = 1 + int(root_app.split()[-1])
            wrong = next(i for i, row in enumerate(lines[1:]) if row.startswith("const green "))
            lines[proof_app] = lines[proof_app].rsplit(" ", 1)[0] + f" {wrong}"
            reject_graph("\n".join(lines) + "\n")
            reject_graph(swap_arguments(graph, 0, 1))
            lines = graph.splitlines()
            eq = next(row for row in lines if row.startswith("def eq "))
            binder = 1 + int(eq.split()[2])
            lines[binder] = lines[binder].replace("pi 0 ", "pi 1 ")
            reject_graph("\n".join(lines) + "\n")

        # Test each reachable assignment against every other endpoint.
        # In particular all three fail on the unreachable amber tape.
        for target, (text, public, _) in plans.items():
            source.write_text(text)
            plan.write_text(public)
            for actual, values in traces:
                if actual != target:
                    refute(values)

    # Project search output unchanged. Different choices of term are
    # allowed, including short functions and expanded package arguments.
    plan_for(observation)
    graph = run(no, "--proof-graph", source)
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source)
    full.write_text(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, full, dag)
    run(replay, "--boundary", plan, full)

    # For any given payload, expanding pack or refl never changes its
    # opening. Eta-expanding the payload does change the checked caller.
    packed = "pack (color -o color) (f => eq color (f red) amber)"
    intro = "b k => k"
    calls = ("twice", "x => twice x", "x => step (step x)")
    records = {}
    for head, proof, call in product((packed, intro), ("refl color amber", "p h => h"), calls):
        graph, values = encode(f"{head} ({call}) ({proof})", "findAction")
        dag.write_text(graph)
        run(lean, "--link-spine", source, plan, full, dag)
        assert records.setdefault(call, values) == values
    short, long, chain = records.values()
    assert len({short, long, chain}) == 3
    assert len({readback(v) for v in (short, long, chain)}) == 3

    # Transfer just the differences between bare and applied twice
    # onto a two-call path. No short function can encode that path.
    mixed = [s if s != l else c for s, l, c in
             zip(short.split(), long.split(), chain.split(), strict=True)]
    refute(" ".join(mixed) + "\n")
    run(lean, "--spine-proof", full, source, reject=True)
    for bad in (b"\xff", b"$boundary\n", short.rstrip().encode() + b" 0\n"):
        full.write_bytes(bad)
        run(lean, "--spine-proof", full, source, reject=True)
    graph, _ = encode("b k => k (x => twice x) (p h => h)", "findAction")
    dag.write_text(graph)
    full.write_text(short)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # Under b, k and x the argument to twice must be x. Neither the
    # continuation nor its result type may escape into the function.
    header, *nodes, binding = graph.splitlines()

    def left_child(node):
        return int(nodes[node].split()[1])

    body = left_child(left_child(int(binding.split()[-1])))
    caller = int(nodes[left_child(body)].split()[2])
    arg = left_child(caller)
    for depth in (1, 2):
        changed = nodes.copy()
        changed[arg] = f"app {left_child(arg)} {nodes.index(f'var {depth}')}"
        reject_graph("\n".join([header, *changed, binding, ""]))

    # Change only the erased identity to p h => p. Rebuild these nodes
    # separately because the original identity can be shared in the DAG.
    prefix = nodes[:body]
    prefix.extend([f"lam {nodes.index('var 1')}", f"lam {body}",
                   f"app {left_child(body)} {body + 1}", f"lam {body + 2}", f"lam {body + 3}"])
    wrong = binding.rsplit(" ", 1)[0] + f" {body + 4}"
    reject_graph("\n".join([header, *prefix, wrong, ""]))

    # These actions can return either of the first two states from any
    # input. Every nonempty composition is constant, so no shared
    # function can restore lowered and raised simultaneously.
    source = root / "bounds.no"
    states = ("lowered", "raised", "ajar")
    prefix = """%use foundation
%data gate : type where
  lowered : gate
  raised : gate
  ajar : gate
%class position a where
  down : a -o a
  up : a -o a
%instance position gate where
"""
    for op, target in zip(("down", "up"), states):
        prefix += f"  {op} x = case x of\n"
        prefix += "".join(f"    {state} => {target}\n" for state in states)

    def ask(a, b):
        test = f"f => eq gate (f lowered) {a} & eq gate (f raised) {b}"
        plan_for(prefix + f"%synth bounds : refine (gate -o gate) ({test})\n")
        return test

    def constant(op, target):
        test = ask(target, target)
        results = []
        for inner in ("x", "(down x)", "(up x)"):
            term_text = (f"pack (gate -o gate) ({test}) (x => {op} {inner}) "
                         f"<refl gate {target}, refl gate {target}>")
            _, values = encode(term_text, "bounds")
            results.append(values)
        return results

    low = constant("down", "lowered")
    high = constant("up", "raised")

    def cross(left, right):
        # Each input's flow begins with its public initial-state pins.
        # Locate the two blocks from those pins, without fixing a width.
        layout = [row.split()[0] for row in plan.read_text().splitlines()
                  if row.startswith(("k ", "v"))]
        first = layout.index("v")
        split = layout.index("k", first)
        second = layout.index("v", split)
        width = split - first
        a, b = left.split(), right.split()
        candidate = " ".join(a[:1 + width] + b[1 + width:]) + "\n"
        assert candidate not in (left, right)

        # Each lane separately satisfies all its arithmetic. Only
        # constraints reaching the shared part of the tape may fail.
        cells, _, rows = cells_and_rows(candidate)
        for op, *args in rows:
            if op in ("eq", "add") and max(map(int, args)) < second + width:
                values = [cells[int(i)] for i in args]
                assert sum(values[:-1]) == values[-1]
        refute(candidate)

    for left, right, x, y in ((low, high, "lowered", "raised"),
                              (high, low, "raised", "lowered")):
        ask(x, y)
        run(lean, "--spine-values", source, reject=True)
        for single in left + right:
            refute(single)
        for a, b in product(left, right):
            cross(a, b)

    # Same length, same final action, different first actions.
    ask("lowered", "lowered")
    cross(low[1], low[2])
    cross(low[2], low[1])

    # A common rotation must restore all observed positions. The proof
    # tree follows the left association of the public observations.
    source = root / "restore.no"

    def wheel(states, inputs, *, idle=False, outputs=None, rings=None):
        lines = ["%use foundation", "%data dial : type where"]
        lines.extend(f"  {x} : dial" for x in states)
        lines.extend(["%class motion a where", "  turn : a -o a"])
        if idle:
            lines.append("  rest : a -o a")
        lines.extend(["%instance motion dial where", "  turn x = case x of"])
        for ring in rings or (states,):
            for a, b in zip(ring, ring[1:] + ring[:1], strict=True):
                lines.append(f"    {a} => {b}")
        if idle:
            lines.append("  rest x = x")
        pairs = zip(inputs, inputs if outputs is None else outputs, strict=True)
        tests = " & ".join(f"eq dial (f {a}) {b}" for a, b in pairs)
        lines.append(f"%synth restore : refine (dial -o dial) (f => {tests})")
        return "\n".join(lines) + "\n"

    def rotation(inputs, turns, outputs=None):
        body = "turn (" * turns + "x" + ")" * turns
        outputs = inputs if outputs is None else outputs
        tests = " & ".join(f"eq dial (f {a}) {b}" for a, b in zip(inputs, outputs, strict=True))
        evidence = f"refl dial {outputs[0]}"
        for x in outputs[1:]:
            evidence = f"<{evidence}, refl dial {x}>"
        return f"pack (dial -o dial) (f => {tests}) (x => {body}) ({evidence})"

    def project_rotation(text, witness):
        plan_for(text)
        graph, values = encode(witness, "restore")
        dag.write_text(graph)
        run(lean, "--verify-closed", source, dag)
        run(lean, "--link-spine", source, plan, full, dag)
        run(replay, "--boundary", plan, full)
        return graph, values

    compass = ("north", "east", "south", "west")
    repeated = compass + compass[:1]
    project_rotation(wheel(compass, repeated), rotation(repeated, len(compass)))
    graph, values = project_rotation(wheel(compass, compass), rotation(compass, len(compass)))
    crossed = (compass[1], compass[0], *compass[2:])
    assert run(lean, "--spine-values", source) == values
    plan_for(wheel(compass, compass, outputs=crossed))
    run(lean, "--spine-proof", source, reject=True)
    run(lean, "--spine-values", source, reject=True)
    reject_graph(graph)
    run(lean, "--verify-closed", source, dag, reject=True)
    refute(values)

    # The original plan fits with all n^2 steps. Its final complete
    # revolution would be lost if we always used the n*(n-1) bound.
    days = ("mon", "tue", "wed", "thu", "fri", "sat", "sun")
    inputs = days[:2]
    text = wheel(days, inputs, idle=True)
    _, values = project_rotation(text, rotation(inputs, len(days) ** len(inputs)))
    # A supplied record retains every turn even when rest alone would work.
    readback(values)
    _, slots, _ = cells_and_rows(values)

    # The public frame uses up to 31 source bytes per slot. Add enough
    # to exhaust the original plan's remaining room without changing LF.
    slot_limit, bytes_per_word = 4096, 31
    room = slot_limit - len(slots)
    padded = "#" + "x" * (bytes_per_word * (room + 1)) + "\n" + text
    plan_for(padded)
    run(lean, "--verify-closed", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)
    project_rotation(padded, rotation(inputs, len(days)))

    # Public words alone can exhaust the slot limit without affecting LF.
    source.write_text("#" + "x" * (bytes_per_word * slot_limit) + "\n" + text)
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-closed", source, dag)
    run(lean, "--spine-plan", source, reject=True)

    # The same action drives disjoint cycles of length 3 and 5.
    # The last position on both takes 14 turns. Returning to both
    # starting positions takes 15 because the path must be nonempty.
    rings = (("a0", "a1", "a2"), ("b0", "b1", "b2", "b3", "b4"))
    inputs = tuple(r[0] for r in rings)
    period = lcm(*(len(r) for r in rings))
    for steps in (period - 1, period):
        outputs = tuple(r[steps % len(r)] for r in rings)
        text = wheel(rings[0] + rings[1], inputs, outputs=outputs, rings=rings)
        _, manual = project_rotation(text, rotation(inputs, steps, outputs))
        for path in (dag, full, plan):
            path.unlink()
        assert run(lean, "--spine-values", source) == manual

    # These transpositions do not commute. The three observations
    # require x first and k last. Exercise local names that might be
    # shadowed by generated binders, then move the methods to a sibling.
    source = root / "show.no"
    colors = "%data color : type where\n  r : color\n  p : color\n  z : color\n"
    ops = "%class move a where\n  x : a -o a\n  k : a -o a\n"
    implementation = """%instance move color where
  x a = case a of
    r => p
    p => r
    z => z
  k a = case a of
    r => r
    p => z
    z => p
"""
    goal = ("%synth show : refine (color -o color)\n"
            "  (f => eq color (f r) z & (eq color (f p) r & eq color (f z) p))\n")
    body = "b h => h (a => k (x a)) <refl color z, <refl color r, refl color p>>"
    plan_for("%use foundation\n" + colors + ops + implementation + goal)
    _, manual = encode(body, "show")
    assert readback() == readback(manual)

    (root / "colors.no").write_text(colors)
    (root / "ops.no").write_text(ops)
    imports = "%import colors\n%open colors\n%import ops\n"
    (root / "provider.no").write_text(imports + "%open ops\n" + implementation)
    for opened in ("", "%open ops\n"):
        plan_for(imports + opened + "%import provider\n%use foundation\n" + goal)
        _, manual = encode(body.replace("k (x a)", "ops::k (ops::x a)"), "show")
        assert readback() == readback(manual)

    # The station parameter is erased, but ticket s and
    # receipt s still share it. Each integer argument can independently
    # select an integer or a widened natural.
    source = root / "purchase.no"
    shop = """station : type
ticket : station -> type
receipt : station -> type
home : station
pass : ticket home
coins : nat
credit : int
pay : {0 s : station} -> ticket s -o int -o receipt s
%synth purchase : (0 s : station) -> ticket s -o receipt s
"""
    plan_for(shop)
    original = plan.read_bytes()
    paid = {}
    for bit in ("0", "1"):
        graph = run(no, "--proof-graph", "--bits", bit, source)
        dag.write_text(graph)
        run(check, "--verify-proof", dag, source)
        run(lean, "--verify-relative", source, dag)
        run(lean, "--verify-closed", source, dag, reject=True)
        row = run(lean, "--spine-values", dag, source)
        full.write_text(row)
        run(lean, "--link-spine", source, plan, full, dag)
        compact = root / "purchase.boundary"
        compact.write_text(run(replay, "--boundary", plan, full))
        run(lean, "--link-spine", source, plan, compact, dag)
        paid["\nconst of_nat " in graph] = (graph, row)
    natural, direct = paid[True], paid[False]
    assert natural[1] != direct[1]
    for widened, (_, row) in paid.items():
        printed = readback(row, relative=True)
        assert ("of_nat" in printed) == widened
    assert run(lean, "--spine-values", source) in (natural[1], direct[1])
    assert run(lean, "--spine-plan", source).encode() == original
    for actual, other in ((natural, direct), (direct, natural)):
        dag.write_text(actual[0])
        full.write_text(other[1])
        run(lean, "--link-spine", source, plan, full)
        run(lean, "--link-spine", source, plan, full, dag, reject=True)
    # Prose is public, even though it does not change the graph.
    source = source.with_suffix(".lno")
    bird = "Two fares\n\n" + "".join("> " + line for line in shop.splitlines(True))
    plan_for(bird)
    full.write_text(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, full, dag)
    source.write_text(bird.replace("Two", "Any"))
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    source = source.with_suffix(".no")
    source.write_text(shop.replace("pass : ticket home", "pass : ticket station"))
    run(lean, "--spine-plan", source, reject=True)

    # Both the erased and the live version have 2^32 possible calls.
    # Change just one operand in three different positions.
    count = 32
    seals = "seal : type\nfirst : seal\nsecond : seal\n"
    erased = "".join(f"(0 mark{i} : seal) -> " for i in range(count))
    positions = (0, count // 2, count - 1)
    for ports, normal, alternate in ((erased, "first", "second"),
                                     ("int -o " * count, "credit", "coins")):
        many = shop.replace("int -o receipt", ports + "receipt")
        plan_for(seals + many)
        openings = []
        for at in positions:
            choices = [normal] * count
            choices[at] = alternate
            graph, row = encode("s t => pay t " + " ".join(choices), "purchase")
            dag.write_text(graph)
            run(lean, "--verify-relative", source, dag)
            run(lean, "--link-spine", source, plan, full, dag)
            openings.append(row)
        assert len(set(openings)) == len(positions)
        full.write_text(openings[0])
        run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # The individual options alone now exceed the 4096-slot limit.
    # The same supplied graph is still valid against the declarations.
    extra = "".join(f"charge{i} : int\n" for i in range(4096 // count + 1))
    source.write_text(seals + extra + many)
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-plan", source, reject=True)
    run(lean, "--spine-values", dag, source, reject=True)

    # Spend the one linear amount at either argument. Splicing the
    # selections keeps each individual choice legal but drops or
    # duplicates that amount across the call.
    two = shop.replace("coins : nat\n", "").replace("int -o receipt", "int -o int -o receipt")
    plan_for(two.replace("ticket s -o receipt", "ticket s -o int -o receipt"))
    rows = [encode("s t x => pay t " + args, "purchase")[1].split()
            for args in ("x credit", "credit x")]
    for left, right in permutations(rows):
        refute(" ".join(splice_reads(left, right)) + "\n")

    # The motive can abstract the index or capture it directly.
    # Both agree at s, but their callers must remain distinguishable.
    motive = shop.replace("int -o receipt s", "(0 p : station -> type) -> int -o p s")
    plan_for(motive)
    family = encode("s t => pay t (i => receipt i) coins", "purchase")[1]
    captured = encode("s t => pay t (i => receipt s) coins", "purchase")[1]
    assert family != captured

    # Abstracting s alone would leave t at the wrong index. Failure
    # of that candidate must not discard the valid constant motive.
    plan_for("idx : type\ntok : idx -> type\nreceipt : (0 i : idx) -> tok i -> type\n"
             "pay : {0 s : idx} -> (0 p : idx -> type) -> p s\n"
             "%synth use : (0 s : idx) -> (0 t : tok s) -> receipt s t\n")
    graph, _ = encode("s t => pay {s} (j => receipt s t)")
    dag.write_text(graph)
    run(lean, "--verify-relative", source, dag)

    # fresh has the right named sort but cannot replace the live index i.
    for extra in ("", "fresh : idx\n"):
        plan_for("idx : type\ncode : idx -> type\n" + extra +
                 "make : (1 i : idx) -> int -o code i\n"
                 "%synth use : (1 i : idx) -> nat -o code i\n")
        encode("i x => make i x")

    # One unary application can be widened. A deeper argument is still
    # legal LF, outside the alternatives of this public plan.
    plan_for("inc : nat -o nat\n" + shop)
    encode("s t => pay t (inc coins)", "purchase")
    compile_term("s t => pay t (inc (inc coins))", "purchase")
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)

    # Each integer operand can read a function and an input together.
    # One such argument can reach every local individually but cannot
    # cover all four. Each independent erased choice reads nothing.
    goal = "%synth use : (nat -o nat) -o (nat -o nat) -o nat -o nat -o receipt\n"
    short = "receipt : type\nshort : int -o receipt\n"
    plan_for(seals + short.replace("short : ", "short : " + erased) + goal)
    for command in ("--spine-values", "--spine-proof"):
        run(lean, command, source, reject=True, reason="no permitted relative LF application")

    # Adding a two-argument head permits every pairing of functions
    # with inputs. Derive the legal choices independently in Rust.
    plan_for(short + "pay : int -o int -o receipt\n" + goal)
    possible = {encode(f"f g x y => pay ({a} {u}) ({b} {v})")[1]
                for a, b in permutations("fg") for u, v in permutations("xy")}
    solved = run(lean, "--spine-values", source)
    assert solved in possible
    assert readback(relative=True) == readback(solved, relative=True)
    full.write_text("$values\n")
    run(lean, "--spine-proof", full, source, reject=True)

    # Equal totals hide a shortage. Only integer positions can spend
    # naturals. An entry accepts a linear integer via file, or no
    # linear input via empty. Every input has at least one option.
    n = 10
    amounts = "int -o " * n
    entries = "entry -o " * (n + 1)
    base = ("station : type\nentry : type\nreceipt : station -> type\n"
            "file : int -o entry\nempty : entry\n")
    short = "short : {0 s : station} -> " + "int -o " * (n - 1) + entries + "receipt s\n"
    goal = "%synth settle : (0 s : station) -> " + "nat -o " * n + amounts + "receipt s\n"
    plan_for(base + short + goal)
    run(lean, "--spine-values", source, reject=True, reason="no permitted relative LF application")

    # All integer positions must now go to widened naturals, leaving
    # each linear integer for file and one entry for empty.
    post = "post : {0 s : station} -> " + amounts + entries + "receipt s\n"
    plan_for(base + short + post + goal)
    caller = readback(relative=True)
    assert caller.count("of_nat") == caller.count("file") == n
    assert caller.count("empty") == 1

    # Braces are required on the local function's hidden argument.
    plan_for("r : type\npack : int -o r\n"
             "%synth use : ({1 x : nat} -> nat) -o nat -o r\n")
    _, manual = encode("f a => pack (f {a})")
    assert readback(relative=True) == readback(manual, relative=True)

    # A trailing hidden binder belongs to the function expected by pack.
    # Passing the family and passing its lambda have different records.
    plan_for("r : type\nidx : type\ntag : {0 x : idx} -> type\n"
             "pack : (0 f : (0 x : idx) -> type) -> int -o r\n%synth go : nat -o r\n")
    distinguish_callers("a => pack tag a", "a => pack (i => tag {i}) a", query="go")

    # The result of k is fixed by an earlier goal binder.
    plan_for("r : type\nuse : (0 a : type) -> ((0 n : nat) -> a) -> r\n"
             "%synth go : (0 a : type, k : {0 n : nat} -> a) -> r\n")
    _, row = encode("a k => use a k", "go")
    assert readback(row, relative=True) == readback(relative=True)

    # The result of any is its own parameter, which can become a product.
    # A local annotation keeps any bare. Printing it at use would insert
    # a type argument and change the caller.
    plan_for("any : {0 a : type} -> a\nr : type\n"
             "use : (0 f : (0 a : type) -> a) -> r\n%synth go : r\n")
    applied = compile_term("use any", "go")
    assert applied == compile_term("use (any {(0 x : type) -> x})", "go")
    bare, _ = encode("\n  let pass : (0 f : {0 a : type} -> a) -> r\n"
                     "      pass = use\n  in pass any", "go")
    assert bare != applied
    run(lean, "--spine-proof", full, source, reject=True, reason="cannot be displayed")

    # The first note is erased. The second is reusable, so it may
    # mention a linear input only inside hide's erased argument.
    source = root / "notes.no"
    plan_for("""mark : type
note : type
bundle : type
show : mark -o note
hide : {0 key : mark} -> note
put : {0 x : note} -> note -> mark -o mark -o bundle
finish : bundle -o void
%synth use : mark -o mark -o void
""")
    alternatives = []
    for erased, key, order in product(("show x", "show y", "hide {x}", "hide {y}"),
                                      ("x", "y"), ("x y", "y x")):
        body = f"x y => finish (put {{{erased}}} (hide {{{key}}}) {order})"
        graph, row = encode(body)
        assert row not in alternatives
        alternatives.append(row)
    solved = run(lean, "--spine-values", source)
    assert solved in alternatives
    assert readback(relative=True) == readback(solved, relative=True)
    dag.write_text(graph)
    full.write_text(alternatives[0])
    run(lean, "--link-spine", source, plan, full, dag, reject=True)
    term.write_text("use = x y => finish (put {show x} (show y) x y)")
    run(check, "--compile-proof", term, source, reject=True)

    # An overlapping source keeps the original untagged plan. Recover
    # both orders, including the one the producer did not choose.
    source = root / "legacy.no"
    plan_for("a : type\nb : type\nf : a -o a -o b\n%synth use : a -o a -o b\n")
    orders = {}
    for order in ("x y", "y x"):
        graph, row = encode("x y => f " + order)
        rank_layout(row)
        readback(row, relative=True, expected_graph=graph)
        orders[row] = graph
    assert len(orders) == 2
    solved = run(lean, "--spine-values", source)
    readback(relative=True, expected_graph=orders[solved])

    # A left fold over six inputs is valid LF, but its deepest call
    # lies outside this plan. A different association fits the same plan.
    source = root / "fold.no"
    plan_for("a : type\njoin : a -o a -o a\n%synth use : " + "a -o " * 6 + "a\n")
    public = plan.read_bytes()
    compile_term("u v w x y z => join (join (join (join (join u v) w) x) y) z")
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)
    chosen = readback(relative=True)
    solved = run(lean, "--spine-values", source)
    assert readback(solved, relative=True) == chosen
    assert run(lean, "--spine-plan", source).encode() == public

    # Both arguments introduce an input of the same type as x. The
    # reusable argument must leave x for the linear one.
    plan_for("a : type\nb : type\njoin : a -o a -o a\n"
             "%synth use : ((a -o a) -> (a -o a) -o b) -o a -o b\n")
    permitted = {encode(f"f x => f (y => y) (z => join {args})")[1] for args in ("z x", "x z")}
    assert run(lean, "--spine-values", source) in permitted
    readback(relative=True)
    term.write_text("use = f x => f (y => join y x) (z => z)")
    run(check, "--compile-proof", term, source, reject=True)

    # One public application plan can cover 128^24 ground callers.
    # Choosing one must not require a second selector for every seed
    # at every position. The last caller still opens its own record.
    seeds = "".join(f"seed{i} : a\n" for i in range(128))
    plan_for("a : type\nb : type\n" + seeds + "seal : " + "a -o " * 24 + "b\n%synth use : b\n")
    first_graph, first_row = encode("seal" + " seed0" * 24)
    readback(first_row, relative=True, expected_graph=first_graph)
    readback(relative=True)
    last_graph, last_row = encode("seal" + " seed127" * 24)
    assert first_row != last_row
    readback(last_row, relative=True, expected_graph=last_graph)
    dag.write_text(first_graph)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # The transmitter and receiver of each channel must both be unique.
    # Enumerate pairings independently, using one ordinary four-input
    # connect call. Addition modulo four has no such permutation.
    ids = range(4)
    for channel in (lambda i, j: i ^ j, lambda i, j: (i + j) % 4):
        header = "".join(f"{kind}{i} : type\n" for kind in ("tx", "rx", "ch") for i in ids)
        rules = "".join(f"tune{i}{j} : tx{i} -o rx{j} -o ch{channel(i, j)}\n"
                        for i, j in product(ids, repeat=2))
        plan_for(header + "online : type\n" + rules +
                 "connect : ch0 -o ch1 -o ch2 -o ch3 -o online\n"
                 "%synth switchboard : tx0 -o tx1 -o tx2 -o tx3 -o rx0 -o rx1 -o rx2 -o rx3 -o online\n")
        public = plan.read_bytes()
        callers = {}
        for receivers in permutations(ids):
            args = {channel(i, j): f"(tune{i}{j} x{i} y{j})" for i, j in enumerate(receivers)}
            if len(args) != len(ids):
                continue
            body = "x0 x1 x2 x3 y0 y1 y2 y3 => connect " + " ".join(args[i] for i in ids)
            graph, row = encode(body, "switchboard")
            assert row not in callers
            callers[row] = graph
        if not callers:
            # A missed proposal gives no absence verdict on the old plan.
            run(lean, "--spine-values", source, reject=True, reason="Supply an LF graph")
            run(lean, "--spine-proof", source, reject=True, reason="Supply a checked record")
            continue
        solved = run(lean, "--spine-values", source)
        rank_layout(solved)
        text = readback(relative=True, expected_graph=callers[solved])
        assert readback(solved, relative=True) == text
        other = next(row for row in callers if row != solved)
        readback(other, relative=True, expected_graph=callers[other])
        full.write_text(other)
        dag.write_text(callers[solved])
        run(lean, "--link-spine", source, plan, full, dag, reject=True)
        reject_graph(swap_arguments(callers[solved], 0, 1))
        full.write_text("$values\n")
        run(lean, "--spine-proof", full, source, reject=True)
        assert run(lean, "--spine-plan", source).encode() == public

    # The deeper term passes independent LF replay but cannot project
    # to this bounded application plan. A supplied caller stays exact.
    plan_for("a : type\nb : type\nc : type\nd : type\ne : type\nf : type\n"
             "ab : a -o b\nbc : b -o c\ncd : c -o d\nde : d -o e\n"
             "long : e -o f\nshort : a -o f\n%synth act : a -o f\n")
    graph, row = encode("x => short x", "act")
    rank_layout(row)
    readback(row, relative=True, expected_graph=graph)
    compile_term("x => long (de (cd (bc (ab x))))", "act")
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # A constant shortcut cannot spend x. The same deeper graph is
    # still legal LF, so the miss must be scoped to this producer.
    plan_for(source.read_text().replace("short : a -o f", "short : f"))
    run(lean, "--verify-relative", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--spine-values", source, reject=True, reason="Supply an LF graph")

    source = Path(__file__).resolve().parents[1] / "examples" / "swap.no"
    plan.write_text(run(lean, "--spine-plan", source))
    graph, row = encode("p => <snd p, fst p>", "swap")
    assert readback(expected_graph=graph) == readback(row, expected_graph=graph)

    # A source-only proposal for exchange must project to one of the
    # two existing ranks. Either supplied ordering stays authoritative.
    source = Path(__file__).resolve().parents[1] / "examples" / "exchange.no"
    plan.write_text(run(lean, "--spine-plan", source))
    orders = {}
    for order, weights in (("x y", (2, 1)), ("y x", (1, 2))):
        graph, row = encode("f x y => f " + order, "exchange")
        assert row == record("aa", weights)
        readback(row, relative=True, expected_graph=graph)
        orders[row] = graph
    solved = run(lean, "--spine-values", source)
    readback(relative=True, expected_graph=orders[solved])
    full.write_text("$values\n")
    run(lean, "--spine-proof", full, source, reject=True)

    # Both functions are linear even though their arguments are closed.
    source = root / "local.no"
    header = "a : type\nb : type\nseed : a\nfinish : b -o b -o void\n"
    fn = "(a -o a -o b) -o "
    two = header + "%synth use : " + fn * 2 + "void\n"
    plan_for(two)
    orders = {}
    for left, right in permutations("fg"):
        graph, row = encode(f"f g => finish ({left} seed seed) ({right} seed seed)")
        readback(row, relative=True, expected_graph=graph)
        orders[row] = graph
    assert len(orders) == 2
    solved = run(lean, "--spine-values", source)
    readback(relative=True, expected_graph=orders[solved])
    dag.write_text(orders[solved])
    full.write_text(next(row for row in orders if row != solved))
    run(lean, "--link-spine", source, plan, full, dag, reject=True)

    # Obtain a real shared subgraph by allowing both heads to be
    # reusable. Restoring linear grades must reject the repeated call.
    source.write_text(two.replace(fn, "(a -o a -o b) -> "))
    repeated = compile_term("f g => finish (f seed seed) (f seed seed)")
    source.write_text(two)
    reject_graph(repeated.replace("arrow w ", "arrow 1 "))
    run(lean, "--verify-relative", source, dag, reject=True, reason="invalid linear usage")

    plan_for(header + "%synth use : " + fn + "void\n")
    for command in ("--spine-values", "--spine-proof"):
        run(lean, command, source, reject=True, reason="through height")
    term.write_text("use = f => finish (f seed seed) (f seed seed)")
    run(check, "--compile-proof", term, source, reject=True)

    # An erased call may repeat f and x, including x under a reusable
    # parameter. The live call must use seed there and spend x once.
    plan_for("a : type\nb : type\nseed : a\nknown : b\n"
             "finish : {0 ghost : b} -> b -> b -o void\n"
             "%synth use : ({0 ghost : a} -> {note : a} -> a -o b) -o a -o void\n")
    distinguish_callers("f x => finish {f {x} {x} x} known (f {x} {seed} x)",
                        "f x => finish {known} known (f {seed} {seed} x)")
    readback(relative=True)
    for args in ("{f {x} {x} x} known known", "{known} known (f {x} {x} seed)",
                 "{known} (f {seed} {seed} seed) (f {x} {seed} x)"):
        term.write_text("use = f x => finish " + args)
        run(check, "--compile-proof", term, source, reject=True)

    # The older indexed plan keeps its graph link. The sequence reader
    # can now verify the literal index against the source as well.
    source = root / "indexed.no"
    plan_for("p : nat -> type\nq : nat -> type\nseed : p 1\nblank : q 1\n"
             "draw : p 1 -o q 1\n%synth tag : q 1\n")
    graph, _ = encode("draw seed", "tag")
    dag.write_text(graph)
    run(lean, "--link-spine", source, plan, full, dag)
    readback(full.read_text(), expected_graph=graph, opaque=True)
    run(lean, "--verify-relative", source, dag)
    source.write_text(source.read_text().replace("seed : p 1", "seed : p 2"))
    run(lean, "--verify-relative", source, dag, reject=True)

print("Application proofs: routing, projections, grades, additive usage and bounded plans")
