"""Check fixed-width derivations against the public LF goal and its evidence."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (3, 4):
    raise SystemExit("Usage: python3 tests/events.py NO NO_CHECK [NO_LEAN]")
no, checker = (Path(arg).resolve() for arg in sys.argv[1:3])
lean = Path(sys.argv[3]).resolve() if len(sys.argv) == 4 else None
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True,
                       env={"PATH": "/nonexistent", "HOME": str(root)}, timeout=15)
    error = 1 if tool == lean else 2
    assert p.returncode == (error if reject else 0), (tool, args, p.stdout[:120], p.stderr[:300])
    if reject:
        assert p.stderr and not p.stdout, args
    return p.stdout


def verify(source, rows, *, reject=False):
    table.write_text(rows)
    args = ("--verify-events", table, dag, source)
    if lean:
        answer = run(lean, *args, reject=reject)
        if not reject:
            assert answer.strip() == "accept events", answer
    for tool in checker, no:
        answer = run(tool, *args, reject=reject)
        if not reject:
            assert answer.startswith("verified "), answer


def trace(source, term):
    evidence.write_text(term)
    dag.write_text(run(checker, "--compile-proof", evidence, source))
    evidence.unlink()
    run(checker, "--verify-proof", dag, source)
    rows = run(checker, "--events", dag, source)
    assert rows == run(no, "--events", dag, source)
    header, *body = rows.splitlines()
    assert header == "NO-EVENTS-2" and body
    assert all(len(line.split()) == 7 for line in body)
    verify(source, rows)
    return rows


def reject(rows):
    verify(source, rows, reject=True)


def outside_fragment(text):
    # LF accepts this proof. Both event producers must decline it.
    evidence.write_text(text)
    dag.write_text(run(checker, "--compile-proof", evidence, source))
    run(checker, "--verify-proof", dag, source)
    run(checker, "--events", dag, source, reject=True)
    if lean:
        run(lean, "--event-plan", dag, source, reject=True)


def change(rows, op, field, replacement):
    lines = rows.splitlines()
    i = next(i for i, line in enumerate(lines) if line.startswith(op + " "))
    row = lines[i].split()
    value = str(replacement(row))
    assert row[field] != value, row
    row[field] = value
    lines[i] = " ".join(row)
    return "\n".join(lines) + "\n"


def reject_judgment(rows):
    run(checker, "--verify-proof", dag, source, reject=True)
    run(checker, "--events", dag, source, reject=True)
    if lean:
        run(lean, "--event-plan", dag, source, reject=True)
    reject(rows)


def reject_graph(rows, changed):
    original = dag.read_text()
    assert changed != original
    dag.write_text(changed)
    reject_judgment(rows)
    dag.write_text(original)


def reject_argument(rows, application, wrong):
    # Keep the canonical graph and its goal. Redirect just one argument
    # to another node already reachable from the public type.
    header, *graph = dag.read_text().splitlines()
    app, fn, arg = graph[application].split()
    assert app == "app" and int(arg) != wrong
    graph[application] = f"app {fn} {wrong}"
    reject_graph(rows, "\n".join([header, *graph]) + "\n")


def sum_tree(x, depth):
    for _ in range(depth):
        x = f"(add {x} {x})"
    return x


def erased_objects(source):
    # One graph address can occur in two erased calls and a live use.
    base = "a : type\nb : type\nc : type\nf : a -o c\n"
    source.write_text(base + "take : (0 u v : c) -> a -o b\n%synth use : a -o b")
    rows = trace(source, "use = x => take (f x) (f x) x")
    first, second, live = [r.split() for r in rows.splitlines() if r.startswith("var ")]
    assert first == second and first[1] == live[1] and first[6] == "0" != live[6]
    reject(change(rows, "app", 5, lambda row: row[4]))
    reject(rows.replace("var ", "erasedVar ", 1))
    # A live proof cannot pass a linear operand twice, even if the
    # hidden row reports zero. A different statement also invalidates it.
    source.write_text(source.read_text().replace("0 u v", "1 u v"))
    reject(rows)
    graph = dag.read_text()
    dag.write_text(graph.replace("pi 0 ", "pi 1 "))
    run(checker, "--verify-proof", dag, source, reject=True)
    run(checker, "--events", dag, source, reject=True)
    reject(rows.replace("arrow 0 0 0 ", "arrow 0 0 1 "))

    # Switching the order permits the hidden occurrence to reference
    # an existing nonempty use list. It still cannot charge that list.
    source.write_text(base + "take : (1 x : a, 0 u : c) -> b\n%synth use : a -o b")
    rows = trace(source, "use = x => take x (f x)")
    active, erased = [r.split() for r in rows.splitlines() if r.startswith("var ")]
    assert active[1] == erased[1] and erased[6] == "0" != active[6]
    reject(rows.replace(" ".join(erased), " ".join(active)))
    # A zero binder is available under erasure, never as a live input.
    source.write_text(base + "take : (0 u : c) -> a -o b\n%synth use : (0 v : a) -> a -o b")
    outer = trace(source, "use = v x => take (f v) x")
    first, last = [r.split() for r in outer.splitlines() if r.startswith("var ")]
    reject(change(outer, "var", 4, lambda _: last[4]))
    reject(change(outer, "var", 1, lambda _: last[1]))
    inner = trace(source, "use = v x => take (f x) x")
    assert outer != inner
    reject(outer)

    source.write_text(base + "take : (0 u : c) -> a -o b\n"
                      "fan : (0 u : c) -> a -o c\n%synth use : a -o b")
    trace(source, "use = x => take (fan (f x) x) x")
    source.write_text("a : type\nb : type\np : a & a\ntake : (0 x : a) -> b\n%synth use : b")
    projected = trace(source, "use = take (fst p)")
    trace(source, "use = take (snd p)")
    reject(projected)
    # A named erased object leaves the ordinary grammar in place.
    # Even a signature with no additives can use an internal pair.
    source.write_text("a : type\nx : a\nwrap : (a -o a) -o a\n"
                      "take : (0 u : a) -> a\n%synth use : a")
    trace(source, "use = fst <take x,x>")
    trace(source, "use = wrap (i => fst <i,i>)")
    source.write_text("a : type\nwrap : (a -> a) -o a\ntake : (0 z : a) -> a\n%synth use : a -o a")
    trace(source, "use = i => wrap (j => fst <i,i>)")
    # Erased slots do not extend constructor privileges.
    source.write_text("%data a : type where\n  seed : a\n"
                      "take : (0 x : a) -> a\n%synth use : a")
    outside_fragment("use = take seed")
    source.write_text(base + "take : (0 u : c) -> b\nwrap : (a -o a) -o c\n"
                      "identity : a -o a\n%synth use : b")
    trace(source, "use = take (wrap identity)")
    outside_fragment("use = take (wrap (x => x))")


def ordinary_motives(source):
    # One binder for the entire family, one lambda per argument. Reverse
    # the vector to expose both order and lifting errors at larger arities.
    for n in (1, 2, 3, 4, 8, 16, 32, 64, 126, 127):
        kind = "nat -> " * n + "type"
        args = [str(i) for i in range(n)]
        names = [f"i{i}" for i in range(n)]
        source.write_text(f"k : (0 p : {kind}) -> p {' '.join(args)}\n"
                          f"%synth use : (0 f : {kind}) -> f {' '.join(reversed(args))}")
        term = f"use = f => k ({' '.join(names)} => f {' '.join(reversed(names))})"
        if n == 127:
            # The nested lambdas and applications exceed graph depth 256.
            evidence.write_text(term)
            run(checker, "--compile-proof", evidence, source, reject=True)
        else:
            trace(source, term)

    # A binary instantiation crosses both an index binder and another
    # motive. The two motives belong to a single de Bruijn namespace.
    source.write_text("k : (0 p : nat -> nat -> type, 0 i j : nat, 0 m : nat -> type) -> "
                      "m j -o p j i\n%synth use : (0 h : nat -> nat -> type, "
                      "0 a b : nat, 0 q : nat -> type) -> q b -o h b a")
    trace(source, "use = h a b q => k (i j => h i j) a b (n => q n)")
    source.write_text("k : {0 p : nat -> nat -> type} -> (0 i j : nat) -> p j i\n"
                      "%synth use : (0 f : nat -> nat -> type) -> f 2 1")
    trace(source, "use = f => k {i j => f i j} 1 2")

    # The induction operator projects its subject away. Its constructor
    # passes a binary user motive on to the selected method.
    source.write_text("%data grid : nat -> nat -> type where\n  start : grid 0 1\n"
                      "  turn : (0 f : nat -> nat -> type, 0 i j : nat) -> "
                      "f i j -o grid i j -o grid j i\n"
                      "%synth use : (0 i j : nat) -> grid i j -o grid i j")
    trace(source, "use = i j x => grid_ind (a b s => grid a b) {i} {j} x "
                  "<start, f a b y child ih => turn (u v => f u v) a b y ih>")

    # Both binders are in scope and k discards its entire argument.
    # Redirect f to g or g to f in BOTH the graph and the event prefix.
    # The result stays nat, so only the captured arity rules out the edit.
    goal = "%synth use : (0 f : nat -> nat -> type, 0 g : nat -> type) -> nat"
    for kind, arg, slot, local, nested in [
        ("type", "f 0 0", 1, 0, 0),
        ("type", "g 0", 0, 0, 0),
        ("nat -> type", "i => f i i", 1, 1, 0),
        ("nat -> type", "i => g i", 0, 1, 0),
        ("type", "(0 h : nat -> type) -> f 0 0", 1, 1, 1),
    ]:
        source.write_text(f"k : (0 t : {kind}) -> nat\n" + goal)
        rows = trace(source, f"use = f g => k ({arg})")
        other = 1 - slot
        graph = dag.read_text().replace(f"\nvar {local + slot}\n", f"\nvar {local + other}\n")
        parts = [line.split() for line in rows.splitlines()]
        for row in parts:
            if row[0] == "mref":
                assert int(row[4]) == nested + slot
                row[4] = str(nested + other)
        forged = "".join(" ".join(row) + "\n" for row in parts)
        assert forged != rows
        reject_graph(forged, graph)

    # Runtime conversion of both arguments to zero cannot justify
    # exceeding the expanded size bound during simultaneous substitution.
    source.write_text(f"p : nat -> type\nk : (0 f : nat -> nat -> type) -> "
                      f"f 0 {sum_tree('0', 7)}\n%synth use : p 0")
    trace(source, f"use = k (i j => p (add i {sum_tree('j', 6)}))")
    outside_fragment(f"use = k (i j => p (add i {sum_tree('j', 7)}))")


def live_arithmetic(source):
    # The widening argument still consumes both natural hypotheses.
    source.write_text("%synth use : nat -o nat -o int")
    rows = trace(source, "use = x y => of_nat (add x y)")
    graph = dag.read_text()
    assert trace(source, "use = x y => add x y") == rows and dag.read_text() == graph
    assert rows.count("\nuse ") == 2 and "\nnadd " in rows
    reject(change(rows, "narg", 6, lambda _: 0))
    reject(change(rows, "nadd", 5, lambda r: r[4]))

    # Only the primitive's type uses this arrow. The goal remains int.
    source.write_text("%synth use : int")
    rows = trace(source, "use = of_nat 3")
    graph = dag.read_text()
    product, = (line for line in graph.splitlines() if line.startswith("arrow "))
    cast, = (line for line in graph.splitlines() if line.startswith("const of_nat "))
    for tag in ("pi 1", "implicit 0", "arrow w"):
        reject_graph(rows, graph.replace(product, product.replace("arrow 1", tag)))
    reject_graph(rows, graph.replace(cast, cast + " constructor 0"))
    reject_graph(rows, graph.replace(cast, cast + "\n" + cast))

    source.write_text("of_nat : nat -o int\n%synth use : int")
    reject_judgment(rows)

    # A local spelling resolves to its binder, with no primitive lookup.
    source.write_text("%synth use : (1 of_nat : nat -o int) -> nat -o int")
    trace(source, "use = of_nat n => of_nat n")
    assert "const of_nat " not in dag.read_text()

    # Reversing the index order crosses a type binder and a live object.
    # Only the two natural binders belong to the argument's footprint.
    index = "(add (mul j 2) i)"
    source.write_text("p : nat -> type\nq : nat -> type\n"
                      "seal : (1 k : nat, 0 a : type) -> a -o p k -o q k\n"
                      f"%synth use : (1 i : nat, 0 a : type, 1 y : a, 1 j : nat, 1 x : p {index}) -> q {index}")
    rows = trace(source, f"use = i a y j x => seal {index} a y x")
    events = [r.split() for r in rows.splitlines()]
    binders = [i for i, r in enumerate(events) if r[0] == "nbind"]
    arg, = [r for r in events if r[0] == "narg"]
    last = events[int(arg[6])]
    first = events[int(last[5])]
    assert [int(first[4]), int(last[4])] == binders
    reject(change(rows, "narg", 5, lambda _: last[4]))
    reject(change(rows, "narg", 6, lambda _: last[5]))
    reject(change(rows, "nmul", 4, lambda r: r[5]))

    # The same arithmetic DAG occurs at an erased and a live site.
    # Multiplication by zero still reads i at the latter.
    source.write_text("p : nat -> type\nf : (0 k : nat, 1 m : nat) -> p k\n"
                      "%synth use : (1 i : nat, j : nat) -> p (add (mul i 0) j)")
    expr = "(add (mul i 0) j)"
    rows = trace(source, f"use = i j => f {expr} {expr}")
    erased, live = [r.split() for r in rows.splitlines() if r.startswith("narg ")]
    assert erased[1] == live[1] and erased[6] == "0" != live[6]

    # Redirect both the graph and the matching operand row. Two edges
    # to one subtree read i twice despite the single shared nadd.
    source.write_text("a : type\nf : nat -o a\n%synth use : (1 i : nat) -> a")
    rows = trace(source, "use = i => f (mul (add i 1) 1)")
    header, *nodes = dag.read_text().splitlines()
    arg, = [int(r.split()[1]) - 1 for r in rows.splitlines() if r.startswith("narg ")]
    _, part, _ = nodes[arg].split()
    nodes[arg] = f"app {part} {nodes[int(part)].split()[2]}"
    dag.write_text("\n".join([header, *nodes]) + "\n")
    run(checker, "--verify-proof", dag, source, reject=True)
    run(checker, "--events", dag, source, reject=True)
    reject(change(rows, "nmul", 5, lambda r: r[4]))
    source.write_text("a : type\nf : nat -> a\n%synth use : (i : nat) -> a")
    trace(source, "use = i => f (mul (add i 1) (add i 1))")


def natural_telescopes(source):
    # A comment cannot select linked replay. A local definition in
    # a constructor type is still outside both event grammars.
    token = "%data token : nat -> type where\n  seed : token "
    goal = "\n%synth key : token 4"
    source.write_text(token + "4 # oldSize : nat = 4" + goal)
    trace(source, "key = seed")
    source.write_text(token + "(let i : nat = 4 in i)" + goal)
    outside_fragment("key = seed")

    # A nullary motive still has an erased subject argument. A recursive
    # field of this family is a bare atom in the generated algebra.
    source.write_text("%data token : type where\n  seed : token\n  wrap : token -o token\n"
                      "%synth use : token -o token")
    rows = trace(source, "use = x => token_ind (b => token) x <seed,child ih => wrap ih>")
    assert "mref 0 0 0 0 0 0" in rows.splitlines()
    reject(change(rows, "mall", 5, lambda _: 0))
    trace(source, "use = x => token_caseDep (b => token) x <seed,wrap>")

    # Widening follows every source and generated projection slot,
    # including when neither generated eliminator occurs in the graph.
    widened = "%data token : type where\n  seed : token\nwrap : int -o token\n"
    for domain, body in (("nat", "n"), ("token", "token_caseDep (i => nat) n 1"),
                         ("token", "token_ind (i => nat) n 1")):
        source.write_text(widened + f"%synth use : {domain} -o token")
        rows = trace(source, f"use = n => wrap (of_nat ({body}))")
        if lean:
            plan, record = root / "widen.plan", root / "widen.values"
            plan.write_text(run(lean, "--event-plan", dag, source))
            record.write_text(run(lean, "--event-values", table, dag, source))
            run(lean, "--link-events", dag, source, plan, record)
        if domain == "token":
            graph = dag.read_text().splitlines()
            operator = next(i for i, line in enumerate(graph) if " eliminator " in line)
            cast = next(i for i, line in enumerate(graph) if line.startswith("const of_nat "))
            reject(rows.replace(f"const {operator} ", f"const {cast} "))

    pair = "%data point : nat -> nat -> type where\n  origin : point 0 1\n"
    source.write_text(pair + "%synth use : {0 i : nat} -> {0 j : nat} -> point i j -o nat -o nat")
    rows = trace(source, "use = point_caseDep (i j b => nat)")
    # The actual eliminator occurrence determines how many lambdas to
    # consume. Make each malformed graph canonical with no unreachable tail.
    header, *nodes = dag.read_text().splitlines()
    op = next(i for i, row in enumerate(nodes) if row.startswith("const point_caseDep "))
    binding = nodes[-1].rsplit(" ", 1)[0]
    before = nodes[:op + 1]
    reject_graph(rows, "\n".join([header, *before, f"{binding} {op}"]) + "\n")
    for count in (2, 4):
        chain = before.copy()
        arg = next(i for i, row in enumerate(nodes) if row.startswith("const nat "))
        for _ in range(count):
            chain.append(f"lam {arg}")
            arg = len(chain) - 1
        chain.append(f"app {op} {arg}")
        reject_graph(rows, "\n".join([header, *chain, f"{binding} {len(chain) - 1}"]) + "\n")
    source.write_text("p : nat -> type\nz : p 0\n" + pair + "%synth use : p 0")
    outside_fragment("use = point_caseDep (i j b => p (point_case {nat} {i} {j} b 0)) {0} {1} origin z")

    # The first child uses the permuted pair (j,i) and the second uses
    # (i,k) from a longer telescope. The motive captures a third index m.
    source.write_text("p : nat -> nat -> nat -> type\norigin : (0 m : nat) -> p m 0 1\n"
                      "join : (0 m i j k : nat) -> p m j i -o p m i k -> p m (add k 1) j\n"
                      "%data tree : nat -> nat -> type where\n  start : tree 0 1\n"
                      "  fork : (0 i j : nat, 1 l : tree j i, 0 k : nat, r : tree i k) -> "
                      "tree (add k 1) j\n%synth use : (0 m a b : nat) -> tree a b -o p m a b")
    rows = trace(source, "use = m a b x => tree_ind (i j ignored => p m i j) {a} {b} x "
                         "<origin m, i j l k r u v => join m i j k u v>")
    for wrong in (0, 1, 2, 4):
        reject(change(rows, "mall", 5, lambda _: wrong))
    lines = [line.split() for line in rows.splitlines()]
    # Both variable rows precede the pair. Swapping their two addresses
    # preserves rank, arity, all indices in scope and every linear read.
    for row in lines:
        if row[0] != "mref" or row[3] == "0":
            continue
        prior = lines[int(row[3])]
        x, y = int(prior[5]), int(row[5])
        if x != y and max(x, y) < int(row[3]) and lines[x][0] == lines[y][0] == "nvar":
            # A tail alone, or an empty argument after a nonempty
            # prefix, cannot encode the same application.
            for field in (3, 5):
                reject(change(rows, " ".join(row[:4]), field, lambda _: 0))
            prior[5], row[5] = row[5], prior[5]
            reject("".join(" ".join(line) + "\n" for line in lines))
            break
    else:
        raise AssertionError("missing recursive index pair")

    # Now swap the two formal indices in the supplied LF motive,
    # preserving every binder and the outer parameter m.
    header, *nodes = dag.read_text().splitlines()
    op = next(i for i, row in enumerate(nodes) if row.startswith("const tree_ind "))
    body = next(int(row.split()[2]) for row in nodes if row.startswith(f"app {op} "))
    while nodes[body].startswith("lam "):
        body = int(nodes[body].split()[1])
    _, inner, y = nodes[body].split()
    _, fn, x = nodes[int(inner)].split()
    assert x != y
    nodes[int(inner)] = f"app {fn} {y}"
    nodes[body] = f"app {inner} {x}"
    dag.write_text("\n".join([header, *nodes]) + "\n")
    for flag in ("--verify-proof", "--events"):
        run(checker, flag, dag, source, reject=True)
    reject(rows)

    source.write_text("%data tri : nat -> nat -> nat -> type where\n  start : tri 0 1 2\n"
                      "  turn : (0 i j k : nat) -> tri k i j -o tri i j k\n"
                      "%synth use : (0 i j k : nat) -> tri i j k -o tri i j k")
    trace(source, "use = i j k x => tri_ind (u v w ignored => tri u v w) {i} {j} {k} x "
                  "<start,i j k child ih => turn i j k ih>")

    # Both graph terms check at p 0. Copying the second argument into
    # the deeper motive exceeds the event bound before constant folding.
    source.write_text("p : nat -> type\nz : p 0\n%data point : nat -> nat -> type where\n"
                      f"  origin : point 0 {sum_tree('0', 7)}\n%synth use : p 0")
    def offer(depth):
        return f"use = point_caseDep (i j b => p (add i {sum_tree('j', depth)})) {{0}} {{0}} origin z"
    trace(source, offer(6))
    outside_fragment(offer(7))


def terminal_queries():
    def replay(text):
        evidence.write_text(text)
        graph = run(checker, "--compile-proof", evidence, source)
        dag.write_text(graph)
        run(checker, "--verify-proof", dag, source)
        rows = run(checker, "--events", dag, source)
        assert rows.startswith("NO-EVENTS-3\n") and rows == run(no, "--events", dag, source)
        verify(source, rows)
        return graph, rows

    # A checked definition occupies a slot even when canonical evidence
    # omits it. Its presence selects linked replay before reading the graph.
    size = "oldSize : nat = 4\n"
    one = "%synth n : nat\n"
    source.write_text(one)
    plain = trace(source, "n = 7")
    original = dag.read_text()
    source.write_text(size + one)
    graph, rows = replay("n = 7")
    assert graph == original and rows.splitlines()[-1].startswith("root 2 ")
    reject(plain)
    reject(change(rows, "root", 1, lambda _: 1))
    source.write_text("oldSize : type = 4\n" + one)
    reject_judgment(rows)

    # Identical numeric values cannot replace the written declaration
    # dependency. Both aliases are installed before the checked binding.
    alias = size + "copy : nat = oldSize\n"
    source.write_text(alias + one + "%check decide : lt n 5")
    graph, rows = replay("n = copy")
    assert "def oldSize " in graph and "def copy " in graph
    assert rows.count("\nroot ") == 1 and "\nroot 3 " in rows
    reject_graph(rows, graph.replace("num 4\n", "num 3\n"))
    source.write_text(size + "copy : nat = 4\n" + one + "%check decide : lt n 5")
    reject_judgment(rows)
    source.write_text(alias.replace("= 4", "= 5") + one + "%check decide : lt n 5")
    reject_judgment(rows)
    source.write_text("unknown : nat\ncopy : nat = unknown\n" + one)
    replay("n = copy")

    # The query sees the prefix value but its setup still names the
    # exact operand. The declarations and the query each own one slot.
    source.write_text(alias + "p : nat -> type\nhit : p 5\n%query p (add copy 1)")
    graph, rows = replay("%check hit : p 5")
    assert "(+ (copy) 1)" in graph and "\nroot 5 " in rows
    reject_graph(rows, graph.replace("(+ (copy) 1)", "(+ (oldSize) 1)"))

    source.write_text(f"huge : nat = {2**256 - 1}\n" + one)
    replay("n = huge")
    for body in ("04", "add 2 2", "(4)", str(2**256)):
        source.write_text(f"oldSize : nat = {body}\n" + one)
        outside_fragment("n = 7")
    source.write_text(one + size + "%synth m : nat")
    outside_fragment("n = 7\nm = oldSize")
    source.write_text("oldSize : int = 4\n" + one)
    outside_fragment("n = 7")

    # Fixed source checks add no roots. Both readers still check
    # each one against the supplied earlier assignment.
    request = "%synth n : nat\n"
    term = "n = 37"
    source.write_text(request)
    plain = trace(source, term)
    original = dag.read_text()
    guard = "%check decide : lt 36 n\n"
    source.write_text(request + guard)
    graph, rows = replay(term)
    assert graph == original
    reject(plain)
    source.write_text(request)
    reject(rows)

    family = "mark : nat -> type\nlater : mark 37\n"
    check = "%check later : mark n\n"
    source.write_text(request + family + check)
    assert replay(term) == (graph, rows)
    source.write_text(request + family.replace("37", "38") + check)
    reject_judgment(rows)
    source.write_text(request + guard.replace("36", "37"))
    reject_judgment(rows)

    # Queries see the completed signature, while the fixed proof
    # cannot refer forward. Checks consume no slot between bindings.
    before = request + "%query mark n\n"
    after = family + "%synth copy : nat\n"
    proof = term + "\ncopy = n\n%check later : mark n"
    source.write_text(before + after)
    expected = replay(proof)
    source.write_text(before + guard + after + check)
    assert replay(proof) == expected
    source.write_text(before + check + after)
    reject_judgment(expected[1])
    source.write_text(before + guard.replace("36 n", "36 copy") + after)
    reject_judgment(expected[1])

    # A named hypothesis can supply a false comparison. The same
    # written claim with decide must fail on this assignment.
    assumed = request + "given : lt n 36\n%check given : lt n 36"
    source.write_text(assumed)
    assert replay(term) == (graph, rows)
    source.write_text(assumed.replace("%check given", "%check decide"))
    reject_judgment(rows)

    # A braced object belongs to the sequence grammar even with one
    # binding. Both arguments retain their actual erased proof trees.
    objects = "u : type\nx : u\np : u -> type\nkey : p x\ntoken : type\n"
    source.write_text(objects + "lift : {0 i : u}, {0 f : u -o u}. p i -> token\n%synth t : token")
    graph, rows = replay("t = lift {x} {i => i} key")
    assert rows.count("\nroot ") == 1 and rows.count("\narg 0 ") == 2
    reject(rows.replace("arg 0 ", "arg 2 ", 1))
    reject_graph(rows, graph.replace("implicit 0 ", "pi 0 ", 1))
    reject(rows.replace("NO-EVENTS-3", "NO-EVENTS-2"))
    run(checker, "--events", dag, "--steps", "1", source, reject=True)

    # A named erased callback has the same argument flow. Retain the
    # difference between erased, linear and reusable braced objects.
    for slot, term, wrapper in (("(0 f : a -o a)", "(i => i)", "arg 0 "),
                                ("{1 f : a -o a}", "{i => i}", None),
                                ("{f : a -o a}", "{i => i}", "arg 2 ")):
        source.write_text(f"a : type\nb : type\ntake : {slot} -> b\n%synth use : b")
        _, rows = replay("use = take " + term)
        if wrapper is None:
            assert "\narg " not in rows
        else:
            assert "\n" + wrapper in rows

    # Grouping can wrap a parameter, a suffix or the entire kind. The
    # same arity, tags and literal indices must replay without changes.
    def grouped_kind(kind):
        return f"a : type\np : {kind}\nkey : p a 1\n%synth use : p a 1"
    source.write_text(grouped_kind("type -> nat -> type"))
    rows = trace(source, "use = key")
    original = dag.read_text()
    for kind in ("(type) -> (nat) -> type", "type -> (nat -> (type))", "((type -> nat -> type))"):
        source.write_text(grouped_kind(kind))
        assert trace(source, "use = key") == rows and dag.read_text() == original
    for kind in ("(type -> type)", "type -> (nat -> nat -> type)"):
        source.write_text(grouped_kind(kind))
        reject_judgment(rows)
    source.write_text("p : (nat) -> (type)\n%synth use : (0 n : nat) -> p n -o p n")
    rows = trace(source, "use = n i => i")
    source.write_text("p : (nat) -> (type)\n%synth use : (0 p : nat) -> p p -o p p")
    reject_judgment(rows)
    source.write_text("k : (0 f : (nat) -> type) -> nat\n%synth use : (0 f : (nat -> (type))) -> nat")
    trace(source, "use = f => k (i => f i)")

    # A family parameter retains its grade and visibility. The plain
    # arrows have v2 parameter codes, but an erased pi is a distinct kind.
    for kind, field in (("nat -> type", "1"), ("type -> nat -> type", "a 1")):
        source.write_text(f"a : type\np : {kind}\nkey : p {field}\n%synth use : p {field}")
        trace(source, "use = key")

    for kind, field, tag in (("(0 i : nat) -> type", "1", "pi"),
                             ("{0 i : nat} -> type", "{1}", "implicit"),
                             ("{0 t : type} -> nat -> type", "{a} 1", "implicit")):
        sig = f"a : type\nx : a\np : {kind}\n"
        source.write_text(sig + f"key : p {field}\n%synth use : p {field}")
        graph, rows = replay("use = key")
        other = "pi" if tag == "implicit" else "implicit"
        reject_graph(rows, graph.replace(f"{tag} 0 ", f"{other} 0 ", 1))
        reject_graph(rows, graph.replace(f"{tag} 0 ", f"{tag} 1 ", 1))
        source.write_text(sig + "%synth use : a")
        replay("use = fst <x,x>")

    # A declaration alone selects the grammar. The same reachable
    # graph has its original v2 derivation without that declaration.
    unused = "u : type\nunused : {0 f : u -o u} -> u\n"
    ordinary = "a : type\nx : a\n%synth use : a"
    source.write_text(ordinary)
    old = trace(source, "use = x")
    original = dag.read_text()
    source.write_text(unused + ordinary)
    unchanged, linked = replay("use = x")
    assert unchanged == original
    reject(old)
    source.write_text(ordinary)
    reject(linked)

    # The full LF judgment can check an erased index and a nested
    # erased proof. It still checks lexical positions and linear usage.
    dependent = "a : type\np : a -> type\n%synth use : (0 x : a) -> p x -o p x"
    for prefix in ("", unused):
        source.write_text(prefix + dependent)
        graph, rows = replay("use = x y => y")
        older = graph.splitlines()[1:].index("var 1")
        reject_graph(rows, change(graph, "lam", 1, lambda _: older))
    source.write_text("a : type\nx : a\np : nat -> a -> type\ny : p 1 x\n%synth use : p 1 x")
    replay("use = y")
    source.write_text(unused + "a : type\nb : type\nc : type\ntake : (0 x : c) -> b\n"
                      "wrap : (a -o a) -o c\n%synth use : b")
    _, rows = replay("use = take (wrap (i => i))")
    reject(rows.replace("bind 1 ", "arg 0 ", 1))
    source.write_text(unused + "p : nat -> type\nk : (0 n : nat) -> p n\n%synth use : p 3")
    graph, rows = replay("use = k (add 1 2)")
    reject_graph(rows, graph.replace("const add ", "const mul "))

    # A later query uses the actual binding. Replacing mul by add
    # preserves its type and usage but changes the result at 1.
    source.write_text("p : nat -> type\nzero : p 0\n%synth f : nat -o nat\n%query p (f 1)")
    graph, rows = replay("f = i => mul i 0\n%check zero : p (f 1)")
    assert "query (p (f 1))" in graph
    reject_graph(rows, graph.replace("const mul ", "const add "))
    reject_graph(rows, graph.replace("query (p (f 1))", "query (p 0)"))

    # Overwidth arithmetic stays as syntax. A second occurrence
    # needing the numeral cannot reuse the first occurrence's check.
    limit = 2**256 - 1
    family = ("p : nat -> type\nzero : p 0\nv : (0 n : nat) -> p n\n"
              "%synth f : nat -o nat\n%query p (f 1)")
    source.write_text(family)
    goal = "%check zero : p (f 1)"
    replay(f"f = x => mul (add x {limit-1}) 0\n"+goal)
    replay(f"f = x => fst <mul x 0,add x {limit}>\n"+goal)
    # Congruence can identify a stuck operation after reducing either
    # operand. Swapping the operands cannot use arithmetic commutativity.
    replay(f"f = x => add (add 0 x) {limit}\n%check v (add 1 {limit}) : p (f 1)")
    replay(f"f = x => mul {limit} (add 1 x)\n%check v (mul {limit} 2) : p (f 1)")
    outside_fragment(f"f = x => add x {limit}\n%check v (add {limit} 1) : p (f 1)")
    for body in (f"mul (add x {limit}) 0", f"mul 0 (add x {limit})"):
        exact = f"f = x => {body}\n%check v (f 1) : p (f 1)"
        source.write_text(family)
        replay(exact)
        source.write_text(family+"\n%query p (f 1)")
        outside_fragment(exact+"\n"+goal)

    # A shared sum contributes two occurrences at different grades.
    source.write_text(unused + "a : type\nk : (0 n : nat) -> nat -o a\n%synth f : nat -o a")
    graph, rows = replay("f = x => k (add x 1) (add x 1)")
    assert graph.count("const add ") == 1 and rows.count("\nread 0\n") == 2
    reject(rows.replace("arg 0 ", "arg 2 ", 1))

    # Only proof terms gain natural arithmetic. A derived query
    # operand, a signed operation or an oversized literal stays out.
    source.write_text("p : nat -> type\nzero : p 0\n%query p _")
    outside_fragment("%check zero : p (mul 1 0)")
    source.write_text("a : type\nk : (int -o int) -o a\n%query a")
    outside_fragment("%check k (x => int_add x (of_nat 1)) : a")
    source.write_text(unused + "%synth n : nat")
    outside_fragment(f"n = add {2**256} 1")

    # Projections keep the usage of the entire pair. The same rows
    # can describe two selectors, but each plan binds its own graph.
    atoms = "a : type\nx : a\ny : a\n"
    source.write_text(atoms + "%query a")
    first, rows = replay("%check fst <x,y> : a")
    if lean:
        public = root / "first.plan"
        values = root / "first.values"
        public.write_text(run(lean, "--event-plan", dag, source))
        values.write_text(run(lean, "--event-values", table, dag, source))
        run(lean, "--link-events", dag, source, public, values)
    second, same = replay("%check snd <x,y> : a")
    assert first != second and rows == same
    if lean:
        run(lean, "--link-events", dag, source, public, values, reject=True)
    replay("%check snd <y,fst <x,x>> : a")

    # One shared variable is read in both arms at the same linear
    # rank, crossing a reusable binder. Both branches must spend it.
    source.write_text(atoms + "wrap : (a -> a) -o a\n%synth use : a -o a\n%query a")
    graph, rows = replay("use = i => wrap (j => fst <i,i>)\n%check x : a")
    assert graph.count("\nvar 1\n") == 1 and rows.splitlines().count("read 0") == 2
    reject(change(rows, "alt", 2, lambda arm: arm[1]))
    reject(rows.replace("alt ", "seq ", 1))

    source.write_text(atoms + "take : (0 z : a) -> a\n%synth use : (0 i : a) -> a\n%query a")
    _, rows = replay("use = i => take (snd <i,i>)\n%check x : a")
    assert "\nblocked\nblocked\nalt " in rows and "\narg 0 " in rows
    reject(rows.replace("blocked", "skip", 1))

    # Selecting the arm that uses i does not excuse the other arm.
    source.write_text(atoms + "%synth use : a -> a\n%query a")
    graph, rows = replay("use = i => fst <i,x>\n%check x : a")
    source.write_text(atoms + "%synth use : a -o a\n%query a")
    dag.write_text(graph.replace("arrow w ", "arrow 1 ", 1))
    run(checker, "--verify-proof", dag, source, reject=True)
    run(checker, "--events", dag, source, reject=True)
    # Match the new syntax exactly, including both unequal footprints.
    rows = rows.replace("skip\n", "read 0\n", 1).replace("alt 1 2\n", "alt 1 2\nbind 1 3\n")
    rows = re.sub(r"(root \d+ \d+ \d+ )([0-9]+)", lambda m: m[1] + str(int(m[2])+1), rows)
    reject(rows)
    if lean:
        run(lean, "--event-values", table, dag, source, reject=True)

    # Query slots follow every declaration. Each terminal uses a fresh
    # grade scope even for one shared lambda or a repeated proof root.
    declarations = ["a : type", "x : a", "y : a", "g : a -> type",
                    "f : (a -o a) -o g x", "t : (a -> a) -o g x", "%synth chosen : a"]
    query = "%query g chosen"
    source.write_text("\n".join(declarations[:-1] + [query, declarations[-1], query, query]))
    direct = "%check f (z => z) : g chosen\n"
    other = "%check t (z => z) : g chosen\n"
    graph, rows = replay("chosen = x\n" + direct + other + other)
    assert graph.count("\nlam ") == 1 and rows.count("\nread 0\n") == 1
    checks = [line.split()[1:] for line in graph.splitlines() if line.startswith("check ")]
    roots = [list(map(int, line.split()[1:])) for line in rows.splitlines()
             if line.startswith("root ")]
    assert len(roots) == 1 + len(checks) == 4 and checks[1] == checks[2]
    for i, ((slot, goal, term, _), (ty, body)) in enumerate(zip(roots[1:], checks), 1):
        assert (slot, goal, term) == (len(declarations) + i, int(ty) + 1, int(body) + 1)
    for field in (0, 3):
        stale = roots[-1].copy()
        assert stale[field] != roots[-2][field]
        stale[field] = roots[-2][field]
        reject(rows.rsplit("root ", 1)[0] + "root " + " ".join(map(str, stale)) + "\n")
    reject_graph(rows, graph.replace("query (g (chosen))", "query (g (x))", 1))
    reject_graph(rows, change(graph, "check", 1, lambda _: roots[0][1] - 1))
    reject_graph(rows, graph.replace("const f ", "const other::f ", 1))
    reject_graph(rows, graph.replace("const x ", "const y ", 1))

    # A different well-typed proof at a different graph address cannot
    # reuse the last flow. Its own occurrence stream still verifies.
    changed, new = replay("chosen = x\n" + direct + other + direct)
    assert changed != graph and new != rows
    reject(rows)

    # The graph itself identifies a public constant. Two legal graphs
    # can have identical root offsets and identical usage.
    source.write_text("a : type\nx : a\ny : a\n%query a")
    x, first = replay("%check x : a")
    y, second = replay("%check y : a")
    assert x != y and first == second

    source.write_text("a : type\nx : a\np : {0 i : a}. type\npx : p {x}\n%query p {x}")
    replay("%check px : p {x}")
    source.write_text(source.read_text().replace("%query p {x}", "%query p"))
    outside_fragment("%check px : p {x}")

    # One variable table per query, in first-occurrence order even under
    # a nested head. Anonymous slots are always fresh.
    atoms = "a : type\nx : a\ny : a\n"
    source.write_text(atoms + "f : a -> a\np : a -> a -> a -> a -> a -> type\n"
                      "ok : p x (f y) y x x\n%query p _ (f A) _ B B\n%query p A _ _ _ _")
    graph, rows = replay("%check ok : p x (f y) y x x\n" * 2)
    assert "query (p %0 (f %1) %2 %3 %3)" in graph
    assert "query (p %0 %1 %2 %3 %4)" in graph
    reject_graph(rows, graph.replace("(f %1)", "(f %0)", 1))
    run(checker, "--verify-events", table, dag, "--steps", "1", source, reject=True)

    # Both repeated values and their dependent domains convert through
    # the earlier checked definition, despite different graph addresses.
    source.write_text(atoms + "w : a -> type\nwx : w x\nr : (0 i j : a) -> w i -> w j -> type\n"
                      "ok : r x x wx wx\n%synth pick : a\n%query r I I X X")
    replay("pick = x\n%check ok : r pick x wx wx")
    relation = atoms + "p : a -> a -> type\npx : p x y\n"
    source.write_text(relation + "%query p _ _")
    graph, rows = replay("%check px : p x y")
    source.write_text(relation + "%query p X X")
    reject_graph(rows, graph.replace("query (p %0 %1)", "query (p %0 %0)"))

    # Explicit hidden positions participate in sharing. Omitting one
    # would insert a parameter that the source never named.
    hidden = atoms + "p : {0 i : a}. a -> type\npx : p {x} x\n"
    source.write_text(hidden + "%query p {I} I")
    replay("%check px : p {x} x")
    source.write_text(hidden + "%query p I")
    outside_fragment("%check px : p {x} x")
    source.write_text(atoms + "p : a -> type\npx : p x\n%query p public x")
    outside_fragment("%check px : p x")

    # LF replay can check anonymous lambda captures, but the event
    # fragment only admits names and applications. Repeating a variable
    # at different domains fails replay even with identical lambda syntax.
    domains = atoms + "p : (a -o a) -> (a -> a) -> type\npf : p (u => u) (u => u)\n"
    source.write_text(domains + "%query p _ _")
    outside_fragment("%check pf : p (u => u) (u => u)")
    source.write_text(domains + "%query p X X")
    dag.write_text(dag.read_text().replace("query (p %0 %1)", "query (p %0 %0)"))
    run(checker, "--verify-proof", dag, source, reject=True)

    # Named function values retain their exact prefixes. A hidden field
    # can be supplied explicitly or belong to the remaining function.
    source.write_text("a : type\nf : a -> a\np : (a -> a) -> type\npf : p f\n%query p f")
    replay("%check pf : p f")
    source.write_text(atoms + "f : {0 i : a}. a -o a\np : (a -o a) -> type\n"
                      "pf : p (f {x})\n%query p (f {I})")
    replay("%check pf : p (f {x})")
    source.write_text(atoms + "f : a -> {0 i : a}. a\np : ({0 i : a}. a) -> type\n"
                      "pf : p (f x)\n%query p (f x)")
    replay("%check pf : p (f x)")

    # Here the expected domain needs the argument applied. Ordinary
    # replay can infer it. The explicit projection requires braces.
    for x in ("x", "X"):
        source.write_text(atoms + "w : a -> type\nf : a -> {0 i : a}. w i\n"
                          "p : w x -> type\npf : p (f x {x})\n%query p (f " + x + ")")
        outside_fragment("%check pf : p (f x {x})")
        if lean:
            run(lean, "--verify-relative", source, dag, reject=True)
            run(lean, "--spine-plan", source, reject=True)

    # Keep the header at index zero so child IDs index the original rows.
    def operands(flow, at, grade):
        tag, fn, arg = flow[at].split()
        assert tag == "seq"
        if grade == 1:
            return int(fn), int(arg)
        tag, actual, child = flow[int(arg)].split()
        assert tag == "arg" and int(actual) == grade
        return int(fn), int(child)

    # Even an unselected pair member must have an object type.
    # Here substitution puts a projection or beta redex in its index.
    source.write_text("a : type\nx : a\np : a -> type\nmake : (0 i : a) -> p i\n"
                      "apply : (0 f : a -o a) -> p (f x)\n%query a")
    graph, rows = replay("%check fst <x,make (fst <x,1>)> : a")
    reject_graph(rows, graph.replace("fst ", "snd ", 1))
    replay("%check fst <x,apply (i => i)> : a")

    # A comparison premise and a checked function can occur together.
    # Even a reused decide node must check at each expected proposition.
    source.write_text("u : type\ntoken : type\nlift : (u -o u) -> token\n"
                      "win : type\njoin : lt 1 2 -> token -> win\n%query win")
    _, rows = replay("%check join decide (lift (i => i)) : win")
    reject(change(rows, "read", 1, lambda _: 1))

    take = "win : type\ntake : (0 i : lt 1 2) -> ne 2 1 -o win\n%query win"
    source.write_text(take)
    graph, rows = replay("%check take decide decide : win")
    assert graph.count("\ndecide\n") == 1
    flow = rows.splitlines()
    fn, second = operands(flow, int(flow[-1].split()[-1]), 1)
    _, first = operands(flow, fn, 0)
    assert first != second and flow[first] == flow[second] == "skip"
    reject(change(rows, "arg", 1, lambda _: 2))
    reject_graph(rows, graph.replace("arrow 0 ", "arrow 1 ", 1))

    # Make just the second proposition false in both the checked source
    # and the graph. All syntax rows are still reachable in the same order.
    header, *nodes = graph.splitlines()
    ne = next(i for i, row in enumerate(nodes) if row.startswith("const ne "))
    left = next(i for i, row in enumerate(nodes) if row.startswith(f"app {ne} "))
    last = next(i for i, row in enumerate(nodes) if row.startswith(f"app {left} "))
    nodes[last] = f"app {left} {nodes[left].split()[2]}"
    source.write_text(take.replace("ne 2 1", "ne 2 2"))
    reject_graph(rows, "\n".join([header, *nodes]) + "\n")

    # The type argument contains two grade-zero applications. A named
    # hypothesis is still usable without an arithmetic decision.
    source.write_text("win : type\naccept : (0 f : type) -> f -> win\n%query win")
    _, rows = replay(f"%check accept (lt 0 {2**256 - 1}) decide : win")
    flow = rows.splitlines()
    fn, decision = operands(flow, int(flow[-1].split()[-1]), 2)
    _, comparison = operands(flow, fn, 0)
    partial, upper = operands(flow, comparison, 0)
    _, lower = operands(flow, partial, 0)
    assert flow[lower] == flow[upper] == flow[decision] == "skip"
    source.write_text("win : type\nassume : lt 2 1\ntake : lt 2 1 -> win\n%query win")
    replay("%check take assume : win")
    source.write_text("win : type\ntake : lt 01 2 -> win\n%query win")
    outside_fragment("%check take decide : win")

    # An earlier checked numeral can pass through several names. Use
    # the same decide node against a binding and a later query premise.
    named = ("win : type\n%synth low : nat\n%synth high : nat\n"
             "%synth a : nat\n%synth b : nat\n%synth ok : lt b high\n"
             "take : ne high low -o win\n%query win")
    source.write_text(named)
    graph, rows = replay("low = 1\nhigh = 3\na = low\nb = a\nok = decide\n"
                         "%check take decide : win")
    assert graph.count("\ndecide\n") == 1
    reject_graph(rows, graph.replace("num 1\n", "num 4\n"))
    # Conversion gives a and low the same value. The declaration in
    # the graph must nevertheless preserve its exact source operand.
    source.write_text(named.replace("ne high low", "ne high a"))
    reject_judgment(rows)

    # A hypothesis needs no computed value for n.
    source.write_text("win : type\nn : nat\nhyp : lt 1 n\ntake : lt 1 n -> win\n%query win")
    replay("%check take hyp : win")

    # An earlier binding supplies a known value for a decision.
    # An opaque name instead requires the supplied hypothesis.
    source.write_text("q : nat -> type\naccept : (0 i : nat) -> lt 1 i -> q i\n"
                      "%synth n : nat\n%query q n")
    graph, rows = replay("n = 2\n%check accept n decide : q n")
    reject_graph(rows, graph.replace("num 2\n", "num 0\n"))
    source.write_text("win : type\nn : nat\nhyp : lt 1 n\n"
                      "take : (0 i : nat) -> lt 1 i -> win\n%query win")
    replay("%check take n hyp : win")

    # The same decide occurs under four comparisons. Changing 3 to
    # 0 preserves both disequalities but falsifies the first ordering.
    source.write_text("win : type\ntake : (1 a : nat) -> (b : nat) -> ne a b -> lt b a -> win\n"
                      "join : win -> win -> win\n%query win")
    graph, rows = replay("%check join (take 3 2 decide decide) (take 2 1 decide decide) : win")
    assert graph.count("\ndecide\n") == 1
    reject_graph(rows, graph.replace("num 3\n", "num 0\n"))

    # The inner a shadows both the hidden argument and the global.
    source.write_text("win : type\na : nat\ntake : {0 a : nat} -> (0 a : nat) -> ne 1 a -> win\n"
                      "%query win")
    graph, rows = replay("%check take {1} 2 decide : win")
    reject_graph(rows, graph.replace("var 0\n", "var 1\n"))
    source.write_text("win : type\na : nat\nunused : (0 a : int) -> ne 1 a -> win\n"
                      "ok : win\n%query win")
    outside_fragment("%check ok : win")

    # An erased product in a proof also declares its binder's domain.
    # A lambda with only an inferred domain cannot supply one.
    source.write_text("win : type\ntake : (0 a : type) -> win\ncall : (nat -> win) -> win\n%query win")
    replay("%check take ((0 n : nat) -> lt 0 n) : win")
    outside_fragment("%check call (i => take (lt i 2)) : win")

    # A comparison can itself be a terminal goal. Its annotation uses
    # the actual name even before the binding appears in the source.
    mixed = ("%query lt 1 n\nmark : nat -> type\ntwo : mark 2\n%synth n : nat\n"
             "%query mark n\n%query ne n 1")
    proof = ("n = 2\n%check decide : lt 1 n\n%check two : mark n\n"
             "%check decide : ne n 1")
    source.write_text(mixed)
    graph, rows = replay(proof)
    assert [s for s in graph.splitlines() if s.startswith("query ")] == [
        "query (lt 1 (n))", "query (mark (n))", "query (ne (n) 1)"]
    checks = [s.split()[2] for s in graph.splitlines() if s.startswith("check ")]
    assert checks[0] == checks[2] != checks[1]
    reject_graph(rows, graph.replace("query (lt 1 (n))", "query (lt 1 2)"))
    outside_fragment(proof.replace("lt 1 n", "lt 1 2"))

    # A declared hypothesis can supply evidence of a false comparison.
    # Swapping in decide must check that proposition independently.
    source.write_text("given : lt 3 1\n%query lt 3 1")
    graph, rows = replay("%check given : lt 3 1")
    reject_graph(rows, re.sub(r"const given [0-9]+\n", "decide\n", graph))
    source.write_text("n : nat\nhyp : lt 0 n\n%query lt 0 n")
    replay("%check hyp : lt 0 n")
    source.write_text("%query ne 2 1")
    replay("%check decide : ne 2 1")

    # Ordinary LF may check a scalar answer after arithmetic setup.
    # The event reader cannot discard that setup or a public marker.
    for goal in ("lt 1 (add 1 1)", "lt public 1 2", "lt 01 2"):
        source.write_text("%query " + goal)
        outside_fragment("%check decide : lt 1 2")

    # The first-use schedule is local to each query. Commuting a sum
    # preserves its value but changes the source operation. A temporary
    # of the same name from the previous query cannot supply its value.
    source.write_text("%synth n : nat\np : nat -> type\nthree : p 3\nsix : p 6\n"
                      "%query p (add 1 n)\n%query p (mul 3 n)")
    graph, rows = replay("n = 2\n%check three : p 3\n%check six : p 6")
    first, second = [line for line in graph.splitlines() if line.startswith("query %")]
    assert first.split(" := ")[0] == second.split(" := ")[0]
    assert "(+ 1 (n))" in first and "(* 3 (n))" in second
    reject_graph(rows, graph.replace("(+ 1 (n))", "(+ (n) 1)"))
    reject_graph(rows, graph.replace(second+"\n", ""))
    reject_graph(rows, graph.replace(second, first))

    # Equal literal expressions share a slot. Repeated occurrences
    # of an assigned name still have distinct operand addresses.
    pair = "p : nat -> nat -> type\nok : p 3 3\n"
    source.write_text(pair+"%query p (add 1 2) (add 1 2)")
    graph, _ = replay("%check ok : p 3 3")
    setup, = [line for line in graph.splitlines() if line.startswith("query %")]
    slot = setup.split()[1]
    assert f"query (p {slot} {slot})\n" in graph
    source.write_text(pair+"%synth n : nat\n%query p (add 1 n) (add 1 n)")
    graph, rows = replay("n = 2\n%check ok : p 3 3")
    a, b = [line for line in graph.splitlines() if line.startswith("query %")]
    assert a != b and a+"\n"+b in graph
    reject_graph(rows, graph.replace(a+"\n"+b, b+"\n"+a))

    # Only scheduled fields acquire numerals. A bare name keeps
    # its identity, and even an unused intermediate must fit.
    source.write_text("p : nat -> nat -> type\nok : p 2 3\n%synth n : nat\n%query p n (add 1 n)")
    replay("n = 2\n%check ok : p n 3")
    outside_fragment("n = 2\n%check ok : p 2 3")
    source.write_text(f"p : nat -> type\nzero : p 0\n%query p (mul (add {2**256-1} 1) 0)")
    outside_fragment("%check zero : p 0")

    # A written decimal stays a literal through the source, query row
    # and checked goal. The single-binding format keeps its own route.
    natural = "p : nat -> type\npy : p 1\n"
    source.write_text(natural + "%synth pick : p 1")
    trace(source, "pick = py")
    source.write_text(natural + "%query p 1 # 0009")
    graph, rows = replay("%check py : p 1")
    reject_graph(rows, graph.replace("num 1", "num 01"))
    reject_graph(rows, graph.replace("query (p 1)", "query (p 0)"))

    source.write_text("p : {0 n : nat}. nat -> type\npy : p {0} 1\n"
                      "%query p {0} X\n%query p {I} 1")
    graph, rows = replay("%check py : p {0} 1\n" * 2)
    assert "query (p 0 %0)" in graph and "query (p %0 1)" in graph

    source.write_text("p : nat -> type\nany : (0 n : nat) -> p n\n%query p _")
    limit = 2**256
    replay(f"%check any {limit-1} : p {limit-1}")
    outside_fragment(f"%check any {limit} : p {limit}")
    for pattern in ("01", "public 1"):
        source.write_text(natural + "%query p " + pattern)
        outside_fragment("%check py : p 1")
    source.write_text(natural + "%query p (X+1)")
    outside_fragment("%check py : p 1\n%inputs 0")
    source.write_text("p : int -> type\npy : p 1\n%query p 1")
    outside_fragment("%check py : p 1")
    source.write_text("p : int -> type\npy : p (-1)\n%query p (-1)")
    outside_fragment("%check py : p (-1)")

    # Earlier definitions can be convertible to a numeral. They cannot
    # replace a literal at a fixed position of an open pattern.
    source.write_text("p : nat -> nat -> type\npy : p 1 2\n%synth a : nat\n%query p 1 X")
    outside_fragment("a = 1\n%check py : p a 2")

    # Both scalar names denote 1. A concrete name must remain at its
    # own query position, including when another position is open.
    source.write_text("p : nat -> nat -> type\npy : p 1 1\n%synth n : nat\n%synth m : nat\n"
                      "%query p n m\n%query p n X")
    names = "n = 1\nm = n\n"
    ground = "%check py : p n m\n"
    graph, _ = replay(names + ground + "%check py : p n 1")
    assert "query (p (n) (m))" in graph and "query (p (n) %0)" in graph
    outside_fragment(names + "%check py : p m n\n%check py : p n 1")
    outside_fragment(names + ground + "%check py : p 1 n")
    source.write_text("n : nat\np : nat -> type\npy : p n\n%query p n")
    replay("%check py : p n")

    # A checked scalar call must keep its exact head and operand,
    # even when evaluation returns the same numeral as another slot.
    source.write_text(natural + "%synth f : nat -> nat\n%query p (f 1)")
    replay("f = x => x\n%check py : p (f 1)")
    outside_fragment("f = x => x\n%check py : p 1")
    source.write_text("p : nat -> nat -> type\npy : p 1 1\n%synth n : nat\n"
                      "%synth f : nat -> nat\n%query p (f n) X")
    both = "n = 1\nf = x => x\n"
    replay(both + "%check py : p (f n) 1")
    outside_fragment(both + "%check py : p (f 1) n")
    outside_fragment(both + "%check py : p 1 (f n)")

    # Terminal replay permits a long spine of checked proof arguments.
    # Occurrence projection still requires ordinary syntax depth.
    source.write_text("a : type\nx : a\nf : a -o a\n%query a")
    n = 300
    dag.write_text("NO-LF-1\ntype\nconst a 0\narrow 1 1 1\nconst f 2\nconst x 1\n" +
                   "".join(f"app 3 {i}\n" for i in range(4, 4+n)) + f"query (a)\ncheck 1 {4+n}\n")
    run(checker, "--verify-proof", dag, source)
    run(checker, "--events", dag, source, reject=True)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    evidence, dag, table = (root / name for name in ("text", "graph", "events"))
    for name in ("apply", "swap", "additive", "dependent", "push", "transpose"):
        source = examples / (name + ".no")
        trace(source, run(no, "--proof", source))

    source = root / "goal.no"
    terminal_queries()
    # Graph sharing does not share usage: this lambda appears once in
    # the syntax table, under a different grade at each binding.
    def shared(left, right):
        declarations = ["a : type", f"%synth first : a {left} a",
                        "spare : a", f"%synth again : a {right} a"]
        source.write_text("\n\n".join(declarations) + "\n")
        evidence.write_text("first = u => u\nagain = v => v\n")
        graph = run(checker, "--compile-proof", evidence, source)
        evidence.unlink()
        dag.write_text(graph)
        run(checker, "--verify-proof", dag, source)
        result = run(checker, "--events", dag, source)
        assert result == run(no, "--events", dag, source)
        verify(source, result)

        header, *body = result.splitlines()
        assert header == "NO-EVENTS-3"
        goals = [i for i, line in enumerate(declarations, 1) if line.startswith("%synth")]
        bindings = [line.split()[2:] for line in graph.splitlines() if line.startswith("bind ")]
        assert bindings[0][1] == bindings[1][1]
        roots = [(i, *map(int, line.split()[1:])) for i, line in enumerate(body, 1)
                 if line.startswith("root ")]
        assert len(roots) == len(bindings) == len(goals)
        for (row, slot, ty, term, flow), ordinal, (goal, value) in zip(roots, goals, bindings):
            assert (slot, ty, term) == (ordinal, int(goal) + 1, int(value) + 1)
            assert flow == row - 1
        return result, roots

    other, _ = shared("->", "-o")
    linked, (first, again) = shared("-o", "->")
    reject(other)
    # Root coordinates are one-based. Changing only the declaration
    # slot, type, term or preceding flow breaks the chronological link.
    reject(change(linked, "root", 1, lambda _: again[1]))
    reject(change(linked, "root", 2, lambda _: again[2]))
    reject(change(linked, "root", 3, lambda _: first[2]))
    reject(change(linked, "root", 4, lambda _: again[4]))
    reject(change(linked, "read", 1, lambda row: int(row[1]) + 1))
    reject(change(linked, "bind", 1, lambda _: 2))
    lines = linked.splitlines(keepends=True)
    lines[first[0]], lines[again[0]] = lines[again[0]], lines[first[0]]
    reject("".join(lines))
    reject(linked.replace("NO-EVENTS-3", "NO-EVENTS-2"))
    reject(linked + linked.splitlines()[-1] + "\n")

    # Use the declarations as written, including inferred constructor
    # parameters. Surface case syntax compiles to the generated eliminator.
    data = (examples / "data.no").read_text()
    expr, vec = (re.search(rf"^%data {name}\b[^\n]*(?:\n[ \t]+[^\n]*)+", data, re.M)[0] for name in ("expr", "vec"))
    source.write_text(expr + "\n%synth mirror : expr -o expr")
    rows = trace(source, "mirror = e => case e of\n  lit n => lit n\n  plus l r => plus r l")
    graph = dag.read_text()
    reject_graph(rows, change(graph, "const lit", 4, lambda _: 1))
    reject_graph(rows, change(graph, "const plus", 5, lambda _: 3))
    reject_graph(rows, change(graph, "const expr_case", 4, lambda _: 2))
    reject_graph(rows, graph.replace("pi 1 ", "arrow 1 ", 1))
    for tag in (" constructor 0 2", " eliminator 1"):
        reject_graph(rows, graph.replace(tag, ""))
    reject(change(rows, "const", 1, lambda _: 0))

    goal = "\n%synth one : (0 a : type) -> a -o vec 1 a"
    source.write_text(vec + goal)
    rows = trace(source, "one = a x => cons x nil")
    graph = dag.read_text()
    reject_graph(rows, graph.replace("implicit 0 ", "pi 0 ", 1))
    # Both constructors still have the same LF types when declared as
    # opaque constants. Their original graph requires constructor metadata.
    opaque = ("vec : nat -> type -> type\nnil : {0 a : type} -> vec 0 a\n"
              "cons : {0 a : type} -> {0 n : nat} -> a -o vec n a -o vec (add n 1) a")
    source.write_text(opaque + goal)
    reject_judgment(rows)
    trace(source, "one = a x => cons x nil")

    # Ordering directives can put the length before the element type.
    # Grouping, partial order and typed binders elaborate to the same DAG.
    def ordered_cons(prefix):
        return vec.replace("cons :", f"cons : {prefix}") + goal

    source.write_text(ordered_cons("{N A} ->"))
    one = "one = a x => cons {0} {a} x nil"
    rows = trace(source, one)
    graph = dag.read_text()
    for order in ("{N} ->", "{N} -> {A} ->", "{0 N : nat} -> {0 A : type} ->"):
        source.write_text(ordered_cons(order))
        assert trace(source, one) == rows and dag.read_text() == graph
    source.write_text(ordered_cons("{A N} ->"))
    reject_judgment(rows)

    # A listed name hides a global, including a family in argument position.
    # A nearer explicit binder in the function argument still wins.
    tags = "tag : nat -> type -> type\nn : type\na : nat -> type\n"
    signature = "put : {n a} -> a -o ((0 n : type) -> n -o n) -> tag n a\n"
    want = "%synth use : nat -o tag 3 nat"
    proof = "use = x => put {3} {nat} x (b y => y)"
    source.write_text(tags + signature + want)
    rows = trace(source, proof)
    graph = dag.read_text()
    for declarations in (vec + "\n" + signature, signature + vec):
        source.write_text(tags + declarations + "\n" + want)
        assert trace(source, proof) == rows and dag.read_text() == graph
    for bad in ("{} -> A", "{_} -> A", "{A} -> {A} -> A", "{N} -> A -o A",
                "{a} -> (0 a : type) -> a -o a", "{n} -> n -o tag n n"):
        source.write_text(tags + signature + vec + f"\nunused : {bad}\n" + want)
        reject_judgment(rows)

    # The erased subject may be abstracted when the result still
    # depends on the index. Both spellings keep the actual two lambdas.
    unary = ("p : nat -> type\nz : p 0\n"
             "step : (0 k : nat) -> p k -o p (add k 1)\n"
             "%data box : nat -> type where\n  empty : box 0\n"
             "  seal : (0 i : nat) -> p i -o box (add i 1)\n")
    source.write_text(unary + "%synth use : (0 n : nat) -> box n -o p n")
    trace(source, "use = n x => case x return (i b => p i) of\n"
                  "\n  empty => z\n  seal k y => step k y")
    rows = trace(source, "use = n x => box_caseDep (i b => p i) {n} x <z,step>")
    reject(change(rows, "minst", 5, lambda row: row[3]))
    # The unary encoding omits the arity. An explicit alias is invalid.
    reject(change(rows, "mall", 5, lambda _: 2))
    # The subject is erased only in the motive. It is still the live
    # argument to caseDep, so its actual variable read must be charged.
    reject(change(rows, "var", 6, lambda _: 0))
    graph = dag.read_text()
    reject_graph(rows, graph.replace("eliminator 2", "eliminator 1", 1))
    # Alter only the erased subject at the conclusion of the generated
    # type. Its projection is unchanged, so checking that alone is unsafe.
    header, *nodes = graph.splitlines()
    operator = next(row for row in nodes if row.startswith("const box_caseDep "))
    result = int(operator.split()[2])
    while nodes[result].split()[0] in ("pi", "implicit", "arrow"):
        result = int(nodes[result].split()[3])
    tag, fn, arg = nodes[result].split()
    assert tag == "app" and nodes[int(arg)] == "var 1"
    nodes[result] = f"app {fn} {nodes.index('var 0')}"
    reject_graph(rows, "\n".join([header, *nodes]) + "\n")

    # At the call site, swapping the natural and the erased subject
    # changes only the body of the inner lambda. Both nodes already exist.
    header, *nodes = graph.splitlines()
    op = nodes.index(operator)
    lam = next(int(row.split()[2]) for row in nodes if row.startswith(f"app {op} "))
    inner = int(nodes[lam].split()[1])
    body = int(nodes[inner].split()[1])
    tag, family, arg = nodes[body].split()
    assert tag == "app" and nodes[int(arg)] == "var 1"
    wrong = nodes.index(f"app {family} {nodes.index('var 0')}")
    nodes[inner] = f"lam {wrong}"
    reject_graph(rows, "\n".join([header, *nodes]) + "\n")

    # A captured motive and a constructor's own motive have independent
    # ranks, even across type, natural and linear object arguments.
    source.write_text("h : (0 r : nat -> type, 0 a : type, 0 q : nat -> type, "
                      "0 k : nat) -> a -o q k -o r k\n"
                      "%data box : nat -> type where\n"
                      "  seal : (0 a : type, 0 q : nat -> type, 0 k : nat) -> a -o q k -o box k\n"
                      "\n%synth use : (0 r : nat -> type, 0 n : nat) -> box n -o r n")
    trace(source, "use = r n x => box_caseDep (i b => r i) {n} x (h (j => r j))")

    # A motive can compute on the erased subject in full LF. Neither
    # dependent case nor induction may project such a motive away.
    source.write_text("p : nat -> type\nz : p 0\n%data box : nat -> type where\n"
                      "  empty : box 0\n%synth use : p 0")
    for op in ("box_caseDep", "box_ind"):
        trace(source, f"use = {op} (i b => p i) {{0}} empty z")
        outside_fragment(f"use = {op} (i b => p (box_case {{nat}} {{i}} b 0)) {{0}} empty z")

    # The first recursive field precedes the second index. Its hypothesis
    # still refers to i, while the second one uses j+1. Only hypotheses
    # inherit the live field grades and the entire algebra is reusable.
    source.write_text("p : nat -> type\nz : p 0\n"
                      "join : (0 i j : nat) -> p i -o p (add j 1) -> p (add i j)\n"
                      "%data tree : nat -> type where\n  leaf : tree 0\n"
                      "  fork : (0 i : nat, 1 l : tree i, 0 j : nat, r : tree (add j 1)) -> "
                      "tree (add i j)\n%synth use : (0 n : nat) -> tree n -o p n")
    rows = trace(source, "use = n x => tree_ind (i b => p i) {n} x "
                         "<z,i l j r a b => join i j a b>")
    binds = [line.split() for line in rows.splitlines() if line.startswith("bind ")]
    assert [b[5] for b in binds] == ["1", "0", "0", "1", "2"]
    for binder in binds[1:]:
        reject(change(rows, "bind " + binder[1], 5, lambda row: 1 if row[5] != "1" else 2))
    header, *nodes = dag.read_text().splitlines()
    op = next(row for row in nodes if row.startswith("const tree_ind "))
    method = int(op.split()[2])
    for _ in range(3):  # motive, natural and scrutinee
        method = int(nodes[method].split()[3])
    assert nodes[method].startswith("arrow w ")
    nodes[method] = nodes[method].replace("arrow w ", "arrow 1 ")
    reject_graph(rows, "\n".join([header, *nodes]) + "\n")

    # Changing only the erased subject of an induction hypothesis
    # leaves the entire unary projection intact. The full product binds it.
    header, *nodes = dag.read_text().splitlines()
    arms = int(nodes[method].split()[2])
    branch = int(nodes[arms].split()[2])
    while nodes[branch].startswith("pi "):
        branch = int(nodes[branch].split()[3])
    assert nodes[branch].startswith("arrow 1 ")
    hypothesis = int(nodes[branch].split()[2])
    op, fn, child = nodes[hypothesis].split()
    assert op == "app" and nodes[int(child)] == "var 2"
    nodes[hypothesis] = f"app {fn} {nodes.index('var 0')}"
    reject_graph(rows, "\n".join([header, *nodes]) + "\n")

    # Child and unrestricted hypothesis have the same type. Redirecting
    # the argument of step changes no linear footprint, yet uses a child
    # available only to types. Keep step distinct from the constructor.
    path = ("%data path : nat -> type where\n  start : path 0\n"
            "  grow : (0 i : nat) -> path i -> path (add i 1)\n"
            "step : (0 i : nat) -> path i -> path (add i 1)\n")
    goal = "%synth use : (0 n : nat) -> path n -o path n"
    source.write_text(path + goal)
    term = "use = n x => path_ind (i b => path i) {n} x <start,i child ih => step i ih>"
    rows = trace(source, term)
    header, *nodes = dag.read_text().splitlines()
    step = next(i for i, row in enumerate(nodes) if row.startswith("const step "))
    fn = nodes.index(f"app {step} {nodes.index('var 2')}")
    use = nodes.index(f"app {fn} {nodes.index('var 0')}")
    nodes[use] = f"app {fn} {nodes.index('var 1')}"
    dag.write_text("\n".join([header, *nodes]) + "\n")
    run(checker, "--verify-proof", dag, source, reject=True)
    run(checker, "--events", dag, source, reject=True)
    reject(rows)
    # Erased child domains belong only to generated declarations.
    source.write_text(path + "unused : (0 x : path 0) -> path 0\n" + goal)
    outside_fragment(term)

    natural_telescopes(source)
    live_arithmetic(source)
    ordinary_motives(source)

    # A type parameter cannot stand for a natural index.
    for name, body in [
        ("fold", "vec_ind (k b y => vec k b) xs <b => nil, b k x tail ih => cons x ih>"),
        ("rebuild", "case xs return (k b y => vec k b) of\n  nil => nil\n  cons x rest => cons x rest"),
    ]:
        source.write_text(vec + f"\n%synth {name} : (0 n : nat, 0 a : type) -> vec n a -o vec n a")
        outside_fragment(f"{name} = n a xs => {body}")

    # An unused block must also pass admission. A later family can use
    # earlier declarations. Its own recursive fields must be direct.
    box = "%data box : type -> type where\n  pack : (0 t : type) -> t -o box t\n"
    prefix = f"{expr}\n{box}{vec}\n%data tree : type where\n  "
    goal = "\nconsume : (0 a : type) -> a -o expr\n%synth take : box expr -o expr"
    source.write_text(prefix + "c : box expr -o tree\nunused : {0 a : type} -> a -o a" + goal)
    take = "take = x => box_case {expr} {expr} x consume"
    rows = trace(source, take)
    for bad in ("", "c : expr", "c : (tree -o expr) -o tree", "c : box tree -o tree",
                "tree_ind : tree", "c : vec A A -o tree"):
        source.write_text(prefix + bad + goal)
        reject_judgment(rows)

    # First-order free parameters are inferred even in unused declarations.
    source.write_text(prefix + "c : tree\nunused : A -o A" + goal)
    trace(source, take)
    # Even unused declarations must be in the fragment. These valid LF
    # examples erase an arbitrary object or index by a tree.
    for extra in ("c : (0 i : int) -> tree",
                  "c : tree\nunused : (0 i : int) -> tree",
                  "c : tree\nunused : tree -> type"):
        source.write_text(prefix + extra + goal)
        outside_fragment(take)
    # The event reader needs a self-contained data signature.
    (root / "types.no").write_text("expr : type")
    source.write_text("%import types\n%open types\n" + box + goal)
    outside_fragment(take)

    # Renaming the library and permuting the dimensions changes both
    # lexical addresses. The generated proof must still check.
    turned = (examples / "transpose.no").read_text().replace("fold", "reduce")
    turned = turned.replace("zipWith", "combine").replace("transpose", "turn")
    source.write_text(turned.replace("0 n : nat, m : nat,", "m : nat, 0 n : nat,"))
    trace(source, run(no, "--proof", source))

    # Contextual words are ordinary names outside the constructs that
    # consume them. The declaration and the proof use the same spelling.
    source.write_text("%data box:type where\n  end:box\nof:box-obox\n%synth return:box")
    trace(source, "return=of end")

    # Prefix arithmetic is available only when the operator is global.
    # Renaming n to add must reject the application, while using the
    # shadowing natural variable alone is valid and gives its own graph.
    shape = "p:nat->type\n%synth use:(0 n:nat) -> p (add 1 n)-op (add 1 n)"
    source.write_text(shape)
    rows = trace(source, "use=n x=>x")
    for bad in ("add", "case", "1n", "n?", "q::n", "n\0"):
        source.write_text(re.sub(r"\bn\b", bad, shape))
        reject_judgment(rows)
    source.write_text("p:nat->type\n%synth use:(0 add:nat) -> p add-op add")
    trace(source, "use=add x=>x")

    # All four local roles can hide global atoms, families or objects.
    # A simultaneous renaming still gives the same lexical addresses.
    rename = dict(zip("anpx", "npxa"))
    for binders in ("(0 a : type, 0 n : nat, 0 p : nat -> type, ",
                    "{0 a : type} -> {0 n : nat} -> {0 p : nat -> type} -> ("):
        goal = f"vec : nat -> type -> type\n%synth use : {binders}1 x : vec n a & p n) -> vec n a & p n"
        source.write_text(goal)
        rows = trace(source, "use = a n p x => x")
        original = dag.read_text()
        for kind in ("type", "nat -> type", "nat"):
            extra = "".join(f"{name} : {kind}\n" for name in rename)
            source.write_text(extra + re.sub(r"\b[anpx]\b", lambda m: rename[m[0]], goal))
            assert trace(source, "use = n p x a => a") == rows
            assert dag.read_text() == original
        for local in ("nat", "add"):
            source.write_text(goal.replace("1 x :", f"1 {local} :"))
            assert trace(source, f"use = a n p {local} => {local}") == rows
            assert dag.read_text() == original

    # Capture changes a real reference. The old graph cannot keep using
    # the hidden declaration, even when the new type is well formed.
    for decl, domain, result, valid in [
        ("p : type", "type", "p", True),
        ("p : nat -> type", "nat -> type", "p 0", True),
        ("p : type", "nat", "p", False),
        ("p : nat -> type", "type", "p 0", False),
    ]:
        goal = f"{decl}\n%synth use : (0 q : {domain}) -> {result} -o {result}"
        source.write_text(goal)
        rows = trace(source, "use = q x => x")
        original = dag.read_text()
        source.write_text(goal.replace("0 q :", "0 p :"))
        run(checker, "--verify-proof", dag, source, reject=True)
        reject(rows)
        if lean:
            run(lean, "--event-plan", dag, source, reject=True)
        if valid:
            trace(source, "use = p x => x")
            assert dag.read_text() != original
        else:
            evidence.write_text("use = p x => x")
            run(checker, "--compile-proof", evidence, source, reject=True)

    # The same application node means q n in the goal and q i in the
    # motive. Replacing the latter with i uses a natural as a type.
    hidden = ("k : {0 p : nat -> type} -> (0 n : nat) -> p n\n"
              "%synth use : (0 q : nat -> type, 0 n : nat) -> q n")
    source.write_text(hidden)
    rows = trace(source, "use = q => k {i => q i}")
    for tag, field, wrong in [("mref", 4, 1), ("mall", 4, 0), ("mbind", 5, 1),
                              ("mintro", 4, 0), ("minst", 5, 0)]:
        reject(change(rows, tag, field, lambda _: wrong))
    header, *nodes = dag.read_text().splitlines()
    inst, = (r.split() for r in rows.splitlines() if r.startswith("minst "))
    arg = int(nodes[int(inst[1]) - 1].split()[2])
    nodes[arg] = f"lam {nodes.index('var 0')}"
    reject_graph(rows, "\n".join([header, *nodes]) + "\n")
    source.write_text(hidden.replace("{0 p : nat -> type} -> (0 n :", "(0 p : nat -> type, 0 n :"))
    run(checker, "--verify-proof", dag, source, reject=True)
    reject(rows)

    # Declaring an unused predicate cannot change ordinary term binders.
    source.write_text("%synth use : (1 n : nat) -> nat")
    identity = trace(source, "use = n => n")
    source.write_text("p : nat -> type\n%synth use : (1 n : nat) -> nat")
    verify(source, identity)

    # The same n may instantiate an erased and a live argument in
    # either order. Only the latter contributes to the consumption.
    for first, second in [(0, 1), (1, 0)]:
        source.write_text("p : nat -> type\nq : nat -> type\n"
                          f"f : ({first} i : nat, {second} j : nat) -> p i -o q j\n"
                          "%synth use : (1 n : nat, 1 x : p n) -> q n")
        rows = trace(source, "use = n x => f n n x")
        reads = [line.split() for line in rows.splitlines() if line.startswith("narg ")]
        assert [int(r[6] != "0") for r in reads] == [first, second]
        reject(change(rows, "narg", 3, lambda _: second))
        reject(change(rows, "narg", 5, lambda _: 0))
    for tag, column in [("npi", 4), ("nbind", 5), ("nintro", 4), ("fiber", 1), ("napp", 5)]:
        reject(change(rows, tag, column, lambda _: 0))

    # Change the same binder in the source, graph and rows. Both bodies
    # remain well typed, but one drops the linear input and one copies it.
    plain = "a : type\nf : nat -o nat -o a -o a\ng : a\n%synth use : (n : nat) -> a"
    for body in ("g", "f n n g"):
        source.write_text(plain)
        rows = trace(source, f"use = n => {body}")
        source.write_text(plain.replace("(n : nat)", "(1 n : nat)"))
        dag.write_text(dag.read_text().replace("pi w ", "pi 1 "))
        linear = change(rows, "npi", 3, lambda _: 1)
        reject(change(linear, "nbind", 5, lambda _: 1))

    # The proof and natural are the first of their respective sorts.
    # They occupy distinct live slots across the type and motive binders.
    source.write_text("k : (0 a : type) -> a -o nat -o a\n"
                      "%synth use : (1 n : nat, 0 a : type, 1 x : a, 0 p : nat -> type) -> a")
    mixed = trace(source, "use = n a x p => k a x n")
    obj, = (r.split() for r in mixed.splitlines() if r.startswith("var "))
    nat, = (r.split() for r in mixed.splitlines() if r.startswith("narg "))
    reject(change(mixed, "var", 4, lambda _: nat[5]))
    reject(change(mixed, "narg", 5, lambda _: obj[4]))

    # Both the inferred witness and its binder visibility are explicit
    # in the graph, even though the natural cannot consume a resource.
    hidden = "p : nat -> type\nk : {0 n : nat} -> p n -o p n\n%synth use : p 6 -o p 6"
    source.write_text(hidden)
    rows = trace(source, "use = x => k x")
    reject(change(rows, "nlit", 1, lambda _: 0))
    source.write_text(hidden.replace("{0 n : nat} ->", "(0 n : nat) ->"))
    run(checker, "--verify-proof", dag, source, reject=True)
    reject(rows)

    # A later natural binder shifts the index in an earlier object's
    # type. It leaves the identity of the object binder intact.
    source.write_text("p : nat -> type\n%synth use : (0 n : nat, 1 x : p n, 0 m : nat) -> p n")
    shifted = trace(source, "use = n x m => x")
    reject(change(shifted, "nvar", 4, lambda _: 1))

    # The full-width endpoint is an index, not a host-size address.
    for n in (2**256 - 1, 2**256):
        source.write_text(f"p : nat -> type\nk : (0 n : nat) -> p n\n%synth use : p {n}")
        if n < 2**256:
            trace(source, f"use = k {n}")
        else:
            outside_fragment(f"use = k {n}")
    source.write_text("p : nat -> type\nk : (0 n : nat) -> p n\n%synth use : p 7")
    folded = trace(source, "use = k (add 1 (mul 2 3))")
    reject(folded.replace("nmul ", "nadd ", 1))
    reject(change(folded, "nadd", 4, lambda row: row[5]))
    # The outer product is zero in both cases. Each intermediate
    # still has to fit the same word as a literal.
    source.write_text("p : nat -> type\nk : (0 n : nat) -> p n\n%synth use : p 0")
    trace(source, f"use = k (mul 0 (add {2**256 - 2} 1))")
    outside_fragment(f"use = k (mul 0 (add {2**256 - 1} 1))")
    # A natural may also be ordinary evidence. Arithmetic primitives
    # are supported only in index expressions.
    source.write_text("%synth use : nat")
    literal = trace(source, "use = 7")
    reject(change(literal, "num", 1, lambda _: 0))
    source.write_text("%synth use : nat -o nat")
    outside_fragment("use = n => add n 1")

    # Crossing both sorts of quantifier lifts both arguments of the
    # stored type. The one live use still belongs to x.
    vec = "vec : nat -> type -> type\n"
    source.write_text(vec + "%synth use : (0 n : nat, 0 a : type, 1 x : vec n a, "
                            "0 m : nat, 0 b : type) -> vec n a")
    rows = trace(source, "use = n a x m b => x")
    reject(change(rows, "fiber", 5, lambda _: 0))

    # A natural argument and an erased type can each be a raw variable.
    # Neither may read the other slot, even at equal usage.
    source.write_text(vec + "k : (0 n : nat, 0 a : type) -> vec n a\n"
                            "%synth use : (0 n : nat, 0 a : type) -> vec n a")
    rows = trace(source, "use = n a => k n a")
    _, *graph = dag.read_text().splitlines()
    for op, wrong in [("napp", "var 0"), ("inst", "var 1")]:
        row = next(r for r in rows.splitlines() if r.startswith(op + " "))
        reject_argument(rows, int(row.split()[1]) - 1, graph.index(wrong))

    # Even a constant result requires a fully applied type argument.
    source.write_text(vec + "k : (0 a : type) -> vec 0 nat\n%synth use : vec 0 nat")
    rows = trace(source, "use = k (vec 0 nat)")
    _, *graph = dag.read_text().splitlines()
    _, _, target, app = graph[-1].split()
    reject_argument(rows, int(app), int(graph[int(target)].split()[1]))  # k (vec 0)
    source.write_text("p : nat -> type\nk : (0 f : nat -> type) -> f 0\n%synth use : p 0")
    outside_fragment("use = k p")

    # The source supplies the signature. Renaming a binder and adding an
    # unused declaration preserve the judgment. Changing a reachable type,
    # binder form or goal name invalidates the graph.
    source.write_text("a : type\ng : a -o a\n%synth take : (1 x : a) -> a")
    named = trace(source, "take = x => g x")
    # A valid last row cannot replace the source's explicit goal.
    goal, = (r for r in named.splitlines() if r.startswith("goal "))
    atom = next(i for i, r in enumerate(named.splitlines()) if r.startswith("atom "))
    reject(named.replace(goal + "\n", ""))
    reject(change(named, "goal", 3, lambda _: atom))
    reject(named.replace("NO-EVENTS-2", "NO-EVENTS-1"))
    renamed = "a : type\nunused : a\ng : a -o a\n%synth take : (1 y : a) -> a"
    source.write_text(renamed)
    verify(source, named)
    for old, new in [("g : a -o", "g : a ->"), ("(1 y : a) ->", "a -o"), ("take", "other")]:
        source.write_text(renamed.replace(old, new))
        run(checker, "--verify-proof", dag, source, reject=True)
        reject(named)

    # Grouping binders preserves the named telescope and its grades.
    source.write_text("a : type\n%synth take : (x : a, y : a) -> a")
    grouped = trace(source, "take = x y => x")
    source.write_text("a : type\n%synth take : (x y : a) -> a")
    verify(source, grouped)

    # An unused declaration preserves the goal. Each grouped binder
    # doubles its domain in the expanded type, even at shallow depth.
    if lean:
        for depth, oversized in [(12, False), (16, True)]:
            domain = "a"
            for _ in range(depth):
                domain = f"(x y : {domain}) -> a"
            source.write_text(f"a : type\nunused : {domain}\n%synth take : (x y : a) -> a")
            run(lean, "--verify-events", table, dag, source, reject=oversized)

    # Two different opaque types may give the same pattern of local rows.
    # The signature still determines which global atom is in scope.
    source.write_text("%synth ident : nat -o nat")
    natural = trace(source, "ident = x => x")
    source.write_text("%synth ident : int -o int")
    reject(natural)
    trace(source, "ident = x => x")

    source.write_text("a : type\n%synth take : a -> a -> a")
    outer = trace(source, "take = x y => x")
    inner = trace(source, "take = x y => y")
    # The same source accepts each witness. The lookup must follow the
    # selected de Bruijn index, even though both binders have the same type.
    assert outer != inner
    reject(outer)
    reject(change(inner, "var", 2, lambda _: 0))  # Drop its environment.
    reject(change(inner, "var", 4, lambda _: 0))  # Drop the lookup target.
    reject(inner + inner.splitlines()[-1] + "\n")
    reject("\n".join(inner.splitlines()[:-1]) + "\n")
    # Extra fields, different framing and redundant encodings of the
    # same numeric references must not create equivalent event streams.
    reject(change(inner, "var", 2, lambda row: "0" + row[2]))
    reject(inner.replace("atom ", "atom 0 ", 1))
    reject(inner.rstrip("\n"))
    graph = dag.read_text()
    for malformed in (graph + "var 0\n", graph.replace("\nbind ", "\nvar 0\nbind "),
                      graph.replace("var 0", "var 00"),
                      graph.replace("bind take", "bind other")):
        assert malformed != graph
        dag.write_text(malformed)
        reject(inner)
    dag.write_text(graph)
    # The same text remains valid with a linear second binder. The prior
    # unrestricted graph and rows describe a different public judgment.
    source.write_text("a : type\n%synth take : a -> a -o a")
    evidence.write_text("take = x y => y")
    run(checker, "--verify-proof", evidence, source)
    run(checker, "--verify-proof", dag, source, reject=True)
    reject(inner)

    # The graph shares a term across contexts; the derivation checks
    # that occurrence against the type of the corresponding alternative.
    source.write_text("a : type\nb : type\n%synth ids : (a -o a) & (b -o b)")
    trace(source, "ids = <x => x, y => y>")
    source.write_text("a : type\n%synth both : a -o a & a")
    shared = trace(source, "both = x => <x,x>")
    reject(change(shared, "pair", 5, lambda row: row[4]))
    reject(change(shared, "var", 6, lambda _: 0))
    reject(change(shared, "use", 4, lambda _: 0))
    # Additive branches may consume the same set in different orders.
    source.write_text("a : type\njoin : a -o a -o a\n%synth flip : a -o a -o a & a")
    orders = trace(source, "flip = x y => <join x y, join y x>")
    reject(change(orders, "merge", 6, lambda _: 0))

    # Same payload type and footprint. The graph still fixes the injection.
    source.write_text("a : type\n%synth tag : a -o a + a")
    left = trace(source, "tag = x => inl x")
    trace(source, "tag = x => inr x")
    reject(left)
    source.write_text("a : type\nb : type\nf : a -o b\ng : a -o b\n%synth use : a + a -o b")
    arms = trace(source, "use = s => cases s f g")
    reject(change(arms, "arms", 5, lambda row: row[4]))
    reject(change(arms, "cases", 5, lambda row: row[4]))
    # Even equal-typed handlers have an order in the given graph.
    row = next(line for line in arms.splitlines() if line.startswith("arms "))
    fields = row.split()
    fields[4], fields[5] = fields[5], fields[4]
    reject(arms.replace(row, " ".join(fields)))

    # The left handler's inferred codomain reduces to the expected one.
    # Bypassing the row that checks conversion must still fail.
    source.write_text("p : nat -> type\na : type\nb : type\n"
                      "f : a -o p (add 3 4)\ng : b -o p 7\n%synth use : a + b -o p 7")
    converted = trace(source, "use = s => cases s f g")
    reject(change(converted, "handler", 4, lambda _: 0))
    reject(change(converted, "arms", 4,
                  lambda row: converted.splitlines()[int(row[4])].split()[4]))

    # The inner binder row supplies a perfectly plausible arrow for
    # x => (y => y) x. But the function of an application must infer
    # its type without that annotation. Even the raw row transitions
    # accept this stream, so the framing check is essential.
    source.write_text("a : type\n%synth use : a -> a")
    dag.write_text("NO-LF-1\ntype\nconst a 0\narrow w 1 1\nvar 0\n"
                   "lam 3\napp 4 3\nlam 5\nbind use 2 6\n")
    reject_judgment("""NO-EVENTS-2
atom 2 0 0 0 0 0
arrow 0 0 2 1 1 0
goal 0 0 2 0 0 0
bind 7 0 2 1 2 0
bind 5 4 2 1 2 0
var 4 5 1 5 0 0
lam 5 4 2 5 6 0
var 4 4 1 4 0 0
app 6 4 1 7 8 0
lam 7 0 2 4 9 0
""")

    # The first projection fixes the expected type of the inner lambda.
    # The other arrow is convertible, but selecting it for both the
    # binder and the lambda changes the public derivation.
    source.write_text("p : nat -> type\na : type\nb : type\ng : a -o p 7\n"
                      "%synth use : ((a -o p 7) -o b) & ((a -o p (add 3 4)) -o b) -o b")
    rows = trace(source, "use = f => (fst f) (x => g x)")
    fields = [line.split() for line in rows.splitlines()]
    binder, = (r for r in fields if r[0] == "bind" and r[2] != "0")
    other, = (str(i) for i, r in enumerate(fields)
              if r[0] == "arrow" and r[4] == binder[4] and str(i) != binder[3])
    for row in fields:
        if row[0] in ("bind", "lam") and row[1] == binder[1]:
            row[3] = other
    reject("\n".join(" ".join(row) for row in fields) + "\n")

    # Both alternatives consume x. The subject s is consumed separately.
    source.write_text("a : type\nb : type\njoin : a -o a -o b\n%synth use : a -o a + a -o b")
    captured = trace(source, "use = x s => cases s (u => join x u) (v => join v x)")
    for rule in ("arms", "cases"):
        reject(change(captured, rule, 6, lambda _: 0))
    source.write_text("a : type\nb : type\n%synth use : a + a + b -o a + b")
    trace(source, "use = s => cases s (p => cases p (x => inl x) (y => inl y)) (z => inr z)")

    # These are valid unrestricted functions. Tightening just the input
    # grade leaves the same syntax, but invalidates its resource flow.
    for declarations, result, body in [
        ("hi : a", "a & a", "<x,hi>"),               # Unequal branch footprints.
        ("f : a -o b -o c\ng : a -o b", "c", "f x (g x)"),  # Overlapping subtrees.
        ("f : a -> b\ng : b -o c", "c", "g (f x)"),  # Linear capture in a many argument.
    ]:
        unrestricted = f"a : type\nb : type\nc : type\n{declarations}\n%synth goal : a -> {result}"
        source.write_text(unrestricted)
        rows = trace(source, f"goal = x => {body}")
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
        source.write_text(f"a : type\ncollect : {ty}\n%synth deep : {ty}")
        rows = trace(source, f"deep = {names} => collect {names}")
        reject(change(rows, "app", 5, lambda row: row[4]))

    # The same graph variable appears in both a type and a term.
    source.write_text("%synth ident : (0 a : type) -> a -o a")
    rows = trace(source, "ident = a x => x")
    if lean:
        run(lean, "--spine-plan", source)
        run(lean, "--spine-values", dag, source)
    reject(change(rows, "tvar", 4, lambda _: 1))
    reject(change(rows, "tbind", 5, lambda _: 1))
    reject(change(rows, "intro", 4, lambda row: row[5]))

    # Specializing a local function consumes f once. The erased
    # argument b is outside both object binders.
    source.write_text("%synth use : (0 b : type) -> ((0 t : type) -> t -o t) -o b -o b")
    rows = trace(source, "use = b f x => f b x")
    reject(change(rows, "inst", 6, lambda _: 0))

    # A live binder survives type abstraction. Its type is weakened
    # under b, and its consumption still belongs to the original x.
    source.write_text("%synth keep : (0 a : type, 1 x : a, 0 b : type) -> a")
    rows = trace(source, "keep = a x b => x")
    reject(change(rows, "var", 4, lambda row: row[2]))

    # A type application under a term binder uses the mixed lexical index.
    source.write_text("id : (0 t : type) -> t -o t\n%synth use : (0 a : type) -> a -o a")
    rows = trace(source, "use = a x => id a x")
    reject(change(rows, "inst", 5, lambda row: row[3]))
    reject(change(rows, "inst", 3, lambda row: row[5]))
    # Redirect each application to the other binder: object as type,
    # then type as object. Both variable nodes also occur in the goal.
    _, *graph = dag.read_text().splitlines()
    for i, row in enumerate(graph):
        if row.startswith("app "):
            _, _, arg = row.split()
            wrong = {"var 1": "var 0", "var 0": "var 1"}[graph[int(arg)]]
            reject_argument(rows, i, graph.index(wrong))

    # One raw variable node can denote different types on opposite
    # sides of an arrow. The anonymous codomain binder shifts its index.
    source.write_text("id : (0 t : type) -> t -o t\n"
                      "%synth use : (0 x y : type) -> (x -o y) -o x -o y")
    trace(source, "use = x y f z => id (x -o y) f z")
    mixed = "%synth use : (0 a b : type, 1 f : a -o a -o b, 1 x y : a) -> b"
    source.write_text(mixed)
    grouped = trace(source, "use = a b f x y => f y x")
    source.write_text(mixed.replace("a b :", "a : type, 0 b :").replace("x y :", "x : a, 1 y :"))
    verify(source, grouped)

    # A constant type family ignores its argument. The graph still fixes
    # each argument, even when erasure and both result types coincide.
    source.write_text("k : (0 a : type) -> nat\n%synth use : (0 t u : type) -> nat & nat")
    previous = trace(source, "use = t u => <k t, k u>")
    trace(source, "use = t u => <k u, k t>")
    reject(previous)

    # The motive is erased and its result is constant. Its body still
    # checks the outer natural under a type binder and its own parameter.
    source.write_text("box : nat -> type -> type\nk : (0 p : nat -> type) -> nat\n"
                      "%synth use : (0 n : nat, 0 a : type) -> nat")
    rows = trace(source, "use = n a => k (i => box (add n i) a)")
    graph = dag.read_text()
    reject_graph(rows, graph.replace("var 2", "var 3"))
    swap = {"var 1": "var 2", "var 2": "var 1"}
    reject_graph(rows, "\n".join(swap.get(line, line) for line in graph.split("\n")))

    # A global atom and a bound type variable are distinct even where
    # both are in scope and neither contributes a linear use.
    source.write_text("k : (0 a : type) -> nat\n%synth use : (0 t : type) -> nat")
    rows = trace(source, "use = t => k t")
    atom = next(line for line in rows.splitlines() if line.startswith("atom "))
    local = next(line for line in rows.splitlines() if line.startswith("tvar "))
    reject(rows.replace(atom, "tvar 0 0 0 1 0 0"))
    reject(rows.replace(local, f"atom {atom.split()[1]} 0 0 0 0 0"))

    # The type argument fits in either graph. Repeating it twice in
    # the result crosses the 32,768-node limit only in the second case.
    source.write_text("u : type\nb : type\np : (0 t : type) -> b & (t & t)\n%synth use : b")
    ty = "u"
    for _ in range(12):
        ty = f"({ty} & {ty})"
    trace(source, f"use = fst (p {ty})")
    outside_fragment(f"use = fst (p ({ty} & {ty}))")

    # Successive natural substitutions must count both copies of the
    # first argument even though it folds to zero. At depth 12 the
    # graph still fits but the four trees in the result exceed 32,768.
    source.write_text("p : nat -> type\nk : (0 n m : nat) -> p 0 & p (add (add n n) (add m m))\n"
                      "%synth use : p 0")
    tree = sum_tree("0", 11)
    trace(source, f"use = fst (k {tree} {tree})")
    tree = f"(add {tree} {tree})"
    outside_fragment(f"use = fst (k {tree} {tree})")

    # Beta reduction copies the entire index at each use of i.
    # Both results fold to p 0, but only the first fits in 32,768 nodes.
    source.write_text(f"p : nat -> type\nk : (0 f : nat -> type) -> f {sum_tree('0', 7)}\n"
                      "%synth use : p 0")
    trace(source, f"use = k (i => p {sum_tree('i', 7)})")
    outside_fragment(f"use = k (i => p {sum_tree('i', 8)})")

    # Independent depth bound: one product and two chains of 127
    # arrows give an instantiated type of height 256.
    arrows = "u -o " * 127
    source.write_text(f"u : type\np : (0 t : type) -> u & ({arrows}t)\n%synth use : u")
    trace(source, f"use = fst (p ({arrows}u))")
    outside_fragment(f"use = fst (p ({arrows}u -o u))")

    # A constant family still needs a supported type argument.
    source.write_text("b : type\nk : (0 t : type) -> b\n%synth use : b")
    trace(source, "use = k ({0 t : type} -> t -o t)")
    for unsupported in ("not b", "{1 x : b} -> b", "{x : b} -> b", "type -> b"):
        outside_fragment(f"use = k ({unsupported})")
    source.write_text("a : type\n%synth ident : (0 i : a) -> a -o a")
    trace(source, "ident = i x => x")
    erased_objects(source)

tools = "Rust and Lean" if lean else "Rust"
print(f"LF events ({tools}): mixed binders, type substitution, additive branches and wide resource sets")
