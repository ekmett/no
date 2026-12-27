"""Check Rust LF graphs relative to an explicitly declared signature."""
from itertools import permutations
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 4:
    raise SystemExit("usage: relative.py NO NO_CHECK NO_LEAN")
no, check, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                       text=True, capture_output=True, timeout=15)
    error = 1 if tool == lean else 2
    assert p.returncode == (error if reject else 0), (p, source.read_bytes()[:500])
    if reject:
        assert p.stderr and not p.stdout, p
        return p.stderr
    return p.stdout


def verify(text, graph, *, reject=False):
    source.write_text(text)
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source, reject=reject)
    status = run(lean, "--verify-relative", source, dag, reject=reject)
    if not reject:
        assert status == "accept relative LF graph\n", status
    return status


def compile_graph(text, body):
    source.write_text(text)
    term.write_text("use = " + body + "\n")
    graph = run(check, "--compile-proof", term, source)
    term.unlink()
    verify(text, graph)
    return graph


def elimination(required, given):
    return f"""idx : type
a : type
token : idx -> type
result : idx -> type
elim : {{0 n : idx}} -> token n -o (0 p : idx -> type) -> {required} -o p n
%synth use : (0 n : idx) -> token n -o {given} -o result n
"""


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, dag, term = (root / name for name in ("relay.no", "graph.lno", "term"))

    def bindings(text, answers):
        source.write_text(text)
        term.write_text(answers)
        graph = run(check, "--compile-proof", term, source)
        term.unlink()
        verify(text, graph)
        return graph
    def roots(graph):
        return {name: (ty, value) for _, name, ty, value in
                (line.split() for line in graph.splitlines() if line.startswith("bind "))}

    def change(graph, row, replacement):
        lines = graph.splitlines()
        assert lines.count(row) == 1 and row != replacement
        lines[lines.index(row):lines.index(row)+1] = [replacement] if replacement else []
        return "\n".join(lines) + "\n"

    # A projected pair is checked in the original single signature.
    # Switching the side changes its type. Both arms must use the
    # same linear variables, including the unselected arm.
    atoms = "a : type\nb : type\nx : a\ny : b\n"
    text = atoms + "%synth use : a\n"
    graph = compile_graph(text, "fst <x,y>")
    verify(text, graph.replace("\nfst ", "\nsnd "), reject=True)
    linear = atoms + "%synth use : a -o a\n"
    compile_graph(linear, "i => fst <i,i>")
    graph = compile_graph(linear.replace("-o", "->"), "i => fst <i,x>")
    verify(linear, graph.replace("arrow w ", "arrow 1 "), reject=True)

    # Arithmetic heads use the actual primitive type and two explicit
    # linear arrows. A shared variable still costs one use per occurrence.
    unary = "%synth use : nat -o nat\n"
    compile_graph(unary, "add 3")
    compile_graph("%synth use : nat -o nat -o nat\n", "mul")
    live = "%synth use : (1 x : nat) -> nat\n"
    graph = compile_graph(live, "x => mul x 0")
    for altered in ("implicit 1 ", "arrow w ", "arrow 0 "):
        verify(live, graph.replace("arrow 1 ", altered, 1), reject=True)
    verify(live, graph.replace("const mul ", "const unregistered "), reject=True)
    graph = compile_graph("%synth use : (x : nat) -> nat\n", "x => add x x")
    verify(live, graph.replace("pi w ", "pi 1 "), reject=True)
    compile_graph("%synth use : (1 add : nat) -> nat\n", "add => mul add 0")
    compile_graph("%synth use : nat -o nat -o int\n", "x y => of_nat (add x y)")

    # The body is checked inside the graph. It supplies no arithmetic
    # operators to declaration types, even on unused declarations.
    text = "p : nat -> type\nzero : p 0\n" + unary + "%query p (use 1)\n"
    graph = bindings(text, "use = x => mul x 0\n%check zero : p (use 1)\n")
    verify(text, graph.replace("const mul ", "const add "), reject=True)
    source.write_text(text.replace("zero :", "extra : p (mul 1 0)\nzero :"))
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag, reject=True)

    def arithmetic_queries():
        # Repeated literal expressions share a temporary. A reversed
        # operand order needs a fresh one even when the result agrees.
        base = "p : nat -> nat -> type\nanswer : p 3 3\n"
        claim = "%check answer : p 3 3\n"
        same = base + "%query p (add 1 2) (add 1 2)\n"
        graph = bindings(same, claim)
        setup, = [row for row in graph.splitlines() if row.startswith("query %")]
        slot = setup.split()[1]
        assert f"query (p {slot} {slot})\n" in graph
        verify(same, change(graph, setup, ""), reject=True)
        verify(same, change(graph, setup, setup + "\n" + setup), reject=True)
        reverse = base + "%query p (add 1 2) (add 2 1)\n"
        verify(reverse, graph, reject=True)
        other = bindings(reverse, claim)
        first, second = [row for row in other.splitlines() if row.startswith("query %")]
        assert first == setup and first.split()[1] != second.split()[1]
        verify(reverse, change(other, second, first), reject=True)

        # The outer product and the second field share a temporary.
        # Replacing its addition with multiplication preserves both
        # values. Only the correspondingly changed source admits it.
        prefix = "size : nat = 2\np : nat -> nat -> type\nhit : p 8 4\n"
        text = prefix + "%query p (mul size (add 2 2)) (add 2 2)\n"
        answer = "%check hit : p 8 4\n"
        graph = bindings(text, answer)
        shared, = [line for line in graph.splitlines() if line.endswith(":= (+ 2 2)")]
        ref = shared.split()[1]
        assert f"(* (size) {ref})\n" in graph and f" {ref})\ncheck " in graph
        edited = change(graph, shared, shared.replace("(+", "(*"))
        verify(text, edited, reject=True)
        run(lean, "--event-plan", dag, source, reject=True)
        assert bindings(text.replace("add", "mul"), answer) == edited
        run(lean, "--event-plan", dag, source)

        # A name is allocated at each use. Keep the original schedule
        # and fact unchanged, but give the binding a different value.
        named = base + "%synth n : nat\n%query p (add 1 n) (add 1 n)\n"
        graph = bindings(named, "n = 2\n" + claim)
        a, b = [row for row in graph.splitlines() if row.startswith("query %")]
        assert a != b
        verify(named, graph.replace(a+"\n"+b, b+"\n"+a), reject=True)
        verify(named, change(graph, "num 2", "num 4"), reject=True)

        # Arithmetic consumes the earlier name through its alias.
        # Only computed fields may be replaced by their numerals.
        mixed = ("p : nat -> nat -> type\nanswer : p 2 7\n%synth n : nat\n%synth m : nat\n"
                 "%query p n (add (mul 3 m) 1)\n")
        prefix = "n = 2\nm = n\n"
        bindings(mixed, prefix + "%check answer : p n 7\n")
        term.write_text(prefix + "%check answer : p 2 7\n")
        dag.write_text(run(check, "--compile-proof", term, source))
        term.unlink()
        run(check, "--verify-proof", dag, source)
        run(lean, "--verify-relative", source, dag, reject=True)

        # The final zero fits, but an intermediate exceeds the bound.
        source.write_text("p : nat -> type\nz : p 0\n"
                          f"%query p (mul (add {2**256 - 1} 1) 0)\n")
        term.write_text("%check z : p 0\n")
        dag.write_text(run(check, "--compile-proof", term, source))
        term.unlink()
        run(lean, "--verify-relative", source, dag, reject=True)

    arithmetic_queries()

    # The graph names the actual alias, even if a literal at that
    # position would compute the same result.
    prefix = "oldSize : nat = 4\ncopy : nat = oldSize\n"
    query = "p : nat -> type\nhit : p 5\n%synth use : nat\n%query p (add use 1)\n"
    graph = bindings(prefix + query, "use = copy\n%check hit : p 5\n")
    assert "def copy " in graph and "def oldSize " in graph
    verify(prefix.replace("= oldSize", "= 4") + query, graph, reject=True)
    verify(prefix + query, change(graph, "num 4", "num 3"), reject=True)

    # A body omitted from the graph still has its own lexical prefix.
    plain = "%synth use : nat\n"
    graph = compile_graph(plain, "7")
    verify(prefix + plain, graph)
    for invalid in ("oldSize : nat = copy\ncopy : nat = 4\n",
                    "tag : type\ncopy : nat = tag\n"):
        verify(invalid + plain, graph, reject=True)
    source.write_text("oldSize : nat = 04\n" + plain)
    run(lean, "--verify-relative", source, dag, reject=True)

    # The written zero is a hidden operand. It creates no variable
    # slot, and both N positions must share one instantiated value.
    def natural_indices():
        top = (1 << 256) - 1
        header = "rel : {0 i : nat}. nat -> nat -> type\n"
        fact = f"ok : rel {{0}} {top} {top}\n"
        ask = "%query rel {0} N N\n"
        text = header + fact + ask
        graph = bindings(text, f"%check ok : rel {{0}} {top} {top}\n")
        assert "query (rel 0 %0 %0)" in graph
        verify(text.replace(ask, "%query rel {1} N N\n"), graph, reject=True)
        verify(text, change(graph, "num 0", "num 00"), reject=True)
        # Rust ordinary replay normalizes leading zeros. Relative
        # checking requires canonical decimals even in unused rows.
        for bad in ("01", str(top+1)):
            source.write_text(header + f"unused : rel {{0}} {bad} {bad}\n" + fact + ask)
            dag.write_text(graph)
            run(lean, "--verify-relative", source, dag, reject=True)

        base = "p : nat -> type\none : p 1\n%synth first : p 1\n"
        bindings(base + "%synth second : p 1\n", "first = one\nsecond = first\n")

    natural_indices()

    # A fixed check has no graph slot. The same binding must satisfy
    # both the named assumption and the decision at that source prefix.
    def fixed_checks():
        first = "%synth n : nat\n"
        named = "mark : nat -> type\nlater : mark 37\n%check later : mark n\n"
        decision = "%check decide : lt 36 n\n"
        for assertion in (named, decision):
            source.write_text(first + assertion)
            verify(first + assertion, run(no, "--proof-graph", source))

        last = "%synth m : nat\n%check decide : lt n m\n"
        text = first + named + decision + last
        graph = bindings(text, "n = 37\nm = 38\n")
        verify(text.replace("mark 37", "mark 36"), graph, reject=True)
        verify(text.replace("lt 36 n", "lt 37 n"), graph, reject=True)
        verify(text.replace("lt 36 n", "lt n m"), graph, reject=True)

        # An explicitly assumed proof is available even when the
        # decision procedure cannot establish its proposition.
        given = first + "given : lt 37 n\n%check given : lt 37 n\n" + last
        verify(given, graph)
        verify(given.replace("%check given", "%check decide"), graph, reject=True)

    fixed_checks()

    # A dependent operand compares its declared type with the domain
    # after substitution. Unfolding one name on each side need not put
    # the two indices at the same point in the installed chain.
    def alias_checks():
        prefix = ("a : type\nbase : a\nother : a\n"
                  "%synth y : a\n%synth x : a\n")
        choices = "y = base\nx = y\n"
        family = "p : a -> type\nr : (0 i : a) -> p i -> type\n"
        for actual, expected in (("x", "y"), ("y", "x")):
            text = (prefix + family + f"z : p {actual}\nyes : r {actual} z\n"
                    f"%check yes : r {expected} z\n")
            graph = bindings(text, choices)
            for bad in ("r other z", "r x base", "p x", "r x", "r x z z", "type", "a"):
                verify(text.partition("%check")[0] + "%check yes : " + bad + "\n",
                       graph, reject=True)

        # The same proof remains valid through a longer chain inside
        # a nested index. Do not depend on the number of alias steps.
        links = ["y"] + [f"x{i}" for i in range(12)]
        text = ("a : type\nbase : a\nf : a -> a\n" +
                "".join(f"%synth {v} : a\n" for v in links) +
                "p : a -> type\nr : (0 i : a) -> p (f (f i)) -> type\n"
                "z : p (f (f y))\nyes : r y z\n" +
                f"%check yes : r {links[-1]} z\n")
        bindings(text, "".join(f"{v} = {t}\n" for v, t in zip(links, ["base"] + links)))

        # Type indices are erased, including the unused linear variable.
        # Its spelling must not escape or hide an incompatible result.
        text = (prefix + "p : a -> type\nr : (0 i : a) -> p i -> (a -o a) -> type\n"
                "z : p y\nyes : r y z (j => base)\n%check yes : r x z (j => base)\n")
        graph = bindings(text, choices)
        for body in ("other", "missing", "r", "j"):
            verify(text.replace("r x z (j => base)", f"r x z (j => {body})"), graph, reject=True)
    alias_checks()

    # Formation at an opaque declaration, binding or answer sees the
    # same earlier definitions. Only the first two extend the signature.
    def formation_sites():
        prefix = ("a : type\nbase : a\nother : a\n%synth y : a\n%synth x : a\n"
                  "p : a -> type\nr : (0 i : a) -> p i -> type\n")
        choices = "y = base\nx = y\n"
        head = prefix + "z : p y\n"
        text = head + "yes : r x z\n%query a\n"
        graph = bindings(text, choices + "%check base : a\n")
        for bad in ("r other z", "r x base", "r x", "r x z z"):
            verify(text.replace("r x z", bad), graph, reject=True)
        verify(prefix + "yes : r x z\nz : p y\n%query a\n", graph, reject=True)
        verify(text.replace("yes :", "bad : (1 t : type) -> a\nyes :"), graph, reject=True)

        # A local in a type index is weakened under the next binder.
        # This unused assumption has no row in the supplied graph.
        nested = (head.replace("p i -> type", "p i -> (a -o nat -o a) -> type") +
                  "given : r x z (i j => i)\n%query a\n")
        graph = bindings(nested, choices + "%check base : a\n")
        verify(nested.replace("i j => i", "i j => j"), graph, reject=True)

        header = head + "yes : r y z\n"
        for goal in ("r x z", "r X z", "r x Z"):
            text = header + f"%query {goal}\n"
            graph = bindings(text, choices + "%check yes : r x z\n")
            rows = run(check, "--events", dag, source)
            table = root / "formation.events"
            table.write_text(rows)
            run(lean, "--verify-events", table, dag, source)
            verify(text.replace("p y", "p other"), graph, reject=True)

        # The same two valid pair projections spend identical resources.
        # Only the first installs an x that makes the later goal well formed.
        text = header + "%query r x z\n"
        graph = bindings(text, "y = base\nx = fst <y,other>\n%check yes : r x z\n")
        table.write_text(run(check, "--events", dag, source))
        run(lean, "--verify-events", table, dag, source)
        verify(text, graph.replace("\nfst ", "\nsnd "), reject=True)
        run(lean, "--verify-events", table, dag, source, reject=True)

        # A linear input in the type's lambda can be ignored. The
        # lambda in a live binding still has to use its own input.
        header = (prefix.replace("p i -> type", "p i -> (a -o a) -> type") +
                  "z : p y\nyes : r y z (j => base)\n")
        text = header + "%synth answer : r x z (j => x)\n%synth spare : (i : a) -> a\n"
        graph = bindings(text, choices + "answer = yes\nspare = i => base\n")
        for value in ("j", "other", "missing"):
            verify(text.replace("j => x", "j => " + value), graph, reject=True)
        verify(text.replace("(i : a)", "(1 i : a)"), graph.replace("pi w ", "pi 1 "), reject=True)
    formation_sites()

    # Queries see the completed signature, even when written before
    # the bindings they mention. Moving them preserves encounter order.
    def final_queries():
        declarations = "a : type\ny : a\nf : a -o a\np : {0 i : a}. type\npy : p {f y}\n"
        first, second = "%synth first : a\n", "%synth second : a\n"
        left, right = "%query p {f first}\n", "%query p {f second}\n"
        interleaved = declarations + left + first + right + second + left
        source.write_text(interleaved)
        verify(interleaved, run(no, "--proof-graph", source))

        # These two definitions have identical bodies. All the answers
        # use py, but the written goals distinguish first and second.
        text = ("first = y\nsecond = y\n%check py : p {f first}\n"
                "%check py : p {f second}\n%check py : p {f first}\n")
        graph = bindings(interleaved, text)
        ids = roots(graph)
        assert ids["first"] == ids["second"]
        ordered = declarations + first + second
        verify(ordered + left + right + left, graph)
        verify(ordered + right + left + left, graph, reject=True)
        lines = graph.splitlines(keepends=True)
        checks = [i for i, line in enumerate(lines) if line.startswith("check ")]
        a, b, c = checks
        assert lines[a] == lines[c] != lines[b]
        assert lines[a].split()[2] == lines[b].split()[2]
        # Both target nodes already exist. Mutate the final occurrence
        # without introducing a forward reference or a dead graph node.
        for offset in (-1, 0):
            edited = lines.copy()
            edited[c + offset] = lines[b + offset]
            verify(interleaved, "".join(edited), reject=True)
        verify(interleaved, "".join(lines[:c - 1]), reject=True)
        prefix = bindings(ordered, "first = y\nsecond = y\n")
        verify(ordered + left, prefix, reject=True)
        # Inferring an omitted index is outside this reader. Do not
        # fall back to accepting only the bindings in that case either.
        verify(ordered + "%query p\n", prefix, reject=True)

    final_queries()

    # A named partial application can mention a later binding in a
    # query. That same reference cannot appear in an earlier declaration.
    def function_argument():
        base = "a : type\nx : a\ny : a\nf : a -> a -> a\np : (a -> a) -> type\n"
        query = "%query p (f chosen)\n"
        text = base + "ok : p (f y)\n" + query + "%synth chosen : a\n"
        source.write_text(text)
        graph = run(no, "--proof-graph", source)
        verify(text, graph)
        proof = run(lean, "--spine-proof", source)
        assert bindings(text, proof) == graph
        verify(text, graph.replace("const y ", "const x "), reject=True)
        verify(text.replace("ok : p (f y)", "ok : p (f chosen)"), graph, reject=True)
        verify(text.replace("p (f chosen)", "p (f {chosen})"), graph, reject=True)
        verify(text.replace(query, "%query p\n"), graph, reject=True)

    function_argument()

    # A lambda in a source index is checked at the product exposed
    # by the preceding arguments. Its application tags remain exact.
    indexed = """a : type
x : a
p : a -> type
out : type
rule : {0 t : type}. (t -o t) -o out
valid : out -> type
ok : valid (rule {p x} (z => z))
%synth chosen : out
%synth done : valid chosen
"""
    graph = bindings(indexed, "chosen = rule {p x} (u => u)\ndone = ok\n")
    table = root / "events"
    rows = run(check, "--events", dag, source)
    assert rows.startswith("NO-EVENTS-3\n") and rows == run(no, "--events", dag, source)
    table.write_text(rows)
    assert run(lean, "--verify-events", table, dag, source) == "accept events\n"
    run(check, "--verify-events", table, dag, source)
    verify(indexed.replace("(z => z)", "((λ v => v))"), graph)
    verify(indexed.replace("z => z", "z => x"), graph, reject=True)
    # The declaration is unused. Its body can capture a linear
    # variable under erasure, but the result must still be well typed.
    audit = "inspect : (a -o a) -> a\nunused : (1 x : a) -> p (inspect (v => x))\n"
    audited = indexed.replace("%synth chosen", audit + "%synth chosen")
    verify(audited, graph)
    verify(audited.replace("v => x", "v => ok"), graph, reject=True)
    verify(audited.replace("v => x", "v => chosen"), graph, reject=True)

    # A braced argument keeps its visibility, including a lambda
    # introduced in a declaration which the graph does not mention.
    hidden = "invoke : {0 f : a -o a}. a\nextra : p (invoke {u => u})\n"
    verify(indexed.replace("%synth chosen", hidden + "%synth chosen"), graph)

    # Unfold step and contract the redex inside the second index.
    beta = ("a : type\nobserve : (a -o a) -> a\np : a -> type\nok : p (observe (x => x))\n"
            "%synth step : a -o a\n%synth done : p (observe (v => step v))\n")
    bindings(beta, "step = x => x\ndone = ok\n")

    # One shared lambda can ignore a linear argument in the type
    # index. The live proof must still respect its own grade.
    live = ("a : type\nvalue : a\np : (a -o a) -> type\nok : p (z => value)\n"
            "%synth first : (t : a) -> a\n%synth done : p (z => value)\n")
    graph = bindings(live, "first = z => value\ndone = ok\n")
    assert "linear usage" in verify(live.replace("(t : a)", "(1 t : a)"),
                                     graph.replace("pi w ", "pi 1 "), reject=True)

    # An implicit argument can be inferred by Rust, but this reader
    # still requires it, even with a single terminal binding.
    explicit = ("a : type\nx : a\np : a -> type\nobserve : {0 t : type}. t -o (t -o t) -o a\n"
                "ok : p (observe {a} x (z => z))\n%synth first : a\n")
    graph = bindings(explicit + "%synth second : a\n", "first = x\nsecond = x\n")
    dag.write_text(graph)
    source.write_text(explicit.replace("observe {a}", "observe") + "%synth second : a\n")
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag, reject=True)
    run(check, "--events", dag, source, reject=True)
    bindings(explicit, "first = x\n")
    source.write_text(explicit.replace("observe {a}", "observe"))
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag, reject=True)

    # A parameter with no declared visibility cannot head a call.
    dag.write_text(graph)
    source.write_text("a : type\nx : a\nobserve : ((a -o a) -o a) -> type\n"
                      "unused : observe (f => f x)\n%synth first : a\n%synth second : a\n")
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag, reject=True)

    # Even unused declarations must meet the event fragment's visibility rules.
    for tool in (no, check):
        run(tool, "--events", dag, source, reject=True)

    # The first choice determines whether the second goal can use py.
    assumptions = "a : type\nx : a\ny : a\np : a -> type\npy : p y\n"
    dependent = assumptions + "%synth first : a\n%synth second : p first\n"
    source.write_text(dependent)
    chosen = run(no, "--proof-graph", source)
    verify(dependent, chosen)
    assert "const y " in chosen and "def first " in chosen
    verify(dependent.replace("%synth second", "unused : p py\n%synth second"), chosen, reject=True)
    verify(dependent.replace("%synth second", "early : p second\n%synth second"), chosen, reject=True)

    # Swap the final dependency to a different checked inhabitant.
    # The new references and bind rows still match the new source.
    two = assumptions + "%synth first : a\n%synth twin : a\n"
    different = two + "%synth last : p twin\n"
    graph = bindings(different, "first = x\ntwin = y\nlast = py\n")
    ids = roots(graph)
    twin = "def twin " + " ".join(ids["twin"])
    first = "def first " + " ".join(ids["first"])
    assert ids["first"][1] != ids["twin"][1]
    verify(different.replace("p twin", "p first"), change(graph, twin, first), reject=True)

    # One earlier result is itself an earlier binding. Replacing it
    # preserves the declarations and the types of every prior result,
    # but py no longer has the required type at the final root.
    chained = two + "%synth copy : a\n%synth last : p copy\n"
    graph = bindings(chained, "first = x\ntwin = y\ncopy = twin\nlast = py\n")
    ids = roots(graph)
    verify(chained, change(graph, "def twin " + " ".join(ids["twin"]),
                           "def first " + " ".join(ids["first"])), reject=True)

    # Conversion can reduce checked functions under a product, or in
    # the expected type of an operand inside a lambda.
    functions = assumptions + "%synth f : a -o a\n%synth g : a -o a\n"
    answers = "f = i => i\ng = i => f i\n"
    bindings(functions + "copy : 0 i : a. p i -o p i\n"
             "%synth last : 0 i : a. p (g i) -o p i\n", answers + "last = copy\n")
    bindings(functions + "%synth h : a -o a\n%synth k : a -o a\n"
             "take : (0 i : a. p (k i) -o p i) -o a\n%synth last : a\n",
             answers + "h = i => g i\nk = i => h i\nlast = take (i t => t)\n")

    # Two bindings can reuse syntax addresses. A later def must still
    # name the exact earlier binding and cannot become opaque.
    shared = two + "%synth last : a\n"
    graph = bindings(shared, "first = x\ntwin = x\nlast = first\n")
    ids = roots(graph)
    assert ids["first"] == ids["twin"]
    ty, body = ids["first"]
    definition = f"def first {ty} {body}"
    for old, new in ((f"bind twin {ty} {body}", ""), (definition, f"const first {ty}"),
                     (definition, f"def first {ty} {ty}")):
        verify(shared, change(graph, old, new), reject=True)
    x = next(line for line in graph.splitlines() if line.startswith("const x "))
    verify(shared, change(graph, x, x.replace("const x ", "const twin ")), reject=True)

    # Reduction under binders and an intervening opaque declaration.
    bindings(assumptions + "%synth f : a -o a\n%synth g : 0 i : a. p (f i) -o p i\n",
             "f = x => x\ng = i t => t\n")
    bindings(assumptions + "%synth first : a\nz : p first\n%synth second : p y\n",
             "first = y\nsecond = z\n")
    # Both goals share a lambda returning x. Make only the second
    # argument linear. The graph stays canonical but now drops a live b.
    grade = assumptions + "b : type\n%synth first : a -> a\n%synth second : b -> a\n"
    graph = bindings(grade, "first = u => x\nsecond = v => x\n")
    ids = roots(graph)
    assert ids["first"][1] == ids["second"][1]
    nodes = [line for line in graph.splitlines()[1:] if not line.startswith("bind ")]
    arrow = nodes[int(ids["second"][0])]
    changed = change(graph, arrow, arrow.replace("arrow w ", "arrow 1 "))
    assert "linear usage" in verify(grade.replace("b -> a", "b -o a"), changed, reject=True)

    # Both search paths must retain widening, including after an
    # application. The assumed eliminator keeps the claim relative.
    for given in ("nat", "(a -o nat) -o a"):
        text = elimination("int", given)
        source.write_text(text)
        for options in ((), ("--bits", "-")):
            graph = run(no, "--proof-graph", *options, source)
            verify(text, graph)
            run(lean, "--verify-closed", source, dag, reject=True)
            assert "\nconst of_nat " in graph

    # On a real choice, only one address needs a conversion.
    text = """idx : type
token : idx -> type
result : idx -> type
small : nat
large : int
elim : {0 n : idx} -> token n -o (0 p : idx -> type) -> int -o p n
%synth use : (0 n : idx) -> token n -o result n
"""
    source.write_text(text)
    widened = set()
    for bit in ("0", "1"):
        graph = run(no, "--bits", bit, "--proof-graph", source)
        verify(text, graph)
        widened.add("\nconst of_nat " in graph)
    assert widened == {False, True}

    # A shorter caller may leave an arrow in the result. Retain each
    # graph, even when two callers agree after eta expansion.
    def addressed(text, depth, expected, *, cutoff=False, open_scalar=False):
        flags = () if depth is None else ("--synth-depth", str(depth))
        rows = run(no, *flags, "--bit-depth", "8", source).splitlines()
        # Whole-walk incompleteness has no address. Check it separately
        # from an individual suspended path at the depth boundary.
        assert (rows[-1] == "unresolved") == open_scalar
        if open_scalar:
            rows.pop()
        graphs = []
        unresolved = False
        for line in rows:
            address, caller = line.split()[0], line.partition(") ")[2]
            assert caller, line
            args = (*flags, "--range", "--bits", address)
            assert run(no, *args, source).strip() == line
            if caller == "unresolved":
                unresolved = True
                for flag in ("--proof", "--proof-graph"):
                    assert run(no, *args, flag, source, reject=True).strip().endswith(" " + line)
                continue
            graph = run(no, *args, "--proof-graph", source)
            term.write_text(caller)
            assert run(check, "--compile-proof", term, source) == graph
            term.unlink()
            verify(text, graph)
            graphs.append(graph)
        assert unresolved == cutoff
        assert set(graphs) == expected and len(graphs) == len(expected)

    # Widening needs the first application. The unchanged void domain
    # also permits the bare constant. Depth zero cannot permute the pair.
    for need, given in (("int", "nat"), ("void", "void")):
        text = (f"a : type\nb : type\npost : {need} -o a -o a -o b\n"
                f"%synth use : {given} -o a -o a -o b\n")
        full = {compile_graph(text, "v x y => post v " + order) for order in ("x y", "y x")}
        short = {compile_graph(text, body) for body in ("v => post v", "v x => post v x")}
        if need == "void":
            short.add(compile_graph(text, "post"))
        assert len(full) == 2 and full.isdisjoint(short)
        assert run(no, "--synth-depth", "0", "--proof-graph", source) in short
        # A scalar operand can still consume v exactly once in other
        # ways. Arithmetic lies outside the relative graph fragment.
        if need == "int":
            term.write_text("use = v x y => post (add v 129) x y\n")
            arithmetic = run(check, "--compile-proof", term, source)
            term.unlink()
            dag.write_text(arithmetic)
            run(check, "--verify-proof", dag, source)
            assert arithmetic not in short | full
        addressed(text, 0, short, cutoff=True, open_scalar=need == "int")
        addressed(text, 1, short | full, open_scalar=need == "int")
        shallow = ("--synth-depth", "1")
        assert "budget" in run(no, "--steps", "64", "--proof-graph", source, reject=True)
        assert "budget_exhausted" in run(no, *shallow, "--steps", "1", "--bits", "-", source)
        assert "need_bit" in run(no, *shallow, "--bits", "-", source)
        assert "depth_exhausted" in run(no, *shallow, "--bit-depth", "0", source)
        for flags in ((), shallow, (*shallow, "--bit-depth", "8")):
            assert run(no, *flags, "--proof-graph", source) in short | full

    # Ordinary and addressed search share the same nested-operand bound.
    text = ("a : type\nb : type\nc : type\nreceipt : type\n"
            "inner : a -o b\nouter : b -o c\npost : c -o a -o a -o receipt\n"
            "%synth use : a -o a -o a -o receipt\n")
    expected = {compile_graph(text, f"x y z => post (outer (inner {a})) {b} {c}")
                for a, b, c in permutations("xyz")}
    assert len(expected) == 6
    assert "unresolved" in run(no, "--synth-depth", "1", "--proof-graph", source, reject=True)
    assert "unresolved" in run(no, "--synth-depth", "1", "--bits", "-", source)
    assert "need_bit" in run(no, "--synth-depth", "2", "--bits", "-", source)
    assert run(no, "--synth-depth", "2", "--proof-graph", source) in expected
    addressed(text, 2, expected)
    assert run(no, "--synth-depth", "3", "--bit-depth", "8", "--proof-graph", source) in expected

    # The erased operands can read x before and after its live use,
    # even under another lambda. Neither read discharges x on its own.
    text = ("a : type\nb : type\nc : type\nf : a -o c\n"
            "take : (0 before : c, 1 live : a, 0 after : a -o c) -> b\n"
            "%synth use : a -o b\n")
    captured = compile_graph(text, "x => take (f x) x (y => f x)")
    expected = {captured, compile_graph(text, "x => take (f x) x f"),
                compile_graph(text, "x => take (f x) x (y => f y)")}
    assert len(expected) == 3
    addressed(text, 1, expected)
    assert "invalid linear usage" in verify(text.replace("1 live", "0 live"),
                                             captured.replace("pi 1 ", "pi 0 "), reject=True)

    # A single integer argument can consume both functions as well
    # as the natural input when a declared conversion wraps the call.
    text = ("a : type\nb : type\nup : nat -o int\npost : a -o int -o a -o b\n"
            "%synth use : a -o a -o (nat -o nat) -o (nat -o nat) -o nat -o b\n")
    source.write_text(text)
    verify(text, run(no, "--proof-graph", source))

    # Picking a rare input to make a box starves a later premise.
    # Reserve all rare inputs for the final premises.
    n = 4
    scarce = ("key : type\nticket : key -> type\nreceipt : key -> type\n"
              "plain : type\nrare : type\nbox : type\n"
              "wrap : rare -o box\npack : plain -o box\n"
              "post : {0 k : key} -> ticket k -o " + "box -o " * n + "rare -o " * n + "receipt k\n"
              "%synth use : (0 k : key) -> ticket k -o " + "plain -o " * n + "rare -o " * n + "receipt k\n")

    # Both heads have enough positions in total. transport can use
    # only a beta, so the first head leaves one alpha without a place.
    n = 6
    alpha, beta = "alpha -o " * n, "beta -o " * n
    header = ("key : type\nstamp : key -> type\ndone : key -> type\n"
                "alpha : type\nbeta : type\nwrapped : type\ntransport : beta -o wrapped\n"
                "short : {0 k : key} -> stamp k -o " + "alpha -o " * (n - 1) + beta + "wrapped -o done k\n"
                "post : {0 k : key} -> stamp k -o " + alpha + beta + "done k\n"
                "%synth use : (0 k : key) -> stamp k -o ")
    # The expected product can accept post with its key still
    # implicit. After binding the key, zero, one or two ordinary
    # arguments fit the short application bound at depth zero.
    unchanged = header + alpha + beta + "done k\n"
    prefixes = {compile_graph(unchanged, body) for body in
                ("post", "k => post {k}", "k t => post {k} t", "k t x => post {k} t x")}
    assert len(prefixes) == 4
    assert run(no, "--synth-depth", "0", "--proof-graph", source) in prefixes
    addressed(unchanged, 0, prefixes, cutoff=True)
    # Move one alpha after the betas to force a permutation.
    shortage = header + "alpha -o " * (n - 1) + beta + "alpha -o done k\n"

    # Each successful operand here consumes a function and an amount.
    # subtotal has space for only four of the five pairs.
    n = 5
    ledger = ("ledger : type\nsubtotal : " + "int -o " * (n - 1) + "ledger\n"
              "post : " + "int -o " * n + "ledger\n"
              "%synth use : " + "(nat -o nat) -o " * n + "nat -o " * n + "ledger\n")
    for text in (scarce, shortage, ledger):
        source.write_text(text)
        assert "unresolved" in run(no, "--synth-depth", "0", "--proof-graph", source, reject=True)
        for flags in ((), ("--synth-depth", "1")):
            graph = run(no, *flags, "--proof-graph", source)
            verify(text, graph)
            term.write_text(run(no, *flags, "--proof", source))
            assert run(check, "--compile-proof", term, source) == graph
            term.unlink()

    # The short caller passes y directly. Deeper search can also
    # instantiate y at the Church encoding of void before passing it.
    caller = "n x y => elim x (i => result i) y"
    text = elimination("void", "void")
    graph = compile_graph(text, caller)
    expanded = compile_graph(text, "n x y => elim x (i => result i) (y (0 r : type. r))")
    assert graph != expanded
    for candidate in (graph, expanded):
        assert "\ndef void " in candidate
        dag.write_text(candidate)
        run(lean, "--verify-closed", source, dag, reject=True)
    assert run(no, "--synth-depth", "0", "--bits", "-", "--proof-graph", source) == graph
    assert "need_bit" in run(no, "--bits", "-", "--proof-graph", source, reject=True)
    assert run(no, "--proof-graph", source) in (graph, expanded)
    addressed(text, None, {graph, expanded})

    # Void must carry its canonical body. Test an otherwise valid
    # graph for an opaque sort and a body with the wrong grade.
    opaque = "nothing : type\n" + elimination("nothing", "nothing")
    assumed = compile_graph(opaque, caller)
    verify(text, assumed.replace("const nothing ", "const void "), reject=True)
    _, _, _, body = next(line.split() for line in graph.splitlines() if line.startswith("def void "))
    rows = graph.splitlines()
    rows[1 + int(body)] = rows[1 + int(body)].replace("pi 0 ", "pi 1 ")
    verify(text, "\n".join(rows) + "\n", reject=True)

    # Each result of type void can itself take a type argument. The
    # last step still needs a type, even when the head is shared.
    text = "a : type\nimpossible : void\n%synth use : a\n"
    compile_graph(text, "impossible a")
    graph = compile_graph(text, "impossible void void a")
    rows = graph.splitlines()
    caller = 1 + int(rows[-1].split()[-1])
    _, fn, _ = rows[caller].split()
    rows[caller] = f"app {fn} {fn}"
    verify(text, "\n".join(rows) + "\n", reject=True)

    # The next product appears after an ordinary argument, a type
    # substitution, or a motive applied to its declared argument.
    compile_graph("a : type\ndeny : a -o void\n%synth use : a -o a\n", "x => deny x a")
    compile_graph("a : type\nall : (0 t : type) -> t\n%synth use : a\n", "all void a")
    compile_graph("a : type\nseed : a\nchoose : (0 p : a -> type) -> p seed\n%synth use : a\n",
                  "choose (x => void) a")

    # Substituting both lambdas exposes another application,
    # (x => void) seed, before the final type argument can be checked.
    compile_graph("a : type\nseed : a\n"
                  "run : (0 k : (0 p : a -> type) -> type) -> (0 m : a -> type) -> k m\n"
                  "%synth use : a\n", "run (p => p seed) (x => void) a")

    # A nested call exposes the result only after both hidden
    # arguments have been substituted. The outer type stays in scope.
    text = ("relay : {0 t : type} -> {1 x : t} -> t\n"
            "%synth use : (0 u : type) -> void -o u\n")
    graph = compile_graph(text, "u v => relay {void} {relay {void} {v} void} u")
    for q, binder in (("0", "{0 x"), ("w", "{x")):
        changed = text.replace("{1 x", binder)
        wrong = graph.replace("implicit 1 ", f"implicit {q} ")
        assert "invalid linear usage" in verify(changed, wrong, reject=True)

    # A concrete product can be supplied or inferred as an erased
    # type argument. The next operand uses its instantiated domain.
    compile_graph("a : type\nseed : a\np : (0 t : type) -> t\n%synth use : a\n", "p (a -o a) seed")
    compile_graph("p : (0 t : type) -> t\n%synth use : nat\n", "p ((0 x : type) -> x) (nat -o nat) 0")
    text = "hit : {0 x : type} -> x\n%synth use : (0 x : type) -> x\n"
    graph = compile_graph(text, "hit")
    verify(text.replace("{0 x : type}", "(0 x : type)"), graph, reject=True)
    verify(text.replace("(0 x : type)", "{0 x : type}"), graph, reject=True)

    # The argument captures u under x. Only the grade in this
    # argument changes, so the outer linear binder still requires x.
    text = "deny : void\n%synth use : (0 u : type) -> u -o u\n"
    graph = compile_graph(text, "u x => deny (u -o u) x")
    product = next(row for row in reversed(graph.splitlines()) if row.startswith("arrow "))
    for q in ("0", "w"):
        wrong = graph.replace(product, product.replace("arrow 1 ", f"arrow {q} "))
        assert "invalid linear usage" in verify(text, wrong, reject=True)

    # Even a discarded type must be small and well formed throughout.
    text = "drop : (0 t : type) -> nat\n%synth use : nat\n"
    graph = compile_graph(text, "drop (({0 x : type} -> x) -o nat)")
    verify(text, graph.replace("implicit 0 ", "implicit 1 "), reject=True)
    verify(text, graph.replace("implicit 0 ", "unknown 0 "), reject=True)
    rows = graph.splitlines()
    product = next(row for row in rows if row.startswith("arrow "))
    declaration = next(row for row in rows if row.startswith("pi "))
    _, _, sort, nat = declaration.split()
    kind = product.rsplit(" ", 1)[0] + " " + sort
    verify(text, graph.replace(product, kind), reject=True)
    # Erasure alone does not make a natural argument a type parameter.
    verify(text.replace("t : type", "t : nat"),
           graph.replace(declaration, f"pi 0 {nat} {nat}"), reject=True)

    # A nullary motive is just a type argument.
    compile_graph("answer : type\nchoose : (0 t : type) -> t\n%synth use : answer\n",
                  "choose answer")

    # The two-place motive permutes its arguments and captures q.
    # Capturing the next outer variable n instead changes the result.
    text = """idx : type
tag : type
key : idx -> tag -> type
out : tag -> idx -> idx -> type
take : {0 n : idx, 0 j : tag}. key n j -o (0 m : tag -> idx -> type) -> int -o m j n
%synth use : (0 q n : idx, 0 j : tag) -> key n j -o nat -o out j n q
"""
    graph = compile_graph(text, "q n j x y => take x (a b => out a b q) y")
    verify("extra : type\n" + text.replace("q", "outer"), graph)
    outer = max(int(line.split()[1]) for line in graph.splitlines() if line.startswith("var "))
    verify(text, graph.replace(f"var {outer}\n", f"var {outer-1}\n"), reject=True)
    verify(text.replace("key : idx", "key : tag"), graph, reject=True)
    verify(text.replace("%synth use", "%synth stale"), graph, reject=True)
    label = next(line for line in graph.splitlines() if line.startswith("const take "))
    for bad in (graph.replace(label, label + " constructor 0 1"),
                graph.replace(label, label + "\n" + label),
                graph.replace("bind ", "var 0\nbind "),
                graph.replace("implicit 0 ", "pi 0 ", 1)):
        verify(text, bad, reject=True)

    # Earlier declarations must be well formed even when unused.
    for extra in ("unused : key idx\n", "later : missing\nmissing : type\n", "idx : type\n"):
        verify(text.replace("%synth", extra + "%synth"), graph, reject=True)

    # A type alias is outside the restricted natural definitions,
    # even when the graph itself stays unchanged.
    source.write_text(text.replace("%synth", "alias : type = idx\n%synth"))
    dag.write_text(graph)
    run(check, "--verify-proof", dag, source)
    run(lean, "--verify-relative", source, dag, reject=True)

    # Source files may be literate. The graph is always raw bytes.
    source = source.with_suffix(".lno")
    bird = "Two indices\n\n" + "".join("> " + line for line in text.splitlines(True))
    verify(bird, graph)
    for file in (source, dag):
        original = file.read_bytes()
        for bad in (b"\xff" + original[1:], original.ljust(256 * 1024 + 1)):
            file.write_bytes(bad)
            run(lean, "--verify-relative", source, dag, reject=True)
        file.write_bytes(original)
    dag.write_text("".join("> " + line for line in graph.splitlines(True)))
    run(lean, "--verify-relative", source, dag, reject=True)
    source = source.with_suffix(".no")

    # Both unrestricted names are bound, including the literal w.
    grouped = "a : type\n%synth use : {w d : a} -> a\n"
    first = compile_graph(grouped, "w d => w")
    last = compile_graph(grouped, "w d => d")
    prefixed = grouped.replace("{w d : a} ->", "Π {w d : a}.")
    assert compile_graph(prefixed, "λ w d => w") == first
    assert first != last and first.count("\nimplicit w ") == 2
    verify(grouped.replace("{w d : a}", "{w : a} -> {d : a}"), first)

    # Linear arrows have one graph tag and one printed spelling.
    ascii_arrow = "a : type\n%synth use : a -o a\n"
    linear = compile_graph(ascii_arrow, "x => x")
    assert compile_graph(ascii_arrow.replace("-o", "⊸"), "x => x") == linear
    assert "\narrow 1 " in linear
    for arrow in ("-o", "⊸"):
        source.write_text(f"a : type\n%norm (a {arrow} a) : type\n")
        assert run(no, source).splitlines()[-1] == "ok %norm = (a ⊸ a)"

    # Conversion of products alone cannot license a changed binder tag.
    for ty in ("a -o a", "(1 x : a) -> a", "{1 x : a} -> a", "{x : a} -> a"):
        text = f"a : type\n%synth use : {ty}\n"
        graph = compile_graph(text, "x => x")
        tag = next(line.split()[0] for line in graph.splitlines()
                   if line.startswith(("arrow ", "pi ", "implicit ")))
        other = "pi" if tag == "arrow" else "arrow"
        verify(text, graph.replace(f"\n{tag} ", f"\n{other} "), reject=True)

    # Regrade both source and graph. The only error is how often x
    # occurs in the body, either twice or never.
    for head, result, body in (("join : a -o b -o a -o c\n", "c", "join x y x"),
                               ("", "b", "y")):
        text = "a : type\nb : type\nc : type\n" + head + f"%synth use : a -> b -o {result}\n"
        graph = compile_graph(text, "x y => " + body)
        verify(text.replace("a ->", "a -o"), graph.replace("arrow w ", "arrow 1 "), reject=True)

    # Widening must preserve the use of its operand.
    text = "%synth use : (1 x : nat) -> int\n"
    graph = compile_graph(text, "x => x")
    verify(text.replace("1 x", "0 x"), graph.replace("pi 1 ", "pi 0 "), reject=True)

    # Exchanging variables keeps both use counts and changes their sorts.
    text = "a : type\nb : type\ntake : a -o b -o b\n%synth use : a -o b -o b\n"
    graph = compile_graph(text, "x y => take x y")
    wrong = graph.replace("var 0", "var ?").replace("var 1", "var 0").replace("var ?", "var 1")
    verify(text, wrong, reject=True)

    # A certified absence is stronger than failure to compile an
    # application plan. Only source-only requests ask for this diagnosis.
    absent = "no inhabitant in the relative LF checker"
    search = ("--spine-values", "--spine-proof")

    def excluded(text):
        source.write_text(text)
        for cmd in search:
            assert absent in run(lean, cmd, source, reject=True)

    cycle = """a : type
b : type
f : a -o b
g : b -o a
deny : a -o void
"""
    goal = "%synth use : void\n"
    excluded(cycle + goal)
    excluded(cycle + "%synth use : b\n")
    seeded_text = cycle + "seed : b\n" + goal
    seeded = compile_graph(seeded_text, "deny (g seed)")
    words = run(lean, "--spine-values", source)
    assert words.startswith("$values ")
    term.write_text(run(lean, "--spine-proof", source))
    verify(seeded_text, run(check, "--compile-proof", term, source))

    # Supplying bad evidence must not retry a successful search.
    term.write_text("$values\n")
    run(lean, "--spine-proof", term, source, reject=True)
    dag.write_text("")
    run(lean, "--spine-values", dag, source, reject=True)
    # Nor may explicit requests invoke absence detection on failure.
    source.write_text(cycle + goal)
    dag.write_text(seeded)
    term.write_text(words)
    assert absent not in run(lean, "--spine-plan", source, reject=True)
    for cmd, evidence in zip(search, (dag, term), strict=True):
        assert absent not in run(lean, cmd, evidence, source, reject=True)

    # Even an erased argument must have an inhabitant. A goal binder
    # can supply one, including when the required family is indexed.
    blocked = "tag : type\ndeny : (0 x : tag) -> void\n"
    excluded(blocked + goal)
    compile_graph(blocked + "%synth use : (0 x : tag) -> void\n", "x => deny x")
    assert run(lean, "--spine-proof", source).startswith("use = ")
    indexed = "tag : type\np : tag -> type\ndeny : (0 x : tag) -> p x -o void\n"
    excluded(indexed + "%synth use : (0 x : tag) -> void\n")

    for empty in ("void", "(0 a : type) -> a"):
        target = f"%synth use : {empty}\n"
        excluded(target)
        compile_graph(f"assume : {empty}\n" + target, "assume")
        assert run(lean, "--spine-values", source).startswith("$values ")

    # The checker accepts witnesses outside the planner's fragment.
    # A local function can consume a value introduced by a later binder.
    # A repeated requirement can use the same global twice.
    def witnessed(text, body):
        compile_graph(text, body)
        for cmd in search:
            result = subprocess.run([lean, cmd, source], cwd=root, env={"PATH": ""},
                                    text=True, capture_output=True, timeout=15)
            if result.returncode == 0:
                assert result.stdout and not result.stderr, result
                if cmd == "--spine-proof":
                    term.write_text(result.stdout)
                    verify(text, run(check, "--compile-proof", term, source))
            else:
                assert result.returncode == 1 and not result.stdout, result
                assert "unsupported" in result.stderr and absent not in result.stderr, result

    local = "%synth use : (a -o void) -o void\n"
    excluded("a : type\n" + local)
    witnessed("a : type\nseed : a\n" + local, "f => f seed")
    witnessed("a : type\n%synth use : (a -o void) -o a -o void\n", "f x => f x")
    two = "a : type\nb : type\nboth : a -o a -o b\nfinish : b -o void\n"
    excluded(two + goal)
    witnessed(two + "seed : a\n" + goal, "finish (both seed seed)")
    witnessed("coin : nat\ninfer : nat -o (0 a : type. a)\n" + goal, "infer coin")
    witnessed("%synth use : nat\n", "0")

    # The old catalog cannot supply a binary call as an operand.
    # Both occurrences of tag have independent choices, even though
    # they have the same type and may name the very same fact.
    ground = """tag : type
bundle : type
wrap : tag -o tag
pair : tag -o tag -o bundle
swap : {0 x : tag} -> {y : tag} -> bundle
finish : bundle -o void
low : tag
high : tag
%synth use : void
"""
    source.write_text(ground)
    plan = root / "ground.plan"
    plan.write_text(run(lean, "--spine-plan", source))
    callers = {}
    for head in ("pair", "swap"):
        for left in ("low", "high"):
            for right in ("low", "high"):
                # The second head has erased and unrestricted implicit
                # operands. Readback must restore both pairs of braces.
                args = f"{left} {right}" if head == "pair" else f"{{{left}}} {{{right}}}"
                graph = compile_graph(ground, f"finish ({head} {args})")
                row = run(lean, "--spine-values", dag, source)
                assert row not in callers
                callers[row] = graph
                term.write_text(row)
                run(lean, "--link-spine", source, plan, term, dag)
                term.write_text(run(lean, "--spine-proof", term, source))
                assert run(check, "--compile-proof", term, source) == graph
    first = run(lean, "--spine-values", source)
    assert callers[first] == compile_graph(ground, "finish (pair low low)")
    term.write_text(run(lean, "--spine-proof", source))
    assert run(check, "--compile-proof", term, source) == callers[first]
    compile_graph(ground, "finish (pair low high)")
    term.write_text(first)
    run(lean, "--link-spine", source, plan, term, dag, reject=True)

    # The extra wrap is valid LF, but exceeds the least derivation
    # height. The writer must not substitute the default caller.
    compile_graph(ground, "finish (pair (wrap low) high)")
    run(lean, "--spine-values", dag, source, reject=True)
    term.write_text("$values\n")
    run(lean, "--spine-proof", term, source, reject=True)

    # The repeated name fits once in the graph. Printing all 64
    # occurrences would exceed the 256 KiB limit, even though the
    # default caller for the same plan is short enough to print.
    long_name = "s" * 4096
    wide = ("a : type\nb : type\nshort : a\n" + long_name + " : a\n"
            "combine : " + "a -o " * 64 + "b\nfinish : b -o void\n" + goal)
    compile_graph(wide, "finish (combine" + (" " + long_name) * 64 + ")")
    plan.write_text(run(lean, "--spine-plan", source))
    term.write_text(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, term, dag)
    assert run(lean, "--spine-proof", source)
    assert "cannot be displayed" in run(lean, "--spine-proof", term, source, reject=True)

    # All links exist, but no caller within the depth limit reaches
    # the final family. Resource refusal cannot certify absence.
    tower = "t0 : type\nseed : t0\n"
    tower += "".join(f"t{i+1} : type\nf{i} : t{i} -o t{i+1}\n" for i in range(256))
    source.write_text(tower + "finish : t256 -o void\n" + goal)
    for cmd in search:
        assert absent not in run(lean, cmd, source, reject=True)

    # A supplied caller can fit the LF checker without fitting the
    # public search plan. A larger plan may admit it in the future.
    def bounded_call(text, body, *, height=None):
        expected = compile_graph(text, body)
        plan.write_text(run(lean, "--spine-plan", source))

        def attempt(*args):
            if height is None:
                return run(lean, *args, source)
            p = subprocess.run([lean, *args, source], cwd=root, env={"PATH": ""},
                               text=True, capture_output=True, timeout=15)
            if p.returncode == 0:
                assert p.stdout and not p.stderr, p
                return p.stdout
            assert p.returncode == 1 and p.stderr and not p.stdout, p
            return None

        supplied = attempt("--spine-values", dag)
        if supplied:
            term.write_text(supplied)
            run(lean, "--link-spine", source, plan, term, dag)
            term.write_text(run(lean, "--spine-proof", term, source))
            assert run(check, "--compile-proof", term, source) == expected

        solution = attempt("--spine-proof")
        if solution:
            term.write_text(solution)
            verify(text, run(check, "--compile-proof", term, source))
            term.write_text(run(lean, "--spine-values", source))
            run(lean, "--link-spine", source, plan, term, dag)
            assert run(lean, "--spine-values", dag, source) == term.read_text()
        else:
            assert not supplied
            for command in search:
                reason = run(lean, command, source, reject=True)
                mark = "no permitted relative LF application through height "
                assert mark in reason and absent not in reason, reason
                assert 0 < int(reason.split(mark)[1].split()[0]) < height

    # Ignoring the linear input would allow a constant seed. Using
    # the input requires travelling the entire chain instead.
    for length in (2, 6, 14):
        ladder = ["b : type", "c : type", "seed : b", "fork : b -o b -o b",
                  "stage : b -o c", "finish : c -o void"]
        previous = "b"
        for i in range(length):
            ladder.extend([f"t{i} : type", f"step{i} : t{i} -o {previous}"])
            previous = f"t{i}"
        ladder.append(f"%synth use : {previous} -o void")
        path = "x"
        for i in reversed(range(length)):
            path = f"(step{i} {path})"
        bounded_call("\n".join(ladder) + "\n", f"x => finish (stage {path})",
                     height=length + 3 if length == 14 else None)

    # The seed offers another way to build c, but using it alone
    # leaves x unconsumed. A valid caller can also use it in a fork.
    for seed in ("", "seed : c\n"):
        text = ("a : type\nb : type\nc : type\nprepare : a -o b\nleaf : b -o c\n"
                + seed + "fork : c -o c -o c\nfinish : c -o void\n%synth use : a -o void\n")
        bounded_call(text, "x => finish (leaf (prepare x))")
        if seed:
            term.write_text("use = x => finish seed\n")
            run(check, "--compile-proof", term, source, reject=True)

    # The same seven local functions fit in a balanced tree even if
    # the chain lies beyond the public chart's height.
    tree = ("a : type\nb : type\nseed : a\nback : b -o a\nfinish : b -o void\n"
            "%synth use : " + "(a -o a -o b) -o " * 7 + "void\n")
    outer = "f g h i j k m => finish "
    bounded_call(tree, outer + "(f (back (g (back (i seed seed)) (back (j seed seed)))) "
                 "(back (h (back (k seed seed)) (back (m seed seed)))))")
    chain = "m seed seed"
    for name in "kjihgf":
        chain = f"{name} (back ({chain})) seed"
    bounded_call(tree, outer + f"({chain})", height=15)

    # The same public plan checks the supplied order and a caller
    # selected from source. Each record must recover its exact graph.
    legacy = "a : type\nb : type\njoin : a -o a -o b\n%synth use : a -o a -o b\n"
    source.write_text(legacy)
    plan.write_text(run(lean, "--spine-plan", source))
    callers = {}
    for order in ("y x", "x y"):
        graph = compile_graph(legacy, "x y => join " + order)
        values = run(lean, "--spine-values", dag, source)
        assert values.startswith("$values ")
        term.write_text(values)
        run(lean, "--link-spine", source, plan, term, dag)
        term.write_text(run(lean, "--spine-proof", term, source))
        assert run(check, "--compile-proof", term, source) == graph
        callers[values] = graph
    assert len(callers) == 2
    solved = run(lean, "--spine-values", source)
    term.write_text(run(lean, "--spine-proof", source))
    assert run(check, "--compile-proof", term, source) == callers[solved]
    assert run(lean, "--spine-plan", source) == plan.read_text()

    # Invalid declarations and exhausted formation checks cannot certify absence.
    # Repeated applications stay inside the source size limit, while
    # checking all the substitutions exceeds the shared allowance.
    arity = 230
    large = "family : " + "nat -> " * arity + "type\n"
    large += "".join(f"d{i} : (0 x : nat) -> family" + " x" * arity + "\n" for i in range(62))
    ill_sorted = "a : type\nb : type\np : a -> type\nx : b\nbad : p x\n"
    for invalid in ("unknown : missing\n", ill_sorted, large):
        source.write_text(invalid + goal)
        if invalid == large:
            assert "work limit" in run(lean, "--verify-relative", source, dag, reject=True)
        for cmd in search:
            reason = run(lean, cmd, source, reject=True)
            assert "unsupported" in reason and absent not in reason, reason

print("Relative LF replay checked motives, visibility, nominal sorts and linear usage")
