"""Compare generated cases and trusted quotient lifts against actual LF graphs."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/eliminators.py NO NO_CHECK (without -O)")
tools = [Path(s).resolve() for s in sys.argv[1:]]
repo = Path(__file__).resolve().parents[1]
formal = repo / "formal"


def run(tool, *args, error=None):
    p = subprocess.run([tool, *args], cwd=root, text=True, timeout=10, capture_output=True)
    if error is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode == 2 and not p.stdout and p.stderr, (args, p)
        if isinstance(error, str):
            assert error in p.stderr, (args, p)
    return p.stdout


def products(family, arguments):
    case = family + "_case {nat}" + "".join(" {" + a + "}" for a in arguments)
    return f"hold <{case},<{family}_caseDep,{family}_ind>>"


def bundle(source, family, arguments):
    # Retain all three constants in one canonical dependency closure.
    # The erased observer infers their product type, including the handlers.
    src.write_text(source)
    run(tools[0], src)
    src.write_text(source + "\nhold : {0 a : type} -> pi (0 x : a). nat. %synth use : nat.")
    proof.write_text(f"use = {products(family, arguments)}.")
    data = run(tools[0], "--compile-proof", proof, src)
    assert data.startswith("NO-LF-1\n")
    assert run(tools[1], "--compile-proof", proof, src) == data
    proof.write_text(data)
    for tool in tools:
        run(tool, "--verify-proof", proof, src)
    graphs.append((family, data, True))
    return data


def reject(family, text):
    proof.write_text(text)
    for tool in tools:
        run(tool, "--verify-proof", proof, src, error=True)
    graphs.append((family, text, False))


def mutations(data, family):
    rows = [line.split() for line in data.splitlines()[1:]]
    find = lambda name: next(row for row in rows if row[0] in ("def", "const") and row[1] == name)
    node = lambda i: rows[int(i)]

    def change(row, i, value):
        old = row[i]
        assert old != value and value is not None, row
        row[i] = value
        text = "NO-LF-1\n" + "".join(" ".join(line) + "\n" for line in rows)
        row[i] = old
        reject(family, text)

    return find, node, change


def corrupt(data, family, ctor):
    find, node, change = mutations(data, family)
    ind = find(family + "_ind")
    change(ind, -1, "1")  # evaluator arity
    p = node(ind[2])
    change(p, 1, "w")     # motive exposed at runtime
    change(p, 2, find(family)[2])  # missing subject in the motive
    subj = p
    for _ in range(int(ind[-1])):
        subj = node(subj[3])
    change(subj, 1, "w")
    handlers = node(subj[3])
    change(handlers, 1, "1")
    change(handlers, 3, "0")  # return the sort itself
    # In the last arm, follow the constructor binders to the first IH.
    arm = node(node(handlers[2])[2])
    field = node(find(ctor)[2])
    while field[0] in ("implicit", "arrow", "pi"):
        field, arm = node(field[3]), node(arm[3])
    assert arm[0] == "arrow"
    change(arm, 1, "1" if arm[1] != "1" else "w")
    child = node(arm[2])
    assert child[0] == "app"
    change(child, 2, child[1])  # child replaced by the partial motive
    arg = node(child[1])
    change(arg, 2, child[2])   # index replaced by the child
    change(node(child[2]), 1, "500")  # de Bruijn escape


def compare(title, signature, lhs, body, equal, extra):
    declarations = f"{signature} lhs : test = {lhs}. rhs : test = {body}.\n"
    src.write_text(declarations + "%norm lhs : test. %norm rhs : test.")
    norms = [line for line in run(tools[0], src).splitlines() if line.startswith("ok %norm")]
    assert len(norms) == 2 and (norms[0] == norms[1]) == equal, norms
    claim = declarations + "observe : test -> type. good : observe lhs. "
    error = None if equal else "type mismatch"
    src.write_text(claim + "%check good : observe rhs.")
    run(tools[0], src, error=error)
    src.write_text(claim + "%synth use : observe rhs.")
    proof.write_text("use = good.")
    for tool in tools:
        run(tool, "--verify-proof", proof, src, error=error)
    # Keep declarations outside the redex in the graph as well.
    src.write_text(declarations + "hold : {0 a : type} -> pi (0 x : a). nat. "
                   "%synth use : test & (test & nat).")
    proof.write_text(f"use = <lhs,<rhs,{extra}>>.")
    return capture(title, equal)


def capture(title, equal):
    graph = run(tools[0], "--compile-proof", proof, src)
    assert graph == run(tools[1], "--compile-proof", proof, src)
    proof.write_text(graph)
    for tool in tools:
        run(tool, "--verify-proof", proof, src)
    graphs.append((title, graph, equal))
    return graph


def reduction(family, mode, signature, lhs, rhs, wrong, arguments=()):
    # Both reducts must type-check and replay as ordinary terms. Equality
    # of the two functions is a separate claim, tested in each evaluator.
    for body, equal in [(rhs, True), (wrong, False)]:
        compare(f"{family} {mode}", signature, lhs, body, equal, products(family, arguments))


def steps():
    one = """%data only : type where just : nat -o only. %end.
        test : type = nat -o (nat -o nat) -o nat."""
    reduction("only", "case", one, "x h => only_case {nat} (just x) h",
              "x h => h x", "x h => add (h x) 1")
    choices = """%data choice : type where red : choice. green : choice. blue : choice. %end.
        test : type = (nat & (nat & nat)) -o nat."""
    reduction("choice", "case", choices, "h => choice_case {nat} green h",
              "h => fst (snd h)", "h => snd (snd h)")
    src.write_text(choices + "bad : test = h => choice_ind (x => nat) green h.")
    run(tools[0], src, error="unavailable")
    twin = """%data twin : type where seed : twin. fork : twin -o twin -o twin. %end.
        test : type = twin -o twin -o nat."""
    reduction("twin", "caseDep", twin + " ops : nat & (twin -o twin -o nat).",
              "x y => twin_caseDep (z => nat) (fork x y) ops",
              "x y => snd ops x y", "x y => snd ops y x")
    def call(x):
        return f"(twin_ind (z => nat) {x} ops)"

    reduction("twin", "ind", twin + " ops : nat & (pi (0 x y : twin). nat -o nat -o nat).",
              "x y => twin_ind (z => nat) (fork x y) ops",
              f"x y => snd ops x y {call('x')} {call('y')}",
              f"x y => snd ops x y {call('y')} {call('x')}")
    forest = """%data forest : nat -> type where
          tip : forest 0.
          branch : pi (w n : nat) (0 ghost : forest n)
            (1 left : forest (add n 1)) (w m : nat) (w right : forest (add n m)). forest (add m n).
        %end.
        mark : pi (0 i : nat) (0 tree : forest i). type.
        alg : type = (mark 0 tip) & (pi (w n : nat) (0 g : forest n)
            (0 l : forest (add n 1)) (w m : nat) (0 r : forest (add n m))
            (0 ig : mark n g) (1 il : mark (add n 1) l) (w ir : mark (add n m) r).
            mark (add m n) (branch n g l m r)).
        ops : alg. other : alg.
        test : type = pi (w n : nat) (0 g : forest n)
            (1 l : forest (add n 1)) (w m : nat) (w r : forest (add n m)).
            mark (add m n) (branch n g l m r)."""
    lhs = "n g l m r => forest_ind mark (branch n g l m r) ops"
    rhs = """n g l m r => snd ops n g l m r
        (forest_ind mark g ops) (forest_ind mark l ops) (forest_ind mark r ops)"""
    reduction("forest", "ind", forest, lhs, rhs, rhs.replace("r ops)", "r other)"), ["0"])
    # Supplying the parent's indices on a recursive call is ill typed.
    src.write_text(forest + " rhs : test = " +
                   rhs.replace("mark r ops", "mark {add m n} r ops") + ".")
    run(tools[0], src, error="type mismatch")


def open_indices():
    # Arithmetic can compute inside an open index. The enclosing
    # variables and the recursive child's own index must stay intact.
    data = """%data path : nat -> type where
        here : path 0.
        more : pi (w n : nat) (1 p : path n). path (add n (mul 2 3)).
    %end.
    mark : pi (0 i : nat) (0 v : path i). type."""
    goal = "test : type = pi (w k : nat) (1 x : path k). "
    index = "{add k (add 1 5)}"
    subject = "(more k x)"
    prefix = "k x => path_"
    direct = "k x => snd ops k x"
    for mode, result, arm, motive, extra in [
        ("case", "nat", "nat & (pi (w n : nat) (1 p : path n). nat)", "{nat}", ""),
        ("caseDep", "mark (add k 6) (more k x)",
         "mark 0 here & (pi (w n : nat) (1 p : path n). mark (add n 6) (more n p))",
         "mark", ""),
        ("ind", "mark (add k 6) (more k x)",
         "mark 0 here & (pi (w n : nat) (0 p : path n) (1 h : mark n p). mark (add n 6) (more n p))",
         "mark", " (path_ind mark x ops)"),
    ]:
        src_text = f"{data} alg : type = {arm}. ops : alg. other : alg. {goal}{result}."
        redex = f"{prefix}{mode} {motive} {index} {subject} ops"
        title = f"path {mode}"
        products_seen = products("path", ["0"])
        graph = compare(title, src_text, redex, direct + extra, True, products_seen)
        # Change just the written index. The selected branch and every
        # operand still match, so the graph comparison must check the key.
        find, node, change = mutations(graph, title)
        call = node(find("lhs")[3])
        while call[0] == "lam":
            call = node(call[1])
        indexed = node(node(call[1])[1])
        constant = node(indexed[2])
        while constant[0] == "app":
            constant = node(constant[2])
        assert constant[0] == "num"
        change(constant, 1, str(int(constant[1]) + 1))
        # A different algebra also gives a well-typed result.
        compare(title, src_text, redex, (direct + extra).replace("ops", "other", 1),
                False, products_seen)
        # Ground computation is narrower than arithmetic identities.
        for different in ["{add k 7}", "{add 6 k}", "{add (add k 1) 5}"]:
            src.write_text(f"{src_text} bad : test = {redex.replace(index, different)}.")
            run(tools[0], src, error="type mismatch")


def quotients():
    # In the open case the map and representative are linear. Its
    # respect proof mentions the map in its type and is erased.
    signature = """%use foundation.
        rel : nat -> nat -> type.
        test : type = pi (1 f : nat -o nat)
          (0 h : pi (0 x y : nat). rel x y -o eq nat (f x) (f y)) (1 n : nat). nat."""
    lhs = "f h n => lift nat rel nat f h (classOf nat rel n)"
    rhs = "g k x => g x"
    wrong = "g k x => g (add x 1)"

    def check(prelude, redex, result, equal):
        return compare("quot lift", signature + prelude, redex, result, equal, "hold sound")

    graph = check("", lhs, rhs, True)
    find, node, change = mutations(graph, "quot lift")
    for name, position, grade in [("lift", 3, "w"), ("lift", 4, "1"), ("lift", 5, "0"),
                                  ("classOf", 2, "0"), ("sound", 4, "0")]:
        binder = node(find(name)[2])
        for _ in range(position):
            binder = node(binder[3])
        change(binder, 1, grade)
    change(find("lift"), -1, "class")
    change(find("classOf"), -1, "lift")
    change(find("eq"), 3, find("eq")[2])
    # Each installed role is unique and earlier than the checked
    # declaration, even when the duplicate is outside its dependencies.
    for role in ("classOf", "lift"):
        row = find(role)
        duplicate = f"const late {row[2]} {row[3]}\n"
        tagged = graph.replace("\nbind ", "\n" + duplicate + "bind ")
        reject("quot lift", tagged)
        reject("quot lift", tagged.replace(" ".join(row), " ".join(row[:3])))
    # The same map and representative still form the same output.
    # A wrong erased proof or an unavailable linear map invalidates it.
    call = node(find("lhs")[3])
    while call[0] == "lam":
        call = node(call[1])
    respects = node(call[1])
    change(respects, 2, node(respects[1])[2])  # f in place of h
    change(node(find("test")[3]), 1, "0")
    check("", lhs, wrong, False)

    # Checking an ordinary copy of the entire library confers no
    # reduction privilege, even with exactly the same names and types.
    ordinary = signature.replace("%use foundation.", (repo / "src/core/foundation.no").read_text())
    copied = compare("quot lift", ordinary, lhs, rhs, False, "hold sound")
    # On a forged graph identical products and both tags would fool
    # a standalone metadata check. Canonical source replay rejects it.
    tags = {"classOf": "class", "lift": "lift"}
    lines = copied.splitlines()
    for i, line in enumerate(lines):
        fields = line.split()
        if fields[0] == "const" and fields[1] in tags:
            lines[i] += " " + tags[fields[1]]
    proof.write_text("\n".join(lines) + "\n")
    for tool in tools:
        run(tool, "--verify-proof", proof, src, error=True)

    # An ordinary witness needs neither a soundness observer nor
    # a second declaration containing the proposed reduct.
    for kit, installed in [(signature, True), (ordinary, False)]:
        src.write_text(kit + f" lhs : test = {lhs}. %synth use : test.")
        proof.write_text("use = lhs.")
        graph = capture("quot step", installed)
        assert "const sound " not in graph

    # Retain both the real introduction and an identically typed
    # postulate before the declaration. Swap only their roles.
    prelude = """
        shadow : pi (0 a : type) (0 r : a -> a -> type). a -o quot a r.
        watch : pi (0 tag : nat -o quot nat rel). nat -o nat."""
    for box, tag in [("classOf", "shadow"), ("shadow", "classOf")]:
        arg = f"watch ({tag} nat rel) n"
        check(prelude, lhs.replace("classOf nat rel n", f"{box} nat rel ({arg})"),
              f"f h n => f ({arg})", box == "classOf")

    # The proof selects the imported declarations. Independent local
    # names also occur in the same dependency graph.
    (root / "Ready.no").write_text(signature + f" lhs : test = {lhs}. rhs : test = {rhs}.")
    src.write_text("""%import Ready. %use foundation.
        lhs : Ready::test = Ready::rhs. rhs : Ready::test = Ready::rhs.
        forget : pi (0 u v : Ready::test). nat.
        hold : {0 a : type} -> pi (0 x : a). nat = a h => forget lhs rhs.
        %synth use : Ready::test & (Ready::test & nat).""")
    proof.write_text("use = <Ready::lhs,<Ready::rhs,hold sound>>.")
    capture("quot lift", True)

    # Without a public foundation import, the same declaration IDs
    # are printed with the library's private qualification. Local
    # lookalikes must have no influence on this reduction.
    kit = (root / "Ready.no").read_text()
    (root / "Ready.no").write_text(kit + """
        hold : {0 a : type} -> pi (0 x : a). nat.
        obligation : nat = hold sound.""")
    src.write_text("""%import Ready.
        lift : nat. classOf : nat. quot : nat. eq : nat.
        %synth use : Ready::test & (Ready::test & nat).""")
    proof.write_text("use = <Ready::lhs,<Ready::rhs,Ready::obligation>>.")
    capture("quot lift", True)

    # Both lambdas close over earlier binders. First keep the map
    # neutral so we compare the literal immediate output.
    check("", "f h n => lift nat rel nat f (x y e => h x y e) (classOf nat rel n)", rhs, True)
    # The immediate application of an inline lambda loses the product
    # that was available at lift's fourth argument.
    src.write_text(signature + "%synth use : test.")
    proof.write_text("use = f h n => (i => f i) n.")
    for tool in tools:
        run(tool, "--verify-proof", proof, src, error="lambda requires an expected pi type")
    inline = "f h n => lift nat rel nat (i => f i) (x y e => h x y e) (classOf nat rel n)"
    for expected, equal in [(rhs, True), (wrong, False)]:
        compare("quot beta", signature, inline, expected, equal, "hold sound")
    # Under the inline binder, bias is two slots outside item.
    # The erased proof mentions bias too. Only mix's last argument
    # can discharge that capture when item is replaced by wrap value.
    scope = """%use foundation.
        alias : type = nat. rel : alias -> alias -> type.
        wrap : alias -o alias.
        mix : pi (0 ghost : alias) (1 left : alias) (1 right : nat). alias.
        transport : pi (0 bias x y : alias). rel x y -o
            eq alias (mix x x bias) (mix y y bias).
        test : type = pi (1 bias value : alias). alias."""
    lifted = """bias value => lift alias rel alias (item => mix item item bias)
        (x y p => transport bias x y p) (classOf alias rel (wrap value))"""
    output = "b v => mix (wrap v) (wrap v) b"
    swapped = "b v => mix b b (wrap v)"
    compare("quot beta", scope, lifted, swapped, False, "hold sound")
    graph = compare("quot beta", scope, lifted, output, True, "hold sound")
    find, node, change = mutations(graph, "quot beta")
    last = node(node(node(find("mix")[2])[3])[3])
    change(last, 1, "0")
    lost = scope.replace("(1 right", "(0 right")
    src.write_text(lost + f" lhs : test = {lifted}.")
    run(tools[0], src, error="inferred 0")

    # The map itself can be a partially applied linear function.
    mapped = """%use foundation.
        rel : nat -> nat -> type.
        wrap : (nat -o nat) -o nat -o nat.
        test : type = pi (1 f : nat -o nat)
          (0 h : pi (0 x y : nat). rel x y -o eq nat (wrap f x) (wrap f y)) (1 n : nat). nat."""
    compare("quot lift", mapped, "f h n => lift nat rel nat (wrap f) h (classOf nat rel n)",
            "g k x => wrap g x", True, "hold sound")
    # Only the installed class constructor reduces. The opaque function
    # has the same type as its transparent counterpart.
    seal = " box : nat -o quot nat rel"
    wrapped = lhs.replace("classOf nat rel", "wrap")
    alias = seal + " = classOf nat rel. wrap : nat -o quot nat rel = box."
    check(alias, wrapped, rhs, True)
    check(seal + ". wrap : nat -o quot nat rel = box.", wrapped, rhs, False)
    for value, amount in [("add n n", "many"), ("0", "0")]:
        bad = lhs.replace("rel n)", f"rel ({value}))")
        src.write_text(f"{signature} lhs : test = {bad}.")
        run(tools[0], src, error=f"inferred {amount}")
        # Both bodies typecheck with a reusable representative. Restore
        # linearity on the graph without altering the reduction equation.
        reusable = signature.replace("(1 n :", "(w n :")
        graph = compare("quot lift", reusable, bad, f"f h n => f ({value})", True, "hold sound")
        find, node, change = mutations(graph, "quot lift")
        bind_f = node(find("test")[3])
        bind_h = node(bind_f[3])
        change(node(bind_h[3]), 1, "1")

    # The erased class parameters can be convertible aliases. The
    # map's codomain here differs from the type of representatives.
    closed = """%use foundation. rel : nat -> nat -> type.
        domain : type = nat. link : domain -> domain -> type = rel.
        test : type = nat & nat. other : domain -> domain -> type.
        observeAt : pi (0 tag : domain -> domain -> type). nat -o test.
        observePair : nat -o test = observeAt other.
        maps : pi (0 x y : nat). rel x y -o eq test (observePair x) (observePair y)."""
    graph = compare("quot lift", closed, "lift nat rel test observePair maps (classOf domain link 77)",
                    "observePair 77", True, "hold sound")
    # An opaque relation with exactly the same kind no longer converts.
    find, node, change = mutations(graph, "quot lift")
    link = find("link")
    reject("quot lift", graph.replace(" ".join(link), f"const link {link[2]}"))
    # Redirect the alias to another earlier declaration of the same kind.
    rows = graph.splitlines()[1:]
    other = rows.index(" ".join(find("other")))
    assert other < rows.index(" ".join(link))
    change(link, 3, str(other))
    # Reflexivity on the first image has the right map and relation
    # but does not transport along a general generating edge.
    codomain = node(find("maps")[2])
    while codomain[0] in ("pi", "arrow"):
        codomain = node(codomain[3])
    change(codomain, 2, node(codomain[1])[2])

    # The erased and live inputs share syntax. A grade change can
    # duplicate or drop the binder while its beta result stays identical.
    shared = """%use foundation. test : type = nat. rel : nat -> nat -> type.
        op : pi (0 ghost : nat) (1 live : nat). nat.
        valid : pi (0 x y : nat). rel x y -o eq nat (op x x) (op y y)."""
    redex = "lift nat rel nat (i => op i i) (x y e => valid x y e) (classOf nat rel 3)"
    graph = compare("quot beta", shared, redex, "op 3 3", True, "hold sound")
    find, node, change = mutations(graph, "quot beta")
    ghost = node(find("op")[2])
    change(ghost, 1, "1")
    change(node(ghost[3]), 1, "0")
    # Replacing the second endpoint in the erased proof changes no live
    # term. Its body must still be checked against the actual map.
    applied = node(node(find("lhs")[3])[1])
    witness = node(applied[2])
    while witness[0] == "lam":
        witness = node(witness[1])
    endpoints = node(witness[1])
    change(endpoints, 2, node(endpoints[1])[2])
    for old, new, count in [("0 ghost", "1 ghost", "many"), ("1 live", "0 live", "0")]:
        src.write_text(shared.replace(old, new) + f" lhs : test = {redex}.")
        run(tools[0], src, error=f"inferred {count}")

    # The representative can itself require a product to check.
    higher = """%use foundation. test : type = nat. a : type = nat -o nat.
        rel : a -> a -> type. evalMap : a -o nat.
        maps : pi (0 x y : a). rel x y -o eq nat (evalMap x) (evalMap y)."""
    compare("quot lift", higher, "lift a rel nat evalMap maps (classOf a rel (x => x))",
            "evalMap (x => x)", True, "hold sound")


def declaration_order():
    # An earlier module can use exactly the same spelling as a fresh
    # family. Its transparent alias must continue to refer to the old id.
    (root / "Older.no").write_text("d : type. prior : type = not d.")
    bundle("%import Older. %data d : type where put : Older::prior -o d. %end.", "d", [])
    # Exposing extra products inside a field and reducing an open index
    # must not change the positions of recursive inputs.
    aliases = """
        box : type -> type = a => a -o a.
        id : nat -> nat = x => x.
        %data d : nat -> type where
          nil : d 0.
          push : pi (0 a : type) (w k : nat). box a -o d (id k) -o d (id (add k 1)).
        %end.
    """
    bundle(aliases, "d", ["0"])
    # The representative step changes an index under a binder. The
    # constructor must still expose exactly its original recursive child.
    classes = """%use foundation.
        rel : nat -> nat -> type.
        f : nat -o nat.
        h : pi (0 x y : nat). rel x y -o eq nat (f x) (f y).
        box : nat -o quot nat rel = classOf nat rel.
        %data d : nat -> type where
          leaf : d 0.
          next : pi (0 n : nat). d (lift nat rel nat f h (box n)) -o d n.
        %end."""
    bundle(classes, "d", ["0"])
    # The bound parameter a in the second field can be instantiated at d.
    # The resulting negative occurrence is outside the declaration check.
    generic = """%data d : type where
            pack : pi (0 a : type). (a -> nat) -o d.
          %end."""
    bundle(generic, "d", [])
    # Ordinary conversion can erase a forbidden occurrence or contract
    # double negation. Freshness cannot be a law of symmetric conversion.
    probes = [
        (classes, "pi (0 n : nat). d (f n) -o d n", "next"),
        (aliases, "pi (0 a : type) (w k : nat). (a -o a) -o d k -o d (add k 1)", "push"),
        (generic, "(d -> nat) -o d", "p => pack d p"),
        ("forget : type -> type = a => nat. %data d : type where c : d. %end.",
         "forget (not d)", "0"),
        ("%data d : type where c : d. %end.", "not (not d)", "c"),
        ("""%data flag : type where yes : flag. no : flag. %end.
            %data d : nat -> type where seed : d (flag_case {nat} yes <0,1>). %end.""",
         "d 0", "seed"),
        # An older induction step introduces the child index stored in
        # the earlier constructor's metadata, here under erased binders.
        ("""%data old : nat -> type where
              leaf : old 0.
              roll : pi (0 n : nat). old (add n 2) -o old n.
            %end.
            algebra : nat & (pi (0 n : nat) (0 x : old (add n 2)). nat -o nat).
            %data d : nat -> type where
              mk : pi (0 n : nat) (0 x : old (add n 2)).
                   d (old_ind (i tree => nat) (roll n x) algebra).
            %end.""",
         """pi (0 n : nat) (0 x : old (add n 2)).
            d (snd algebra n x (old_ind (i tree => nat) x algebra))""", "mk"),
    ]
    for declarations, goal, term in probes:
        src.write_text(f"{declarations} test : {goal} = {term}.")
        run(tools[0], src)
        src.write_text(f"{declarations} %synth test : {goal}.")
        proof.write_text(f"test = {term}.")
        graph = run(tools[0], "--compile-proof", proof, src)
        assert run(tools[1], "--compile-proof", proof, src) == graph
        proof.write_text(graph)
        for tool in tools:
            run(tool, "--verify-proof", proof, src)
    src.write_text("hidden : type = not d. %data d : type where put : hidden -o d. %end. "
                   "%synth test : nat.")
    proof.write_text("test = 0.")
    run(tools[0], src, error="unknown LF name d")
    for tool in tools:
        run(tool, "--verify-proof", proof, src, error="unknown LF name d")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src, proof = root / "input.no", root / "claim.proof"
    graphs = []
    stock = (repo / "examples/data.no").read_text()
    for name in ["bit", "expr"]:
        bundle(stock, name, [])
    vec = bundle(stock, "vec", ["0", "nat"])
    corrupt(vec, "vec", "cons")
    # A change to the shared field also changes every corresponding arm.
    # Signature equality alone would accept the negative occurrence.
    one = bundle("mask : type. %data one : type where single : (mask -o nat) -o one. %end.",
                 "one", [])
    lines = one.splitlines()[1:]
    mask, family = (lines.index(f"const {name} 0") for name in ["mask", "one"])
    field = next(line for line in lines if line.startswith(f"arrow 1 {mask} "))
    reject("one", one.replace(field, field.replace(f" {mask} ", f" {family} ")))
    reject("one", one.replace(lines[mask], "var 50"))
    reject("one", one.replace(lines[mask], f"def mask 0 {family}"))
    # Weakening under a product shifts a and leaves the local r in place.
    bundle("""%data cont : type -> type where
                step : pi (0 a : type). cont (pi (0 r : type). (a -o r) -o r) -o cont a.
              %end.""", "cont", ["nat"])
    # Indices depend on earlier indices. Child indices see unequal prefixes
    # of a mixed-grade telescope, including an unrelated transparent alias.
    branch = """pi (0 a : type) (w x : a) (w n : nat) (0 ghost : forest a x n)
              (1 left : forest a x (add n 1)) (w m : nat) (w seen : hop m)
              (w right : forest a x (add n m)). forest a x (add m n)"""
    tree = f"""
        hop : nat -> type = n => lt n 10.
        %data forest : pi (0 a : type). a -> nat -> type where
          tip : pi (0 a : type) (w x : a). forest a x 0.
          branch : {branch}.
        %end.
        grow : pi (0 a : type) (w x : a) (w n : nat). forest a x n -o forest a x n =
          a x n t => forest_ind (b y j r => forest b y j) t
            <tip, b y i z l j h r ghost left right => branch b y i ghost left j h right>.
        %norm (a x n ghost left m seen right =>
          grow a x (add m n) (branch a x n ghost left m seen right)) : {branch}.
    """
    forest = bundle(tree, "forest", ["nat", "0", "0"])
    corrupt(forest, "forest", "branch")
    # A direct recursive input is unavailable for the live argument.
    src.write_text(tree.replace("branch b y i ghost left", "branch b y i ghost l"))
    run(tools[0], src, error="erased variable")
    declaration_order()
    # The positivity pass must see an occurrence inferred in an implicit
    # position and one inside an index, in both source and replay.
    forbidden = [
        "tag : {0 a : type} -> a -> type. %data d : type where c : d. roll : tag c -o d. %end.",
        "%data d : type -> type where roll : d (not (d nat)) -o d nat. %end.",
        "%data d : type -> type where roll : d (d nat). %end.",
        "wrap : type -> type = x => x. %data d : type where roll : wrap d -o d. %end.",
        "forget : type -> type = a => nat. %data d : type where put : forget (not d) -o d. %end.",
        "%data d : type where put : (not (not d)) -o d. %end.",
        "drop : type -> nat = a => 0. %data d : nat -> type where put : d (drop (d 0)). %end.",
    ]
    for bad in forbidden:
        src.write_text(bad + " %synth use : nat.")
        proof.write_text("use = 0.")
        reason = "recursive occurrence must be a direct constructor field"
        run(tools[0], src, error=reason)
        for tool in tools:
            run(tool, "--verify-proof", proof, src, error=reason)
    signature_count = len(graphs)
    steps()
    open_indices()
    quotient_start = len(graphs)
    quotients()
    subprocess.run(["lake", "--wfail", "build", "LiftBeta"],
                   cwd=formal, check=True, stdout=subprocess.DEVNULL)
    cases = "".join(f"{name}\n{text}\n" for name, text, _ in graphs)
    results = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "EliminatorCases.lean"],
        cwd=formal, text=True, input=cases).splitlines()
    assert len(results) == len(graphs), results
    for result, (name, text, ok) in zip(results, graphs):
        assert result == ("accept" if ok else "reject"), (name, ok, result, text)
    signatures = results[:signature_count]
    print(f"Generated eliminators: {signatures.count('accept')} families, "
          f"{signatures.count('reject')} changed signatures, {len(forbidden)} positivity rejections, "
          f"{quotient_start - signature_count} reduction comparisons")
    print(f"Quotient eliminator: {len(graphs) - quotient_start} application and signature checks")
