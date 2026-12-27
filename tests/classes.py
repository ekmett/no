"""Anonymous class evidence checked against the verifier's source."""
from pathlib import Path
import subprocess
import sys
import tempfile

from lf_graph import inline_body

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/classes.py NO NO_CHECK (without -O)")
no, checker = (Path(arg).resolve() for arg in sys.argv[1:])


def run(text, *args, tool=no, reject=False):
    source.write_text(text)
    p = subprocess.run([tool, *args, source], cwd=root, text=True, capture_output=True,
                       env={"PATH": "/nonexistent", "HOME": str(root)}, timeout=15)
    assert p.returncode == (2 if reject else 0), (args, p.stdout[:120], p.stderr, text[-300:])
    if reject:
        assert not any(x in p.stderr for x in ("@class::", "@instance::", "$dictionary")), p.stderr
        assert p.stderr and not p.stdout, p
    return p.stdout


def compile_proof(text, term):
    proof.write_text(term)
    graph = run(text, "--compile-proof", proof, tool=checker)
    assert graph.startswith("NO-LF-1\n")
    for evidence in (term, graph):
        proof.write_text(evidence)
        for tool in (checker, no):
            assert run(text, "--verify-proof", proof, tool=tool).startswith("verified 1 ")
            assert run(text, "--compile-proof", proof, tool=tool) == graph
    return graph


def reject_proof(text, evidence):
    proof.write_text(evidence)
    for tool in (checker, no):
        for option in ("--verify-proof", "--compile-proof"):
            run(text, option, proof, tool=tool, reject=True)


def call_evidence(graph):
    """Read (class, dictionary node) in argument order for a single call."""
    rows = [line.split() for line in graph.splitlines()[1:]]
    _, _, _, head = rows[-1]
    evidence = []
    while rows[int(head)][0] == "app":
        _, head, arg = rows[int(head)]
        value = rows[int(arg)]
        if value[0] == "def" and value[1].startswith("@instance::"):
            _, owner, _ = rows[int(value[2])]
            evidence.append((rows[int(owner)][1], arg))
    return evidence[::-1]


signature = """%use foundation
%data color : type where
  red : color
  blue : color
flip : color -o color
flip x = case x of
  red => blue
  blue => red
%class action a where
  start : a
  step : a -o a
"""

instance = """%instance action color where
  step x = flip x
  start = red
"""

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, proof = root / "action.no", root / "proof"
    base = signature + instance
    methods = """tone : type = color
%check start : tone
%check step : color -o color
%check step start : color
advance : {0 a : type}, [action a]. a = a => step start
twice : [action A]. A ⊸ A
twice x = step (step x)
shadow : color -o color = start => start
%norm start : tone
%norm advance : color
%norm twice red : color
%norm shadow blue : color
"""
    report = run(base + methods)
    assert [line for line in report.splitlines() if line.startswith("ok %norm")] == [
        "ok %norm = red", "ok %norm = blue", "ok %norm = red", "ok %norm = blue"]
    assert "@class::" not in report and "@instance::" not in report

    # Generalization introduces the carrier. Writing it explicitly
    # adds one source parameter. The same implicit evidence travels
    # through both calls, regardless of the user's binder names.
    helpers = ("twice : [action A]. A ⊸ A\ntwice x = step (step x)",
               "twice : [action A]. A -o A = x => step (step x)",
               "twice : [action A]. A⊸A = λd => step (step d)",
               "twice : [action A]. A⊸A\ntwice A = step (step A)",
               "twice : Π{0 a : type}, [action a]. a -o a = a x => step (step x)",
               "twice : {0 a : type}, [action a]. a⊸a\ntwice a x = step (step x)")
    callers = set()
    for helper in helpers:
        problem = base + helper + "\n%synth call : color⊸color\n"
        graph = compile_proof(problem, "call = x => twice x")
        assert "\nimplicit w " in graph
        callers.add(graph)
    assert len(callers) == 1
    reject_proof(problem, "call = x => twice {color} {x} x")
    reject_proof(problem, "call = x => twice color x")
    for bad in ("bad : {0 a : type}. {d : action a} -> a = a d => start",
                "bad : {0 a : type, w d : action a}. a = a d => start",
                "bad : [action a]. a -o a = x => step x",
                "bad : [action A]. A -o A = d x => step x",
                "bad : {0 a : type}, [action a]. a -o a = a d x => step x",
                "bad : [action A]. A ⊸ A = x => start",
                "bad : [action A]. A ⊸ A = x => step d"):
        run(base + bad, reject=True)

    # Older binders stay in scope when evidence occurs after a
    # linear input. A constrained function can also be used partially.
    forwarded = base + helpers[0] + """
late : {0 a : type}, 1 x : a, [action a]. a
late a x = step x
partial : {0 a : type}, [action a]. a ⊸ a = a => twice {a}
%norm late {color} red : color
%norm partial red : color
"""
    assert run(forwarded).endswith("ok %norm = blue\nok %norm = red\n")
    problem = forwarded + "%synth result : color ⊸ color\n"
    assert compile_proof(problem, "result = partial") == compile_proof(problem, "result = partial {color}")

    # An ordinary consumer can take a partially applied function in
    # either order. The carrier remains explicit. For the late instance,
    # the checked term is the one obtained by writing the lambda.
    lifting = base + """before : 0 a : type, [action a], 1 x : a. a
before a x = step x
after : 0 a : type, 1 x : a, [action a]. a
after a x = step x
feed : 0 a : type, 1 f : (a ⊸ a), 1 x : a. a
feed a f x = f x
%norm feed color (before color) red : color
%norm feed color (after color) red : color
"""
    assert run(lifting).endswith("ok %norm = blue\nok %norm = blue\n")
    target = "0 a : type, [action a], 1 x : a. a"
    transfer = "use = a x => feed a (after a) x"
    typed = lifting + "%synth use : " + target + "\n"
    explicit = "use = a x => feed a (y => after a y) x"
    assert compile_proof(typed, transfer) == compile_proof(typed, explicit)
    reject_proof(lifting + "%synth use : 0 a : type. a ⊸ a\n", transfer)
    reject_proof(typed, "use = a x => after a x {a}")

    # A function passed to an unrestricted consumer cannot close over x.
    captured = base + """pairing : 1 x y : color, [action color]. color
feed : (color ⊸ color) -> color
%synth use : color ⊸ color
"""
    body = "use = x => feed (pairing x)"
    compile_proof(captured.replace(") -> color", ") ⊸ color"), body)
    reject_proof(captured, body)

    # A bracketed value is still a list. A bracketed constraint in
    # the telescope contributes no source parameter, including in a let.
    lists = "%use lists\n" + base + """items : [action A]. list A
items = [start, step start]
local : [action A]. A ⊸ A
local x =
  let once : A ⊸ A
      once y = step y
  in once (once x)
%check items : list color
%check [local red, start] : list color
%check [] : list color
"""
    run(lists)
    for bad in ("bad : action A => A ⊸ A", "bad : []. color", "bad : [color]. color",
                "bad : [action A,]. A", "bad : [d : action A]. A"):
        run(base + bad, reject=True)

    # Both start at red. An alias inherits the flip, while a wrapper can stay put.
    tone = base + "tone : type = color\n"
    run(tone + "%instance action tone where\n  start = red\n  step x = x\n", reject=True)
    wrapped = tone + """%data beacon : type where
  steady : color -o beacon
%instance action beacon where
  start = steady red
  step b = b
%norm <step start, step start> : tone & beacon
"""
    assert run(wrapped).endswith("ok %norm = <blue, (steady red)>\n")
    law = "%synth contrast : eq (tone & beacon) <step start, step start> <blue, steady red>\n"
    compile_proof(wrapped + law, "contrast = refl (tone & beacon) <blue, steady red>")

    # Matching can reduce a method call. Replay still checks the application
    # written in the source, including the choice of its argument.
    seen = base.replace("blue", "green") + "seen : color -> type\none : seen green\n"
    call = seen + "%query seen (step red)\n"
    answer = "seen (step {color} red)"
    assert run(call) == answer + "\n"
    term = run(call, "--proof")
    assert term == f"%check one : ({answer})\n"
    graph = compile_proof(call, term)
    assert run(call, "--proof-graph") == graph
    assert run(seen + "%query seen (step {color} red)", "--proof") == term
    assert compile_proof(call, "%check one : seen (step red)") == graph
    reject_proof(call, "%check one : seen green")
    reject_proof(call.replace("step x = flip x", "step x = x"), graph)
    reject_proof(call, "%check one : seen (step {color} {red} red)")
    assert run(seen + "%query seen (step start)") == "seen (step {color} (start {color}))\n"
    reverse = seen.replace("seen green", "seen (step red)") + "%query seen X"
    assert run(reverse) == answer + "\n"
    assert run(reverse, "--proof") == term
    assert "@instance::" not in run(reverse, "--anf")

    # Only the dictionary is anonymous. Keep the type and index
    # arguments in the answer, even when they surround the constraint.
    tagged = base + """key : {0 a : type}, [action a], {i : nat}. a ⊸ a
observe : color -> type
first : observe (key {color} {9} red)
%query observe (key {color} {9} red)
"""
    answer = "observe (key {color} {9} red)"
    assert run(tagged).strip() == answer
    graph = compile_proof(tagged, run(tagged, "--proof"))
    assert run(tagged, "--proof-graph") == graph
    reject_proof(tagged, "%check first : " + answer.replace("{9}", "{7}"))

    # Stop after the carrier and its evidence. The remaining implicit
    # parameter belongs to the function expected by the predicate.
    passed = base + """take : ({1 x : color}. color) -> type
foo : {0 a : type}, [action a], {1 x : a}. a
hit : take (foo {color})
%query take (foo {color})
"""
    assert run(passed).strip() == "take (foo {color})"
    graph = compile_proof(passed, run(passed, "--proof"))
    assert run(passed, "--proof-graph") == graph

    # A projection can apply the class-constrained constructor before
    # selecting evidence. Its dictionary stays implicit in both places.
    projected = base + """seen : {0 a : type}. a -> type
offers : {0 a : type}, [action a]. seen {a} start & color
%query seen {color} X
"""
    certificate = run(projected, "--proof")
    assert certificate == "%check (fst (offers {color})) : (seen {color} (start {color}))\n"
    compile_proof(projected, certificate)

    # Only the other argument grounds X. An isolated call provides no inverse.
    for row, goal in (("red green", "X (step X)"), ("green red", "(step X) X")):
        text = seen + f"both : color -> color -> type\nfound : both {row}\n%query both {goal}"
        compile_proof(text, run(text, "--proof"))
    open_call = seen + "%query seen (step _)"
    assert run(open_call) == "unresolved\n"
    run(open_call, "--proof", reject=True)
    run(call.replace(instance, ""), "--proof", reject=True)
    for args in ("{color} {red} red", "color X red", "{color} {X} red"):
        supplied = seen + f"%query seen (step {args})"
        run(supplied, reject=True)
        reject_proof(supplied, term)

    # No global instance is available. Both calls to f and the call to
    # step must reuse the given, while the linear input x is consumed just once.
    grouped = signature + """%synth transport : {0 a : type}, [action a],
  f : ({0 b : type}, [action b]. b ⊸ b), 1 x : a. a
"""
    split = signature + """%synth transport : {0 a : type}. [action a].
  f : ({0 b : type}. [action b]. b -o b), 1 x : a. a
"""
    transport = "transport = a f x => f (step (f x))"
    evidence = compile_proof(grouped, transport)
    assert compile_proof(split, transport) == evidence
    reject_proof(grouped.replace("f : (", "1 f : ("), evidence)

    # Equal method types do not identify different classes. Both local
    # dictionaries must be available when projecting the two branches.
    separate = base + """%class other a where
  initial : a
  next : a -o a
%instance other color where
  initial = blue
  next x = x
both : {0 a : type}, [action a, other a]. a & a = a => <start, initial>
%norm both : color & color
"""
    assert run(separate).endswith("ok %norm = <red, blue>\n")
    run(base + "bad = start", reject=True)
    run(base + "bad : action color", reject=True)
    run(base + "bad : color = start {color} {<blue, x => x>}", reject=True)
    run(base + "bad : {0 a : type}, [action a, action a]. a = a => start", reject=True)

    # Grouping preserves the left-to-right order of the dictionaries.
    # The body projects display first, but the caller supplies action first.
    palette = """%data color : type where
  red : color
  blue : color
%data text : type where
  warm : text
  cool : text
"""
    action = """%class action a where
  step : a ⊸ a
"""
    classes = action + """%class show a where
  display : a ⊸ text
"""
    helper = """next : {0 a : type}, [action a, show a]. a ⊸ text
next a x = display (step x)
"""
    steps = """%instance action color where
  step x = case x of
    red => blue
    blue => red
"""
    labels = """%instance show color where
  display x = case x of
    red => warm
    blue => cool
"""
    program = palette + classes + steps + labels + helper
    assert run(program + "%norm next red : text\n").endswith("ok %norm = cool\n")
    problem = program + "%synth result : text\n"
    term = "result = next red"
    graph = compile_proof(problem, term)
    assert [name for name, _ in call_evidence(graph)] == ["action", "show"]
    split = problem.replace("[action a, show a]", "[action a], [show a]")
    assert compile_proof(split, "result = next {color} red") == graph
    reversed_order = problem.replace("[action a, show a]", "[show a, action a]")
    reverse = compile_proof(reversed_order, term)
    assert [name for name, _ in call_evidence(reverse)] == ["show", "action"]
    reject_proof(reversed_order, graph)

    # Two independently bound carriers can coincide at a call. Both
    # evidence arguments then refer to the same concrete dictionary.
    same = palette + action + """both : {0 a b : type}, [action a, action b]. (a ⊸ a) & (b ⊸ b)
both a b = <step, step>
""" + steps + "%synth result : (color ⊸ color) & (color ⊸ color)\n"
    shared = compile_proof(same, "result = both")
    assert compile_proof(same, "result = both {color} {color}") == shared
    first, second = call_evidence(shared)
    assert first == second and first[0] == "action"

    # Both providers remain reachable via catalog. The caller still
    # needs each direct import, even when replaying the compiled graph.
    (root / "colors.no").write_text(palette)
    colors = "%import colors\n%open colors\n"
    (root / "ops.no").write_text(colors + classes + helper)
    header = colors + "%import ops\n%open ops\n"
    (root / "moves.no").write_text(header + steps)
    (root / "labels.no").write_text(header + labels)
    (root / "catalog.no").write_text("%import moves\n%import labels\n")
    imported = """%import catalog
%import colors
%import ops
%import moves
%import labels
%synth result : colors::text
"""
    term = "result = ops::next colors::red"
    graph = compile_proof(imported, term)
    for provider in ("moves", "labels"):
        missing = imported.replace(f"%import {provider}\n", "")
        reject_proof(missing, term)
        reject_proof(missing, graph)

    # The type of the obligation itself uses anonymous evidence.
    goal = "%synth observed : eq color (step start) blue\n"
    text = run(base + goal, "--proof")
    assert "@class::" not in text and "@instance::" not in text
    graph = compile_proof(base + goal, text)
    assert run(base + goal, "--proof-graph") == graph
    reordered = signature + "%instance action color where\n  start = red\n  step = y => flip y\n"
    assert compile_proof(reordered + goal, text) == graph
    reject_proof(base.replace("start = red", "start = blue") + goal, text)

    # Same result on every color, but a different checked method body.
    changed = base.replace("step x = flip x", "step x = flip (flip (flip x))")
    assert compile_proof(changed + goal, text) != graph
    reject_proof(changed + goal, graph)

    # Inlining a public definition is legitimate. Inlining the canonical
    # dictionary would name the private constructor at a use site.
    use = base + "via : color = start\n%synth result : color\n"
    alias = compile_proof(use, "result = via")
    direct = compile_proof(use, "result = start")
    assert inline_body(alias, "via") == direct
    dictionary, = (row.split()[1] for row in direct.splitlines() if row.startswith("def @instance::"))
    reject_proof(use, inline_body(direct, dictionary))
    reject_proof(use, f"result = start {{color}} {{{dictionary}}}")
    reject_proof(use.replace("start = red", "start = blue"), direct)

    # An explicit lambda may rely on the global instance at its own depth.
    compile_proof(base + "%synth apply : color -o color", "apply = x => step x")

    # The expected abstract carrier selects an implicit unrestricted
    # dictionary at its original level, even beneath a linear binder.
    make = "%class make a where\n  seed : a\n"
    given = "{0 a : type}, [make a]. "
    for ty, body in [
        (given + "a", "a => seed"),
        (given + "(a -o a) -o a", "a f => f seed"),
        ("{0 a b : type}, [make a, make b]. a & b", "a b => <seed, seed>"),
        ("{0 a : type}. ([make a]. a) & ([make a]. a)",
         "a => <seed, seed>"),
    ]:
        text = make + "%synth use : " + ty
        graph = compile_proof(text, "use = " + body)
        assert run(text, "--proof-graph") == graph
    text = make + "%synth use : " + given + "a"
    expected = compile_proof(text, "use = a => seed")
    # The method itself and its eta expansion are separate derivations.
    assert run(text, "--bits", "0", "--proof-graph") == compile_proof(text, "use = seed")
    assert run(text, "--bits", "1", "--proof-graph") == expected
    assert compile_proof(text, run(text, "--proof")) == expected
    reject_proof(text, "use = a d => seed")
    # Here the conclusion alone cannot determine the carrier. The
    # first operand can even need the carrier fixed by the second.
    inspect = "%class inspect a where\n  observe : a -o result\n"
    goal = "{0 a : type}, [inspect a]. a ⊸ result"
    text = "result : type\n" + inspect + "%synth use : " + goal
    # Compare whole graphs. An inferred short call and the same
    # specialized application must not occupy two successful leaves.
    def alternatives(text, terms, *flags, allow_cutoffs=False, open_scalar=False):
        expected = {compile_proof(text, "use = " + term) for term in terms}
        assert len(expected) == len(terms)
        if len(expected) > 1:
            assert "need_bit" in run(text, *flags, "--bits", "-")
        rows = run(text, *flags, "--bit-depth", "16" if allow_cutoffs else "8").splitlines()
        # The final status covers the whole search. A suspended
        # address still has an interval and must replay independently.
        if open_scalar:
            assert rows.pop() == "depth_exhausted"
            # Replay all class terms and a small set of literal peers,
            # crossing the seven-bit boundary as well as the supplied 129.
            sample = {"use = " + str(n) for n in (0, 127, 128, 129)}
            winner = run(text, *flags, "--proof").strip()
            if winner.removeprefix("use = ").isdigit():
                sample.add(winner)
            expected.update(compile_proof(text, term) for term in sample)
            assert len(expected) == len(terms) + len(sample)
        reached = []
        for row in rows:
            assert ") " in row, row
            term = row.partition(") ")[2]
            if open_scalar and term.removeprefix("use = ").isdigit() and term not in sample:
                continue
            args = (*flags, "--range", "--bits", row.split()[0])
            assert run(text, *args).strip() == row
            if row.endswith(" unresolved"):
                assert allow_cutoffs
                for flag in ("--proof", "--proof-graph"):
                    run(text, *args, flag, reject=True)
                continue
            graph = run(text, *args, "--proof-graph")
            assert graph == compile_proof(text, term)
            reached.append(graph)
        assert len(reached) == len(expected) and set(reached) == expected
        assert run(text, *flags, "--proof-graph") in expected

    alternatives(text, ["observe", "a => observe", "a x => observe x"])

    # The type argument and the lexical dictionary precede an alias
    # for a nested pair. Keep both injections of every projection.
    packed = """pack : type -> type = t => (t & t) & t
%class entry a where
  bundle : pack a
"""
    target = "{0 a : type}, [entry a]. a + a"
    nested = packed + f"%synth use : {target}\n"
    paths = ["snd bundle", "fst (fst bundle)", "snd (fst bundle)"]
    alternatives(nested, [f"a => {side} ({path})" for side in ("inl", "inr") for path in paths])
    required = "a => inr (snd (fst bundle))"
    alternatives(nested + f"valid : ({target}) -> type\nok : valid ({required})\nlater : valid use = ok\n",
                 [required])
    assert "budget_exhausted" in run(nested, "--steps", "1", "--bit-depth", "8")

    # Projection cannot supply a missing dictionary, choose a phantom
    # index, or skip an ordinary operand.
    for declarations in (packed, "bundle : {0 i : item}. item & item\n",
                         "bundle : item -o item & item\n"):
        unavailable = "item : type\n" + declarations + "%synth use : item\n"
        reject_proof(unavailable, "use = snd bundle")
        run(unavailable, "--proof", reject=True)

    # The witness of a dependent counter also sees inferred projections.
    prefix = "item : type\ntoken : type -> type\n"
    pair = "{0 t : type}. token t & token t"
    counter = (prefix + f"bundle : {pair}\np : token item -> type\n"
               "absent : not (p (snd bundle))\n%synth use : not ((0 x : token item) -> p x)\n")
    alternatives(counter, ["counter (snd bundle) absent"])

    # Both arms can share a linear source. Two arguments cannot.
    shared = prefix + f"%synth use : ({pair}) -o token item & token item\n"
    alternatives(shared, ["x => x"] + [f"x => <{a} x, {b} x>"
                 for a in ("fst", "snd") for b in ("fst", "snd")])
    consumed = (prefix + "out : type\njoin : token item -o token item -o out\n"
                f"%synth use : ({pair}) -o out\n")
    reject_proof(consumed, "use = x => join (fst x) (snd x)")
    run(consumed, "--proof", reject=True)

    # Automatic and explicit snd have the same graph. The eta
    # expansion is a separate checked caller.
    offer = """item : type
out : type
fn : type -> type = t => item & (t -o out)
%apply fn = snd
both : {0 t : type}. fn t
%synth use : item -o out
"""
    for decl in (offer, offer.replace("{0 t : type}. fn t", "fn item")):
        assert compile_proof(decl, "use = both") == compile_proof(decl, "use = snd both")
        alternatives(decl, ["both", "x => both x"])

    # The result alone cannot fix the hidden type. Discover the type
    # through the shared address but always let replay insert evidence.
    family = """lamp : type
switch : type
off : lamp
down : switch
result : type
%class state a where
  start : a -> nat
"""
    lamp = "%instance state lamp where\n  start x = 0\n"
    switch = "%instance state switch where\n  start x = 1\n"
    both = family + lamp + switch
    rule = "rule : {0 a : type}, [state a]. result\n%synth use : result\n"
    for suffix in ("", " (x => x)"):
        declaration = rule if not suffix else rule.replace("]. result", "]. (a -o a) -o result")
        requested = both + declaration
        wanted = "rule {switch}" + suffix
        alternatives(requested, ["rule {lamp}" + suffix, wanted])
        reject_proof(requested, "use = rule" + suffix)
        # A later check rejects one carrier and forces the other.
        constrained = requested + ("requires : result -> type\n"
                                   f"ok : requires ({wanted})\ncheck : requires use = ok\n")
        alternatives(constrained, [wanted])
        # A dictionary alone can complete the application. A census
        # must not count that successful path as unresolved.
        assert run(constrained + "p : nat -> type\nyes : p 4\n%query p _",
                   "--draw-answers").splitlines() == ["p 4"]
    alternatives(both + "relay : type = switch\n" + rule,
                 ["rule {lamp}", "rule {switch}", "rule {relay}"])
    # Even a unique instance cannot fill a missing handwritten type.
    reject_proof(family + lamp + rule, "use = rule")
    # A forced type precedes the carrier, so both braces are needed.
    indexed = (both + "out : type -> type\n"
               "make : {0 t a : type}, [state a]. out t\n%synth use : out result\n")
    alternatives(indexed, ["make {result} {lamp}", "make {result} {switch}"])

    # Each class has evidence, but the required carrier is shared.
    extra = "%class stop a where\n  last : a -> nat\n%instance stop switch where\n  last x = 0\n"
    common = extra + rule.replace("[state a]", "[state a, stop a]")
    assert run(both + common, "--bits", "-", "--proof") == "use = rule {switch}\n"
    for missing in (family + rule, family + lamp + common):
        run(missing, "--proof", reject=True)
        assert run(missing, "--bit-depth", "8") == "no_answer\n"

    # Local evidence is selected at its own binder level. Two givens
    # for the same carrier cannot supply a coherent implementation.
    local = family + rule.replace("use : result", "use : {0 a b : type}, [state a, state b]. result")
    alternatives(local, ["a b => rule {a}", "a b => rule {b}"])
    run(local.replace("state b]", "state a]"), "--proof", reject=True)

    deferred = """item : type
token : type -> type
v : token item
%class choice a where
  first : token a
%instance choice item where
  first = v
read : {0 a : type}. token a -o token a -o nat
%synth use : nat
"""
    # Either occurrence of v fixes the carrier. When both arguments are polymorphic,
    # search must supply item explicitly. Limit type choices to atoms
    # and check any cutoff for larger types without enumerating them.
    reject_proof(deferred, "use = read first first")
    # The four checked spines cannot exhaust a natural result.
    alternatives(deferred, ["read first v", "read v first", "read v v", "read {item} first first"],
                 "--synth-depth", "1", allow_cutoffs=True, open_scalar=True)

    # A witness can occur inside a later dependent premise.
    text = "%use foundation\n" + make + "%synth use : " + given + "refine a (y => eq a seed y)"
    assert run(text, "--proof-graph") == compile_proof(text, run(text, "--proof"))

    for ty in [
        "{0 a b : type}, [make a]. b",
        "{0 a : type}, [make a, make a]. a",
        "{0 a : type}. ([make a]. a) & a",
        "{0 a : type}. make a -> a",
        "[make color]. color",
    ]:
        run("color : type\n" + make + "%synth use : " + ty, "--proof", reject=True)

    # The implicit class must also resolve in backward plans whose
    # explicit arguments exceed the short-search frontier.
    triple = """%class triple a where
  op : a -o a -o a -o a
%synth use : {0 a : type}, [triple a]. a -o a -o a -o a
"""
    text = run(triple, "--proof")
    assert run(triple, "--proof-graph") == compile_proof(triple, text)
    run(triple.replace("[triple a]", "[triple a, triple a]"), "--proof", reject=True)

    # A failed equality premise cannot use a method at an abstract
    # predicate application. Neither declaration order should have to
    # explore those methods' recursive premises to discover that.
    path = """%use foundation
%data color : type where
  red : color
  green : color
  amber : color
%class action a where
  start : a
  step : a -o a
  jump : a -o a
%instance action color where
  start = red
  step x = case x of
    red => green
    green => green
    amber => red
  jump x = case x of
    red => red
    green => amber
    amber => red
%synth findAction : refine (color -o color) (f => eq color (f red) amber)
"""
    swapped = path.replace("  step : a -o a\n  jump : a -o a", "  jump : a -o a\n  step : a -o a")
    for problem in (path, swapped):
        term = run(problem, "--proof")
        assert run(problem, "--proof-graph") == compile_proof(problem, term)

    # The innermost call is a short application at the depth boundary.
    # Extending the cycle by one state needs one more backward step.
    deep = """%use foundation
%data state : type where
  a : state
  b : state
  c : state
  d : state
  e : state
%class move t where
  next : t -o t
%instance move state where
  next x = case x of
    a => b
    b => c
    c => d
    d => e
    e => a
%synth use : refine (state -o state) (f => eq state (f a) e)
"""
    longer = deep.replace("  e : state", "  e : state\n  sixth : state")
    longer = longer.replace("    e => a", "    e => sixth\n    sixth => a")
    longer = longer.replace("(f a) e", "(f a) sixth")
    for problem, steps in [(deep, 4), (longer, 5)]:
        body = "x"
        for _ in range(steps):
            body = f"next ({body})"
        expected = f"t k => k (x => {body}) (p h => h)"
        too_low = ("--synth-depth", str(steps - 1))
        run(problem, *too_low, "--proof", reject=True)
        run(problem, *too_low, "--bit-depth", "14", "--proof", reject=True)
        alternatives(problem, [expected], "--synth-depth", str(steps), allow_cutoffs=True)
        graph = compile_proof(problem, "use = " + expected)
        assert compile_proof(problem, run(problem, "--proof")) == graph
        assert run(problem, "--proof-graph", "--synth-depth", "5") == graph
        assert run(problem, "--bit-depth", "14", "--synth-depth", "5", "--proof-graph") == graph
        reject_proof(problem.replace("(f a) e", "(f a) d").replace("(f a) sixth", "(f a) e"), graph)
        run(problem, "--synth-depth", "5", "--verify-proof", proof, tool=checker, reject=True)

    # The first field fails the later equality. Retrying the pair must
    # restore the binders of the polymorphic witness, including its given.
    retry = """%use foundation
%data color : type where
  red : color
  blue : color
%class make a where
  wrong : a
  ok : a
%instance make color where
  wrong = blue
  ok = red
%synth use : refine ({0 a : type}, [make a]. a & a) (f => eq color (fst (f {color})) red)
"""
    proof_text = run(retry, "--proof")
    assert "ok" in proof_text and "@" not in proof_text
    assert run(retry, "--proof-graph") == compile_proof(retry, proof_text)
    reject_proof(retry.replace("ok = red", "ok = blue"), proof_text)

    # A class method stuck on a given remains a public projection.
    # Include an odd-sized tree, an additive field, and a singleton.
    (root / "effects.no").write_text("""%class action a where
  initial : a
  next : a -o a
  pair : a & a
%class sole a where
  set : a
both : {0 a : type}, [action a, sole a]. a & a
both a = <next initial, set>
""")
    reported = run("""%import effects
%norm (a => effects::both) : {0 a : type}, [effects::action a, effects::sole a]. a & a
%norm (a => fst effects::pair) : {0 a : type}, [effects::action a]. a
""")
    assert "<(effects::next effects::initial), effects::set>" in reported
    assert "fst effects::pair" in reported
    assert "@class::" not in reported and "@instance::" not in reported
    # A bound higher-order function can be applied to concrete evidence
    # even when the function itself stays neutral. Leave zero, one and
    # two ordinary arguments after the hidden dictionary.
    reported = run(base + """%norm (a => start) : {0 a : type}, [action a]. a
%norm (f => f) : ({0 a : type}, [action a]. a) -o color
%norm (f => f red) : ({0 a : type}, [action a]. a -o a) -o color
%norm (f => f red blue) : ({0 a : type}, [action a]. a -o a -o a) -o color
""")
    assert "=> start)" in reported
    assert "=> ((#0 color) red))" in reported
    assert "=> (((#0 color) red) blue))" in reported
    assert "@class::" not in reported and "@instance::" not in reported

    # The provider is imported directly. Its carrier is visible only
    # through the public alias, including in the reconstructed answer.
    (root / "contracts.no").write_text("%class tint a where\n  start : a\n")
    (root / "shades.no").write_text("hue : type\nshade : type\nred : hue\n")
    (root / "paint.no").write_text("""%import contracts
%import shades
%instance contracts::tint shades::hue where
  start = shades::red
""")
    (root / "palette.no").write_text("""%import paint
%import shades
color : type = shades::hue
red : color = shades::red
""")
    imports = "%import contracts\n%import palette\n%import paint\n"
    # Opening a declaration admits it to search. The provider need only
    # be imported directly, including through a visible carrier alias.
    synth = imports + "%open contracts\n%synth swatch : palette::color\n"
    suggestion = "swatch = contracts::start"
    swatch = compile_proof(synth, suggestion)
    for flags in [(), ("--bits", "0")]:
        assert run(synth, *flags, "--proof").strip() == suggestion
        assert run(synth, *flags, "--proof-graph") == swatch
    unopened = synth.replace("%open contracts\n", "")
    run(unopened, "--proof", reject=True)
    assert compile_proof(unopened, suggestion) == swatch
    hidden = synth.replace("%import paint\n", "")
    run(hidden, "--proof", reject=True)
    reject_proof(hidden, swatch)

    # Reach an instance directly through an imported alias. A hidden
    # nominal carrier also works when a visible operand can infer it.
    query = imports + "output : type\nrule : {0 a : type}, [contracts::tint a]. output\n%synth use : output\n"
    alternatives(query, ["rule {palette::color}"])
    run(query.replace("%import paint\n", ""), "--proof", reject=True)
    (root / "sample.no").write_text("%import shades\ninput : shades::hue = shades::red\n")
    private = query.replace("%import palette\n", "%import sample\n%open sample\n")
    run(private, "--proof", reject=True)
    alternatives(private.replace("]. output", "]. a -o output"), ["rule sample::input"])

    # The chosen argument enters the equality premise under new binders.
    (root / "steps.no").write_text("""%class action a where
  step : a -o a
twice : [action A]. A -o A = x => step (step x)
""")
    (root / "signal.no").write_text("""%data state : type where
  red : state
  green : state
  amber : state
""")
    header = "%import signal\n%open signal\n%import steps\n%open steps\n"
    (root / "provider.no").write_text(header + """%instance action state where
  step x = case x of
    red => green
    green => amber
    amber => red
""")
    refine = header + """%import provider
%use foundation
%synth route : refine (state -o state) (f => eq state (f red) amber)
"""
    text = run(refine, "--proof")
    assert "steps::" in text and "@" not in text
    assert run(refine, "--proof-graph") == compile_proof(refine, text)

    # A matching index exposed by reduction may lack a source spelling.
    # The paid path must not print it. A visible alias still works.
    (root / "private.no").write_text("key : type\nsecret : key\n")
    keys = root / "keys.no"
    expose = """%import private
mark : private::key -> type
make : (0 x : private::key) -> mark x
target : type = mark private::secret
"""
    keys.write_text(expose)
    request = "%import keys\n%open keys\n%synth claim : target\n"
    run(request, "--proof", reject=True)
    assert run(request, "--bits", "0").strip().endswith(" unresolved")
    direct = "%import private\n" + request
    term = "claim = keys::make private::secret"
    assert run(direct, "--bits", "0", "--proof").strip() == term
    reject_proof(request, compile_proof(direct, term))
    keys.write_text(expose + "alias : private::key = private::secret\n")
    alias = compile_proof(request, "claim = keys::make keys::alias")
    assert run(request, "--proof-graph") == run(request, "--bits", "0", "--proof-graph") == alias

    request = "p : palette::color -> type\nok : p palette::red\n%query p contracts::start\n"

    def discovered(text, witness="ok", goal="p contracts::start"):
        expected = compile_proof(text, f"%check {witness} : {goal}")
        answer = run(text).strip()
        assert answer not in ("unresolved", "no_answer"), answer
        assert compile_proof(text, f"%check {witness} : {answer}") == expected
        assert compile_proof(text, run(text, "--proof")) == expected
        assert run(text, "--proof-graph") == expected
        return expected

    qualified = discovered(imports + request)
    opened = request.replace("palette::", "").replace("contracts::", "")
    assert discovered(imports + "%open palette\n%open contracts\n" + opened) == qualified
    discovered(imports + "tone : type = palette::color\n" + request.replace("palette::color", "tone"))

    # Naming the private type requires its own direct import. Similarly,
    # importing the alias alone grants no access to the instance.
    direct = imports + "%import shades\n"
    discovered(direct + request.replace("palette::color", "shades::hue"))
    named = "%check ok : p (contracts::start {shades::hue})"
    exposed = compile_proof(direct + request, named)
    reject_proof(imports + request, named)
    reject_proof(imports + request, exposed)
    indirect = imports.replace("%import paint\n", "") + request
    run(indirect, reject=True)
    reject_proof(indirect, qualified)

    # A visible argument domain can fix an omitted type that has no
    # public spelling. The same rule applies below matching rigid heads.
    (root / "tools.no").write_text("""pair : type -> type -> type
pack : {0 a b : type}. pair a (pair b a)
""")
    (root / "board.no").write_text("""%import tools
%import shades
other : shades::hue
show : shades::hue -> type
miss : show other
hit : show shades::red
take : nat -> tools::pair shades::hue (tools::pair shades::shade shades::hue) -> type
packed : take 1 tools::pack
indirect : nat -> type = n => shades::hue
use : 0 n : nat. indirect n -> type
via : use 1 shades::red
tone : type = shades::hue
named : type = shades::hue
first : tools::pair shades::hue (tools::pair shades::shade tone) -> type
last : tools::pair tone (tools::pair shades::shade shades::hue) -> type
early : first tools::pack
late : last tools::pack
specific : last (tools::pack {named})
""")
    header = "%import contracts\n%import paint\n%import tools\n%import board\n%open board\n"
    # The entry's unrelated type of the same short name cannot take its place.
    header += "hue : type\nlocal : hue\n%instance contracts::tint hue where\n  start = local\n"
    goal = "board::show contracts::start"
    query = header + "%query " + goal
    graph = discovered(query, "board::hit", goal)
    assert compile_proof(query, run(query, "--no-jit", "--proof")) == graph
    resumed = run(query, "--bit-depth", "3")
    assert "contracts::start" in resumed and resumed == run(query, "--cold", "--bit-depth", "3")
    pair = "board::take 1 tools::pack"
    discovered(header + "%query " + pair, "board::packed", pair)
    # No permission for an explicit choice or an argument whose domain
    # becomes the same private type only after reduction.
    reject_proof(query, "%check board::hit : board::show (contracts::start {shades::hue})")
    for call in ("board::show (contracts::start {X})", "board::use 1 contracts::start"):
        run(header + "%query " + call, "--proof", reject=True)

    # Repeated fields can name the same type privately and through a
    # public alias in either order. Restore the caller's spelling on the
    # first branch only. The next clause already supplied a visible name.
    discovered(header + "%query board::first tools::pack", "board::early", "board::first tools::pack")
    goal = "board::last tools::pack"
    query = header + "%query " + goal
    inferred = discovered(query, "board::late", goal)
    answers = run(header + "%query all " + goal).splitlines()
    assert len(answers) == 2, answers
    assert compile_proof(query, "%check board::late : " + answers[0]) == inferred
    specific = "board::last (tools::pack {board::named})"
    assert compile_proof(query, "%check board::specific : " + answers[1]) == compile_proof(
        query, "%check board::specific : " + specific)
    assert run(header + "%query board::last (tools::pack {X})").strip() == answers[1]

print("Class methods, implicit evidence, source-bound graph replay and rejection passed")
