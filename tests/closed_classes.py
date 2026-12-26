"""Compare source checking of class methods on fresh NO-LF-1 graphs."""
from pathlib import Path
import subprocess
import sys
import tempfile

from lf_graph import inline_body

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/closed_classes.py NO_CHECK NO_LEAN")
checker, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, accept=True):
    result = subprocess.run([tool, *args], cwd=root, timeout=10, text=True, capture_output=True,
                            env={"PATH": "/nonexistent", "HOME": str(root)})
    status = 0 if accept else (1 if tool == lean else 2)
    path = args[-1] if tool == checker else args[-2]
    assert result.returncode == status, (result, path.read_text())
    if not accept:
        assert result.stderr and not result.stdout, result
    return result.stdout


def verify(text, dag, *, accept=True, literate=False):
    path = source
    if literate:
        path = source.with_suffix(".lno")
        text = "Signal colors\n\n" + "".join(">" + line for line in text.splitlines(True))
    path.write_text(text)
    graph.write_text(dag)
    replay = run(checker, "--verify-proof", graph, path, accept=accept)
    if accept:
        assert replay.startswith("verified 1 LF obligation"), replay
    answer = run(lean, "--verify-closed", path, graph, accept=accept)
    if accept:
        assert answer == "accept closed LF graph\n", answer


def compile_graph(text, term):
    source.write_text(text)
    proof.write_text("use = " + term + "\n")
    dag = run(checker, "--compile-proof", proof, source)
    assert dag.startswith("NO-LF-1\n"), dag
    verify(text, dag)
    return dag


data = """%data color : type where
  red : color
  blue : color
"""
methods = """%class action a where
  start : a
  step : a -o a
"""
instance = """%instance action color where
  start = red
  step x = x
"""
goal = "%synth use : color & (color -o color)\n"
program = data + methods + instance + goal

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, proof, graph = (root / name for name in ("signal.no", "proof", "graph.lno"))
    term = "<start, x => step x>"
    both = compile_graph(program, term)
    verify(program, both, literate=True)

    # The class accessor and the identity on the expanded empty type
    # share an additive pair. Shadowing a primitive here only renames
    # the type parameter. Referring to the primitive changes the type.
    def paired(ty):
        text = data + methods + instance + f"%synth use : color & (({ty}) -o ({ty}))\n"
        return text, compile_graph(text, "<step start, x => x>")

    symbolic, paired_empty = paired("(0 void : type) -> void")
    assert paired("(0 nat : type) -> nat")[1] == paired_empty
    constant, paired_nat = paired("(0 a : type) -> nat")
    verify(constant, paired_empty, accept=False)
    verify(symbolic, paired_nat, accept=False)

    # Equations match by name. Class order determines which projection is which.
    reversed_body = "%instance action color where\n  step = c => c\n  start = red\n"
    assert compile_graph(data + methods + reversed_body + goal, term) == both
    reordered = data + "%class action a where\n  step : a -o a\n  start : a\n" + instance + goal
    for text, body in [
        (reordered, term),
        (program.replace("action", "switch"), term),
        (program.replace("step", "flip"), "<start, x => flip x>"),
        (program.replace("start = red", "start = blue"), term),
    ]:
        other = compile_graph(text, body)
        assert other != both
        verify(text, both, accept=False)
        verify(program, other, accept=False)

    # Expose one implicit parameter at a time, keeping the edges and grades.
    header, *rows = both.splitlines()
    step = next(row for row in rows if row.startswith("def step "))
    index = int(step.split()[2])
    for grade in ("0", "w"):
        row = rows[index]
        assert row.startswith("implicit " + grade + " "), row
        changed = rows.copy()
        changed[index] = "pi" + row[len("implicit"):]
        verify(program, "\n".join([header, *changed, ""]), accept=False)
        index = int(row.split()[-1])

    # Inlining the instance would expose its private constructor.
    dictionary, = (row.split()[1] for row in rows if row.startswith("def @instance::"))
    verify(program, inline_body(both, dictionary), accept=False)

    flags = "%data flag : type where\n  high : flag\n  low : flag\n"
    second = "%instance action flag where\n  start = high\n  step b = b\n"

    # Only step occurs in the proof. Its instance still contains start.
    prefix = data + flags + methods
    use_step = "%synth use : color -o color\n"
    partial = prefix + instance + use_step
    one = compile_graph(partial, "x => step x")
    assert "\ndef step " in one and "\ndef start " not in one
    verify(partial.replace("start = red", "start = blue"), one, accept=False, literate=True)

    # An unrelated instance may appear on either side of the one in use.
    # The graph stays the same, but every source equation must still check.
    mixed = methods + flags + second + data + instance + use_step
    assert compile_graph(mixed, "x => step x") == one
    verify(mixed, one, literate=True)
    verify(methods + second + flags + data + instance + use_step, one, accept=False)

    # The omitted method is well typed in the final header in both orders.
    # Its own source position determines whether it may use later_case.
    extra = flags + "%class discard a where keep : {0 t : type}. t ⊸ t\n"
    later = "%data later : type where ticket : later\n"
    keep = "%instance discard flag where keep t x = later_case {t} ticket x\n"
    rest = data + methods + instance + use_step
    assert compile_graph(extra + later + keep + rest, "x => step x") == one
    verify(extra + keep + later + rest, one, accept=False)

    before = prefix + second + instance + use_step
    after = prefix + instance + second + use_step
    for text in (before, after, after.replace("start = high", "start = low")):
        assert compile_graph(text, "x => step x") == one
    for field, bad in [
        ("start = high", "start = red"),   # wrong carrier
        ("step b = b", "step b = high"),   # discards a linear argument
        ("step b = b", "step b = step b"),  # no evidence for this instance yet
        ("step b = b", "start = low"),
        ("  start = high\n", ""),
    ]:
        for text in (before, after):
            verify(text.replace(field, bad), one, accept=False)
    verify(before.replace(second, second + second), one, accept=False)
    verify(after.replace("start = red", "start = blue"), one, accept=False)
    verify(before, inline_body(one, dictionary), accept=False)

    for invalid in (data + methods + instance + instance + goal,
                    program.replace("step x = x", "start = blue")):
        verify(invalid, both, accept=False)

    # This helper receives action before show, but display is the
    # outer call, so its private eliminator is visited first.
    classes = data + """%data text : type where
  warm : text
  cool : text
%class action a where
  step : a ⊸ a
%class show a where
  display : a ⊸ text
"""
    providers = """%instance action color where
  step x = case x of
    red => blue
    blue => red
%instance show color where
  display x = case x of
    red => warm
    blue => cool
"""
    helper = """next : {0 a : type}, [action a, show a]. a ⊸ text
next a x = display (step x)
"""
    result = "%synth use : text\n"
    grouped = classes + providers + helper + result
    ordered = compile_graph(grouped, "next red")

    # The helper can precede both providers. Adding an empty import
    # grants no names or evidence and cannot repair a forward reference.
    (root / "empty.no").write_text("")
    early = classes + helper + providers + result
    for text in (early, "%import empty\n" + early):
        assert compile_graph(text, "next red") == ordered
    reversed_keys = grouped.replace("[action a, show a]", "[show a, action a]")
    backwards = compile_graph(reversed_keys, "next red")
    verify(grouped, backwards, accept=False)
    verify(reversed_keys, ordered, accept=False)
    verify(grouped, ordered, literate=True)

    # Both eliminators have arity two. Each needs its own declaration,
    # exact type and unpacker, even though neither is part of the caller.
    ops = [row for row in ordered.splitlines() if row.startswith("const @class::elim::")]
    assert len(ops) == 2
    for op in ops:
        assert op.endswith(" eliminator 2")
        verify(grouped, ordered.replace(op, op.removesuffix(" eliminator 2")), accept=False)
    a, b = [op.split()[1] for op in ops]
    swapped = ordered.replace(a, "@temporary").replace(b, a).replace("@temporary", b)
    verify(grouped, swapped, accept=False)
    for name in ("action", "show"):
        verify(grouped, inline_body(ordered, "@class::unpack::" + name), accept=False)

    # The second class can be reached on its own. Its private key
    # remains distinct and omitted bodies must still typecheck.
    show_only = compile_graph(grouped, "display red")
    assert "@class::unpack::action" not in show_only
    forward = early.replace("display (step x)", "later x").replace(
        result, "later : [action A, show A]. A ⊸ text\nlater x = display (step x)\n" + result)
    for text in (forward, "%import empty\n" + forward):
        verify(text, show_only, accept=False)
    verify(grouped.replace("red => blue", "red => warm"), show_only, accept=False)
    verify(grouped.replace("display (step x)", "display red"), show_only, accept=False)

    # Compare outputs at text, with inputs at color. The helper and a
    # written composition have different callers and the same behavior.
    pred = "(f => eq text (f red) cool & eq text (f blue) warm)"
    claim = f"%synth use : refine (color ⊸ text) {pred}\n"
    declarations = "%use foundation\n" + classes + helper + providers
    observed = declarations + claim
    packed = f"pack (color ⊸ text) {pred}"
    written = compile_graph(observed, f"{packed} next <refl text cool, refl text warm>")
    church = "r k => k (x => display (step x)) <p h => h, refl text warm>"
    expanded = compile_graph(observed, church)
    verify(observed, expanded, literate=True)
    for change in (claim.replace("eq text", "eq color"), claim.replace("f blue", "f warm"),
                   claim.replace("text) (f", "color) (f"), claim.replace("⊸", "->")):
        verify(declarations + change, written, accept=False)
    verify(observed.replace("[action a, show a]", "[show a, action a]"), written, accept=False)

    # Keep the first observation true and the second false, while
    # matching the edited instance body exactly in source and graph.
    rows = expanded.splitlines()[1:]
    warm, cool = [next(i for i, row in enumerate(rows) if row.startswith(f"const {name} "))
                  for name in ("warm", "cool")]
    assert rows.count(f"pair {warm} {cool}") == 1
    changed = expanded.replace(f"pair {warm} {cool}\n", f"pair {cool} {cool}\n")
    verify(observed.replace("red => warm", "red => cool"), changed, accept=False)

    # A single class suffices for the same distinct input/output types.
    # Keeping an unused class and provider still requires checking both.
    now = claim.replace("red) cool", "red) warm").replace("blue) warm", "blue) cool")
    direct = "r k => k display <p x => x, p x => x>"
    single = declarations.replace(helper, "").replace("%class action a where\n  step : a ⊸ a\n", "")
    single = single.replace(providers.split("%instance show")[0], "")
    compile_graph(single + now, direct)
    today = compile_graph(declarations + now, direct)
    assert "@class::unpack::action" not in today
    verify(declarations.replace("red => blue", "red => cool") + now, today, accept=False)

    # Transitive reachability cannot replace a direct provider edge.
    (root / "ops.no").write_text(classes + helper)
    (root / "paint.no").write_text("%import ops\n%open ops\n" + providers)
    (root / "shelf.no").write_text("%import paint\n")
    imports = "%import ops\n%open ops\n%import paint\n%import shelf\n"
    imported = imports + "%use foundation\n" + claim
    supplied = compile_graph(imported, church)
    verify(imported.replace("%import paint\n", ""), supplied, accept=False)

    # The same method selects two distinct instances in a single proof.
    multi = prefix + instance + second + "%synth use : color & flag\n"
    pair = compile_graph(multi, "<start, start>")
    assert pair.count("\ndef @instance::") == 2
    verify(multi.replace("start = high", "start = low"), pair, accept=False)

    compile_graph(data + """%class initial t where
  home : t
%instance initial color where
  home = blue
%synth use : color
""", "home")
    compile_graph(data + """%class controls t where
  begin : t
  hold : t -o t
  finish : t
%instance controls color where
  finish = blue
  begin = red
  hold c = c
%synth use : color & color
""", "<hold begin, finish>")

    # Both calls to step use the anonymous evidence for A.
    constraint = "{0 a : type}, [action a]."
    twice = "twice : [action A]. A ⊸ A\ntwice x = step (step x)\n"
    advance = "advance : [action A]. A = twice start\n"
    helpers = prefix + twice + advance + second + instance
    direct = helpers + "%synth use : color\n"
    call = compile_graph(direct, "twice red")
    assert compile_graph(direct, "twice {color} red") == call
    compile_graph(helpers + use_step, "x => twice x")
    compile_graph(helpers + "%synth use : color & (flag -o flag)\n", "<advance, x => twice x>")

    # A local argument can shadow a method without selecting it.
    shadow = direct.replace("twice x = step (step x)", "twice start = step (step start)")
    assert compile_graph(shadow, "twice red") == call

    # Spelling the arrow differently or explicitly binding the erased
    # type changes neither the graph nor the hidden dictionary grade.
    for same in (
        "twice : [action A]. A -o A = x => step (step x)\n",
        f"twice : {constraint} a -o a\ntwice a x = step (step x)\n",
        "twice : Π {0 a : type}, [action a]. a ⊸ a = λ a x => step (step x)\n",
    ):
        assert compile_graph(direct.replace(twice, same), "twice red") == call
    rows = call.splitlines()[1:]
    head = next(row for row in rows if row.startswith("def twice "))
    binder = rows[int(head.split()[2])]
    assert binder.startswith("implicit 0 ")
    assert rows[int(binder.split()[-1])].startswith("implicit w ")

    # A declaration cannot name the dictionary or bind it in an equation.
    for invalid in (
        "twice : action A => A -o A = x => step (step x)\n",
        "twice : {0 a : type}, [d : action a]. a -o a = a x => step (step x)\n",
        "twice : {0 a : type, w d : action a}. a -o a = a d x => step (step x)\n",
        "twice : {0 a : type} -> {d : action a} -> a -o a = a d x => step (step x)\n",
        f"twice : {constraint} a -o a = a d x => step (step x)\n",
        "twice : [action A]. A -o A\ntwice d x = step (step x)\n",
    ):
        verify(direct.replace(twice, invalid), call, accept=False)
    once = direct.replace("step (step x)", "step x")
    changed = compile_graph(once, "twice red")
    verify(once, call, accept=False)
    verify(direct, changed, accept=False)
    for name in ("twice", "step", dictionary):
        verify(direct, inline_body(call, name), accept=False)

    # This graph calls step directly. The unreferenced helpers still
    # need valid types, resource usage and evidence in source order.
    unused = helpers + use_step
    verify(unused, one)
    for old, bad in [
        ("step (step x)", "step start"),
        ("twice start", "red"),
        ("step (step x)", "step {A} {d} x"),
        ("step (step x)", "twice x"),
        (twice + advance, advance + twice),
    ]:
        verify(unused.replace(old, bad), one, accept=False)

    # The caller can name the carrier of start. Its fixed result alone
    # cannot select a dictionary inside an unused helper.
    fixed = prefix.replace("start : a", "start : color")
    tail = second.replace("high", "red") + instance + "%synth use : color\n"
    explicit = compile_graph(fixed + tail, "start {flag}")
    bad = f"bad : {constraint} color = a => start\n"
    verify(fixed + bad + tail, explicit, accept=False)

    # A concrete operand determines the carrier of sink. In the partial
    # application sink start, neither method determines the carrier.
    sink = prefix + "  sink : a -> color -o color\n"
    body = "  sink x y = y\n"
    tail = second + body + instance + body + "%synth use : color\n"
    applied = compile_graph(sink + tail, "sink high red")
    bad = f"bad : {constraint} color -o color = a => sink start\n"
    verify(sink + bad + tail, applied, accept=False)

    # The result is color, but high selects the flag dictionary. Changing
    # even an unused field of that dictionary invalidates the old graph.
    relay = f"relay : {constraint} a -> color -o color = a x => sink x\n"
    relayed = sink + relay + tail
    through = compile_graph(relayed, "relay high red")
    assert through.count("\ndef @instance::") == 1
    assert compile_graph(relayed, "relay {flag} high red") == through
    other = relayed.replace("start = red", "start = blue")
    assert compile_graph(other, "relay high red") == through
    changed = relayed.replace("start = high", "start = low")
    assert compile_graph(changed, "relay high red") != through
    verify(changed, through, accept=False)
    via = f"via : {constraint} a -> color -o color = a x => relay x\n"
    compile_graph(sink + relay + via + tail, "via high red")

    # An unused helper must still resolve its calls and respect grades.
    verify(relayed, applied)
    for domain in ("a -o", "color ->"):
        verify(sink + relay.replace("a ->", domain) + tail, applied, accept=False)
    stepped = relay.replace("sink x", "sink (step x)")
    nested = compile_graph(sink + stepped + tail, "relay high red")
    shadow = stepped.replace("x", "start")
    assert compile_graph(sink + shadow + tail, "relay high red") == nested
    verify(sink + stepped.replace("step x", "step start") + tail, applied, accept=False)
    local = f"relay : {constraint} (a -> a) -> color -o color = a k => sink (k start)\n"
    compile_graph(sink + local + tail, "relay {flag} (x => x) red")

    # Either carrier argument can determine the type of start. A local
    # in the fixed color position of wipe provides no such information.
    extra = sink + ("  combine : a -> a -> color -o color\n"
                    "  wipe : color -> a -> color -o color\n")
    equations = body + "  combine x z y = y\n  wipe x z y = y\n"
    rest = tail.replace(body, equations)
    unused = compile_graph(extra + rest, "sink high red")
    for expr in ("combine x start", "combine start x"):
        helper = relay.replace("sink x", expr)
        compile_graph(extra + helper + rest, "relay high red")
        verify(extra + helper + rest, unused)
    partial = f"relay : {constraint} a -> color -o color = a => combine start\n"
    compile_graph(extra + partial + rest, "relay high red")
    wipe = f"relay : {constraint} color -> a -> color -o color = a x y => wipe x y\n"
    compile_graph(extra + wipe + rest, "relay red high red")
    for helper in (relay.replace("sink x", "combine start start"),
                   f"bad : {constraint} color -> color -o color = a x => wipe x start\n"):
        verify(extra + helper + rest, unused, accept=False)

    # Rust expands the let away. A matching graph alone cannot make
    # unsupported helper syntax part of the closed reader.
    source.write_text(direct.replace("step (step x)", "let y = step x in step y"))
    graph.write_text(call)
    run(checker, "--verify-proof", graph, source)
    run(lean, "--verify-closed", source, graph, accept=False)

    # The graph stores handlers in constructor order. A different transition
    # changes the dictionary even if the proof calls only start.
    swap = "step x = case x of\n    red => blue\n    blue => red"
    cycle = program.replace("step x = x", swap)
    switched = compile_graph(cycle, term)
    verify(cycle, switched, literate=True)

    # Grouped calls, field values and arm results keep their original graph.
    signal = data + methods + twice + instance.replace("step x = x", swap) + "%synth use : color\n"
    called = compile_graph(signal, "twice start")
    grouped = signal.replace("step (step x)", "((step) ((step) (x)))")
    grouped = grouped.replace("start = red", "start = (red)")
    grouped = grouped.replace("red => blue", "red => ((blue))")
    assert compile_graph(grouped, "twice start") == called

    reordered = cycle.replace("red => blue\n    blue => red", "blue => red\n    red => blue")
    assert compile_graph(reordered, term) == switched
    first = cycle.replace(goal, "%synth use : color\n")
    initial = compile_graph(first, "start")
    assert "\nconst color_case " in initial and "\ndef step " not in initial
    changed = first.replace("red => blue", "red => red")
    assert compile_graph(changed, "start") != initial
    verify(changed, initial, accept=False)
    verify(program, switched, accept=False)

    # The subject is the first argument. Both branches consume the second
    # argument, and the result type differs from flag.
    route = data + flags + """%class machine a where
  route : flag -o a -o a
%instance machine color where
  route f c = case f of
    high => c
    low => c
%synth use : color
"""
    routed = compile_graph(route, "route low red")
    verify(route.replace("low => c", "low => red"), routed, accept=False)

    packets = data + """%data packet : type where
  empty : packet
  single : color -o packet
  double : color -o color -o packet
  saved : color -> packet
""" + methods
    turn = """%instance action packet where
  step p = case p of
    double x y => double y x
    single x => single x
    saved x => double x x
    empty => empty
  start = single red
"""
    packet = packets + turn + "%synth use : packet\n"
    turned = compile_graph(packet, "step start")
    assert compile_graph(packet.replace("double y x", "double x y"), "step start") != turned

    # Omit the packet instance from the graph to isolate source checking.
    spare = packets + turn + instance + goal
    assert compile_graph(spare, term) == both
    verify(spare.replace("double y x", "double x y"), both)
    for old, bad in [
        ("    empty => empty\n", ""),
        ("empty => empty", "empty => empty\n    empty => empty"),
        ("empty => empty", "red => empty"),
        ("single x =>", "single =>"),
        ("single x =>", "single x y =>"),
        ("single x => single x", "single x => x"),
        ("single x => single x", "single x => empty"),
        ("double y x", "double x x"),
        ("\n    empty =>", " empty =>"),
        ("    empty =>", "     empty =>"),
    ]:
        verify(spare.replace(old, bad), both, accept=False)

    # Both methods have the same type. At the roof, the order of
    # button presses changes the result of the closed computation.
    lift = Path(__file__).resolve().parents[1] / "examples" / "elevator.lno"
    proof.write_text("roofTrip = refl floor middle\n")
    graph.write_text(run(checker, "--compile-proof", proof, lift))
    run(checker, "--verify-proof", graph, lift)
    run(lean, "--verify-closed", lift, graph)
    proof.write_text("roofTrip = refl floor roof\n")
    run(checker, "--verify-proof", proof, lift, accept=False)

    # The graph records the color claim. The unused barrier proof and
    # every normalization request must also check in the original file.
    barriers = Path(__file__).resolve().parents[1] / "examples" / "action.no"
    proof.write_text("signalLaw = refl color amber\n")
    graph.write_text(run(checker, "--compile-proof", proof, barriers))
    run(checker, "--verify-proof", graph, barriers)
    run(lean, "--verify-closed", barriers, graph)

    # The three constructors and the helper are absent from the final
    # graph. A false last branch still invalidates the whole source.
    laws = """%use foundation
%data shade : type where
  red : shade
  green : shade
  blue : shade
%data flag : type where
  high : flag
%class motion a where
  step : a ⊸ a
once : [motion A]. A ⊸ A
once x = step x
%instance motion shade where
  step x = case x of
    red => red
    green => green
    blue => blue
%instance motion flag where
  step x = x
fixed : 0 b : shade. type = b => eq shade (once b) b
still : 1 x : shade. fixed x =
  x => case x return fixed of
    green => p z => z
    red => refl shade red
    blue => refl shade blue
%norm step blue : shade
steady : 0 b : flag. type = b => eq flag (step b) b
single : 1 x : flag. steady x =
  x => case x return steady of
    high => refl flag high
%synth use : eq flag (step high) high
"""
    checked_laws = compile_graph(laws, "refl flag high")
    assert "def once " not in checked_laws and "const shade " not in checked_laws
    for change in ("blue => green", "green => red"):
        label = change.split()[0]
        verify(laws.replace(f"{label} => {label}", change), checked_laws, accept=False)
    verify(laws.replace("once b", "step b"), checked_laws)

    # The same declaration and evaluation allowance covers all laws.
    declarations, tail = laws.split("fixed :")
    law = "fixed :" + tail.split("%norm")[0]
    goal_law = "%synth use : eq flag (step high) high\n"

    def many(count):
        return declarations + "".join(
            law.replace("fixed", f"fixed{i}").replace("still", f"still{i}") for i in range(count)
        ) + goal_law

    verify(many(4), checked_laws)
    source.write_text(many(128))
    run(checker, "--verify-proof", graph, source)
    run(lean, "--verify-closed", source, graph, accept=False)

    # Direct verification follows the supplied function through the
    # cycle, including paths longer than the number of constructors.
    action = """%use foundation
%data color : type where
  red : color
  green : color
  amber : color
%class action a where
  start : a
  step : a -o a
twice : [action A]. A ⊸ A = x => step (step x)
%instance action color where
  start = red
  step c = case c of
    red => green
    green => amber
    amber => red
"""
    # The graph must preserve the written call even if another call
    # computes the same constructor. Both reflexivity spellings work.
    eq_goal = action + "%synth use : eq color (twice red) amber\n"
    for witness in ("refl color amber", "p x => x"):
        equality = compile_graph(eq_goal, witness)
        verify(eq_goal, equality, literate=True)
        verify(eq_goal.replace("twice red", "step (step red)"), equality, accept=False)
        verify(eq_goal.replace("red) amber", "red) green"), equality, accept=False)
        verify(eq_goal.replace("step (step x)", "step x"), equality, accept=False)
        # Update the graph and source together. The old result is now false.
        rows = equality.splitlines()[1:]
        red, amber = [next(i for i, row in enumerate(rows) if row.startswith(f"const {name} "))
                      for name in ("red", "amber")]
        assert rows.count(f"pair {amber} {red}") == 1
        changed = equality.replace(f"pair {amber} {red}\n", f"pair {red} {red}\n")
        verify(eq_goal.replace("green => amber", "green => red"), changed, accept=False)

    # Normalization commands need no graph rows. Each one must check
    # against the instance prefix at its own position in the source.
    calls = eq_goal.replace("%class", flags + "%class").replace(
        "%synth", "%norm twice red : color\n" + second + "%norm twice high : flag\n%synth")
    calls += "%norm start : color\n"
    normed = compile_graph(calls, "refl color amber")
    verify(calls, normed, literate=True)
    for old, bad in [("twice red : color", "twice high : flag"),
                     ("twice high : flag", "twice high : color"),
                     ("start : color", "missing : color")]:
        verify(calls.replace(old, bad), normed, accept=False)

    # Moving the flag data after the first instance leaves the proof
    # graph unchanged. The earlier request cannot use the later flag.
    staggered = calls.replace(flags, "").replace(second, flags + second)
    assert compile_graph(staggered, "refl color amber") == normed
    verify(staggered.replace("twice red : color", "twice high : flag"), normed, accept=False)
    # The class and both helpers can precede all data in this file.
    foundation, decls = staggered.split("%data color")
    colors, rest = decls.split("%class action")
    ops, providers = rest.split("%instance action color")
    class_first = (foundation + "%class action" + ops + "%data color" + colors +
                   "%instance action color" + providers)
    verify(class_first, normed, literate=True)
    verify(class_first.replace("start : a", "start : color"), normed, accept=False)

    predicate = "(f => eq color (f red) amber)"
    target = action + f"%synth use : refine (color -o color) {predicate}\n"

    def package(expr):
        return f"pack (color -o color) {predicate} (x => {expr}) (refl color amber)"

    repeated = compile_graph(target, package("step (step x)"))
    helper = compile_graph(target, package("twice x"))
    verify(target, helper, literate=True)
    extended = compile_graph(target, package("step (step (step (step (step x))))"))
    assert len({repeated, helper, extended}) == 3
    run(lean, "--spine-values", graph, source, accept=False)
    for accepted in (repeated, helper):
        graph.write_text(accepted)
        run(lean, "--spine-values", graph, source)

    # Preserve the exact specialized head under either introduction.
    # Lambda application and the bare helper occupy different graph roots.
    introductions = (f"pack (color -o color) {predicate}", "b k => k")
    for intro in introductions:
        for evidence in ("refl color amber", "p h => h"):
            bare = compile_graph(target, f"{intro} twice ({evidence})")
            expanded = compile_graph(target, f"{intro} (x => twice x) ({evidence})")
            assert bare != expanded
            verify(target.replace("f red", "f green"), bare, accept=False)

    # Change only the outcome of the transition from green. The
    # source and dictionary still agree, but step (step red) is red.
    rows = repeated.splitlines()
    red, amber = [next(i for i, row in enumerate(rows[1:]) if row.startswith(f"const {name} "))
                  for name in ("red", "amber")]
    assert f"pair {amber} {red}" in rows
    wrong = repeated.replace(f"pair {amber} {red}\n", f"pair {red} {red}\n")
    verify(target.replace("green => amber", "green => red"), wrong, accept=False)
    verify(target.replace("f red", "f green"), repeated, accept=False)

    # Keep the same goal, pack and refl, shorten just the caller to
    # step x, then discard unreachable rows and recompute addresses.
    def node(i):
        return rows[1 + int(i)].split()

    top = node(rows[-1].split()[-1])
    caller = node(top[1])[2]
    outer = node(caller)[1]
    inner = node(outer)[2]
    rows[1 + int(caller)] = f"lam {inner}"
    shorter = inline_body("\n".join(rows) + "\n", "")
    verify(target, shorter, accept=False)

    # One caller must meet every comparison, including repeats in a
    # nested pair. Each leaf may independently use refl or an identity.
    left = "eq color (f red) amber"
    right = "eq color (f amber) green"
    checks = f"(f => {left} & ({right} & {left}))"
    observed = action + f"%synth use : refine (color -o color) {checks}\n"
    packed = f"pack (color -o color) {checks}"
    for intro in (packed, "b k => k"):
        for witness in ("<refl color amber, <p x => x, refl color amber>>",
                        "<p x => x, <refl color green, p x => x>>"):
            mixed = compile_graph(observed, f"{intro} twice {witness}")
            verify(observed, mixed, literate=True)
    verify(observed.replace(f"{left} & ({right} & {left})", f"({left} & {right}) & {left}"),
           mixed, accept=False)

    # The first and last comparisons still hold after this edit. Retain
    # the revised dictionary in the DAG to isolate the middle comparison.
    rows = mixed.splitlines()[1:]
    red, green, amber = [next(i for i, row in enumerate(rows) if row.startswith(f"const {name} "))
                         for name in ("red", "green", "amber")]
    assert rows.count(f"pair {amber} {red}") == 1
    changed = mixed.replace(f"pair {amber} {red}\n", f"pair {amber} {green}\n")
    verify(observed.replace("amber => red", "amber => green"), changed, accept=False)

    # Duplicates count toward the joint reduction allowance, even when
    # DAG sharing leaves a small proof. The same 128 leaves fit for twice.
    claim, evidence = left, "p x => x"
    for _ in range(7):
        claim, evidence = f"({claim} & {claim})", f"<{evidence}, {evidence}>"
    repeated = action + f"%synth use : refine (color -o color) (f => {claim})\n"
    compile_graph(repeated, f"b k => k twice {evidence}")
    body = "step (" * 131 + "x" + ")" * 131
    proof.write_text(f"use = b k => k (x => {body}) {evidence}\n")
    graph.write_text(run(checker, "--compile-proof", proof, source))
    run(checker, "--verify-proof", graph, source)
    run(lean, "--verify-closed", source, graph, accept=False)

    # A longer supplied path is outside the planner but fits the direct
    # checker's joint reduction allowance.
    body = "step (" * 29 + "x" + ")" * 29
    compile_graph(observed, f"b k => k (x => {body}) <p x => x, <q y => y, r z => z>>")
    run(lean, "--spine-values", graph, source, accept=False)

    # A source-only law can shadow start with its bound value. Its
    # branches still refer to the same constructors in either order.
    fixed = "%use foundation\n" + data + methods + instance + """\
fixed : 0 arg : color. type = start => eq color (step start) start
law : 1 i : color. fixed i =
  value => case value return fixed of
    blue => refl color blue
    red => p h => h
%synth use : eq color (step red) red
"""
    law = compile_graph(fixed, "refl color red")
    arms = "    blue => refl color blue\n    red => p h => h"
    verify(fixed.replace(arms, "\n".join(reversed(arms.splitlines()))), law)
    for original, bad in [
        ("start => eq color (step start) start", "step => eq color (step step) step"),
        ("value", "refl"),
        ("fixed", "step"),
        ("refl color blue", "refl color red"),
        ("red => p", "blue => p"),
        ("    red => p h => h\n", ""),
        ("blue\n    red =>", "blue red =>"),
        ("blue\n    red =>", "blue\n       red =>"),
        ("%synth", "garbage\n%synth"),
    ]:
        verify(fixed.replace(original, bad), law, accept=False)

    # The source boundary cannot discard even an unused postulate.
    source.write_text(fixed.replace("%synth", "unused : type\n%synth"))
    graph.write_text(law)
    run(checker, "--verify-proof", graph, source)
    run(lean, "--verify-closed", source, graph, accept=False)

print("Closed classes passed method order, implicit evidence and instance replay checks")
