"""Replay Rust LF graphs against an independently resolved sibling tree."""
from pathlib import Path
import subprocess
import sys
import tempfile


if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: closed_modules.py NO_CHECK NO_LEAN")
rust, lean = (Path(arg).resolve() for arg in sys.argv[1:])


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, stdin=subprocess.DEVNULL,
                       env={"PATH": "", "HOME": str(root)}, timeout=10,
                       text=True, capture_output=True)
    status = (1 if tool == lean else 2) if reject else 0
    assert p.returncode == status, p
    if reject:
        assert not p.stdout and p.stderr, p
        return p.stderr
    assert not p.stderr, p
    return p.stdout


def replay(dag, reject=False):
    graph.write_text(dag)
    checked = run(rust, "--verify-proof", graph, entry, reject=reject)
    closed = run(lean, "--verify-closed", entry, graph, reject=reject)
    if not reject:
        assert checked.startswith("verified 1 LF obligation"), checked
        assert closed == "accept closed LF graph\n", closed


def emit_graph(body):
    proof.write_text("use = " + body + "\n")
    dag = run(rust, "--compile-proof", proof, entry)
    proof.unlink()
    assert dag.startswith("NO-LF-1\n"), dag
    return dag


def compile_graph(body):
    dag = emit_graph(body)
    replay(dag)
    return dag


def bird(text):
    return "Notes 🦀\n%import absent\n\n" + "".join("> " + line for line in text.splitlines(True))


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    directory = root / "two flags"
    directory.mkdir()
    proof, graph = root / "proof", root / "graph.lno"
    flags, secret, bridge, entry = (directory / name for name in
                                    ("flags.no", "secret.lno", "bridge.no", "main.no"))
    flags.write_text("%data flag : type where\n  high : flag\n  low : flag\n")
    original = "%import flags\n%open flags\nchosen : flag = high\n"
    indirect = "%import flags\n%import secret\n%open flags\n%open secret\nrelay : flag = chosen\n"
    imports = "%import flags\n%import bridge\n%open flags\n"
    goal = "%synth use : flag\n"
    secret.write_text(bird(original))
    bridge.write_text(indirect)
    entry.write_text(imports + goal)

    # The diamond reaches flags only once. A private definition must
    # be present on its original edge even when its type stays the same.
    high = compile_graph("bridge::relay")
    assert "\ndef secret::chosen " in high and "\ndef bridge::relay " in high
    secret.write_text(bird(original.replace("= high", "= low")))
    replay(high, reject=True)
    low = compile_graph("bridge::relay")
    assert low != high
    secret.write_text(bird(original))
    replay(low, reject=True)

    # Omitted definitions before, between and after the two live ones
    # form their own chain across the same diamond.
    keep = "keep : flag -o flag = x => x\n"
    spare = "spare : flag = keep low\n"
    library = original.replace("chosen :", keep + "chosen :") + spare
    secret.write_text(bird(library))
    bridge.write_text(indirect.replace("relay :", "saved : flag = spare\nrelay :"))
    entry.write_text(imports + "copy : flag = bridge::saved\n" + goal)
    assert compile_graph("bridge::relay") == high
    secret.write_text(bird(library.replace("keep low", "keep chosen")))
    replay(high)
    for bad in (library.replace("keep low", "keep 0"),
                library.replace("x => x", "x => low"),
                library.replace("keep low", "next") + "next : flag = low\n",
                library.replace("= high", "= low")):
        secret.write_text(bird(bad))
        replay(high, reject=True)
    secret.write_text(bird(library))
    entry.write_text(imports + "copy : flag = secret::spare\n" + goal)
    replay(high, reject=True)
    entry.write_text(imports + goal)
    bridge.write_text(indirect)

    # Rust allows postulates. Closed replay rejects even an unused one.
    # A reachable postulate's graph cannot stand in for a definition.
    secret.write_text(bird(original + "assumed : flag\n"))
    graph.write_text(high)
    run(rust, "--verify-proof", graph, entry)
    run(lean, "--verify-closed", entry, graph, reject=True)
    secret.write_text(bird(library.replace(" = high", "")))
    opaque = emit_graph("bridge::relay")
    graph.write_text(opaque)
    run(rust, "--verify-proof", graph, entry)
    secret.write_text(bird(library))
    replay(opaque, reject=True)
    secret.write_text(bird(original))

    # With no imports and no reached definitions the same checks apply.
    standalone = flags.read_text() + keep + spare + goal
    entry.write_text(standalone)
    direct = compile_graph("high")
    assert "\ndef " not in direct
    entry.write_text(standalone.replace("x => x", "x => low"))
    replay(direct, reject=True)

    # The independent natural argument uses its actual arithmetic
    # tree in both a reached definition and an omitted definition.
    arithmetic = """%data box : type where
  wrap : nat -o box
pack : nat -o box = i => wrap (add i 1)
%synth use : nat -o box
"""
    entry.write_text(arithmetic)
    reached = compile_graph("pack")
    missing = compile_graph("i => wrap (add i 1)")
    entry.write_text(arithmetic.replace("add i 1", "add i 2"))
    replay(reached, reject=True)
    entry.write_text(arithmetic.replace("add i 1", "add i i"))
    replay(missing, reject=True)

    # Grouping a function preserves the position of its implicit argument.
    # Check both a local function and a definition against the same graph.
    indexed = """%data packet : nat -> type where
  seed : packet 0
keep : {0 i : nat} -> packet i -o packet i = i x => x
run : ({0 i : nat} -> packet i -o packet i) -o packet 0 = f => f {0} (keep {0} seed)
%synth use : packet 0
"""
    entry.write_text(indexed)
    applied = compile_graph("run keep")
    grouped = indexed.replace("f {0} (keep {0} seed)", "((f) {(0)}) ((keep {0}) (seed))")
    entry.write_text(grouped)
    assert compile_graph("run keep") == applied
    for old, bad in [("{(0)}", "(0)"), ("{0}", "(0)"), ("(seed)", "{seed}"),
                     ("(seed)", "()"), ("(seed)", "(seed}"), ("(seed)", "(seed")]:
        entry.write_text(grouped.replace(old, bad))
        replay(applied, reject=True)
    entry.write_text(imports + goal)

    # A sibling in the process directory cannot repair a missing import.
    secret.rename(root / secret.name)
    replay(high, reject=True)
    secret.mkdir()
    replay(high, reject=True)
    secret.rmdir()
    (root / secret.name).rename(secret)
    alternate = secret.with_suffix(".no")
    alternate.write_text(original)
    replay(high, reject=True)
    alternate.write_bytes(b"\xff")
    assert "ambiguous" in run(lean, "--verify-closed", entry, graph, reject=True)
    alternate.unlink()
    for cycle in ("bridge", "main"):
        secret.write_text(bird(f"%import {cycle}\n" + original))
        replay(high, reject=True)
    secret.write_text(bird(original))

    # Count bytes before unlit, and a shared sibling only once.
    room = 262144 - sum(p.stat().st_size for p in (entry, flags, secret, bridge))
    secret.write_text("x" * room + bird(original))
    replay(high)
    secret.write_text("x" * (room + 1) + bird(original))
    run(rust, "--verify-proof", graph, entry)
    run(lean, "--verify-closed", entry, graph, reject=True)
    secret.write_text(bird(original))

    # Both modules export high. Only opening both creates a collision.
    (directory / "other.no").write_text("%data tone : type where\n  high : tone\n")
    entry.write_text("%import other\n" + imports + goal)
    replay(high)
    entry.write_text("%import other\n" + imports + "%open other\n" + goal)
    replay(high, reject=True)
    entry.write_text(imports + "copy : flag = bridge::relay\n" + goal)
    compile_graph("copy")
    entry.write_text(imports + goal)

    for invalid in (indirect.replace("%open secret\n", ""),
                    indirect.replace("%open flags", "%open flags\n%open flags"),
                    "%import secret\nrelay : flags::flag = secret::chosen\n"):
        bridge.write_text(invalid)
        replay(high, reject=True)

    bridge.write_text("%import secret\n%import flags\nrelay : flags::flag = secret::chosen\n")
    entry.unlink()
    entry = entry.with_suffix(".lno")
    entry.write_text(bird("%import bridge\n%open bridge\n%import flags\n%synth use : flags::flag\n"))
    assert compile_graph("relay") == high

    # Keep both def rows reachable. Only the direct caller edge to
    # secret::chosen loses permission when the import disappears.
    pair = "%synth use : flag & flag\n"
    visible = imports + "%import secret\n"
    entry.write_text(bird(visible + pair))
    exposed = compile_graph("<bridge::relay, secret::chosen>")
    entry.write_text(bird(imports + pair))
    replay(exposed, reject=True)
    compile_graph("<bridge::relay, bridge::relay>")

    # Erasure does not make a private type available to the caller.
    secret.write_text(bird("%import flags\n%open flags\n%data mark : type where\n"
                           "  on : mark\nchosen : flag = high\n"))
    bridge.write_text(indirect.replace("relay : flag = chosen", "relay : 0 a : type. flag = a => chosen"))
    entry.write_text(bird(visible + goal))
    erased = compile_graph("bridge::relay secret::mark")
    entry.write_text(bird(imports + goal))
    replay(erased, reject=True)
    compile_graph("bridge::relay flag")

    # A capitalized module qualifier in a constructor names a global.
    # Check resolution even when the graph omits that constructor.
    flags.rename(directory / "Flags.no")
    lamp = "%import Flags\n%data lamp : type where\n  lit : Flags::flag -o lamp\n"
    entry.write_text(bird(lamp + "chosen : lamp = lit Flags::high\n%synth use : lamp\n"))
    compile_graph("chosen")
    use = "chosen : Flags::flag = Flags::high\n%synth use : Flags::flag\n"
    entry.write_text(bird(lamp + use))
    unused = compile_graph("chosen")
    assert "const lit " not in unused
    for unknown in ("Unknown::flag", "Flags::missing"):
        entry.write_text(bird(lamp.replace("Flags::flag", unknown) + use))
        replay(unused, reject=True)

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    proof, graph = root / "proof", root / "graph"
    entry, colors, action, provider = (root / name for name in
                                       ("main.no", "colors.no", "action.lno", "provide.no"))
    data = "%data color : type where\n  red : color\n  blue : color\n"
    methods = """%class action a where
  start : a
  step : a -o a
twice : [action A]. A ⊸ A = x => step (step x)
"""
    imports = "%import colors\n%import action\n"
    instance = "%instance action::action colors::color where\n  start = colors::red\n  step x = x\n"
    use = "%import provide\n"
    goal = "%synth use : colors::color\n"
    colors.write_text(data)
    action.write_text(bird(methods))
    provider.write_text(imports + instance)
    entry.write_text(imports + use + goal)
    call = "action::twice action::start"
    method = compile_graph("action::start")
    initial = compile_graph(call)
    literal = compile_graph("action::twice colors::red")
    assert initial != literal

    # A public equality resolves all three written names and the
    # provider in this caller's scope. An open changes only spelling.
    equality = "%use foundation\n%synth use : eq colors::color (action::twice colors::red) colors::red\n"
    entry.write_text(imports + use + equality)
    proof_eq = compile_graph("refl colors::color colors::red")
    opened_eq = "%open action\n%open colors\n" + equality.replace("colors::", "").replace("action::", "")
    entry.write_text(imports + use + opened_eq)
    replay(proof_eq)
    entry.write_text(imports + use + opened_eq.replace("twice red", "twice blue"))
    replay(proof_eq, reject=True)

    # The graph only asks about red. A preceding dependent law must
    # still check both constructors against the imported provider.
    law = """restored : 0 b : colors::color. type = b => eq colors::color (action::twice b) b
law : 1 b : colors::color. restored b =
  b => case b return restored of
    colors::red => refl colors::color colors::red
    colors::blue => refl colors::color colors::blue
"""

    def with_law(pair, claim=equality):
        entry.write_text(imports + use + claim.replace("%synth", pair + "%synth"))

    with_law(law)
    replay(proof_eq)
    with_law(law.replace("refl colors::color colors::blue", "refl colors::color colors::red"))
    replay(proof_eq, reject=True)
    short = law.replace("colors::", "").replace("action::", "")
    with_law(short.replace("b => case b", "twice => case twice"), opened_eq)
    replay(proof_eq)
    with_law(short.replace("b => case b", "red => case red"), opened_eq)
    replay(proof_eq, reject=True)

    # Qualified imports leave both short names free until opened.
    for pair in (law.replace("restored", "red"), law.replace("law :", "twice :")):
        with_law(pair)
        replay(proof_eq)
        with_law(pair, opened_eq)
        replay(proof_eq, reject=True)

    provider.write_text(imports + instance.replace("step x = x", """step x = case x of
    colors::red => colors::red
    colors::blue => colors::red"""))
    entry.write_text(imports + use + equality)
    red_only = compile_graph("refl colors::color colors::red")
    with_law(law)
    replay(red_only, reject=True)
    provider.write_text(imports + instance)

    # Only the class and carrier give the instance its identity.
    entry.write_text(use + "%import action\n%import colors\n%open action\n%open colors\n"
                     "%synth use : color\n")
    assert compile_graph("twice start") == initial
    assert compile_graph("start") == method
    local = instance.replace("action::", "").replace("colors::", "")
    provider.write_text("%import action\n%import colors\n%open colors\n%open action\n" + local)
    assert compile_graph("twice red") == literal
    entry.write_text(imports + instance + goal)
    assert compile_graph(call) == initial
    provider.write_text(imports + instance)

    # Two paths to the same provider are harmless. Neither grants
    # access to its instance without a direct import by the caller.
    left, right = root / "left.no", root / "right.no"
    left.write_text(use)
    right.write_text(use)
    diamond = "%import left\n%import right\n"
    entry.write_text(imports + diamond + use + goal)
    assert compile_graph(call) == initial
    for indirect in ("%import left\n", diamond):
        entry.write_text(imports + indirect + goal)
        replay(initial, reject=True)
    entry.write_text("%import colors\n" + use + goal)
    replay(method, reject=True)
    replay(literal, reject=True)
    entry.write_text(imports + diamond + use + goal)
    right.write_text(imports + instance)
    replay(initial, reject=True)
    right.write_text(use)

    # Even a call without start commits to the whole instance.
    entry.write_text(imports + use + goal)
    provider.write_text(imports + instance.replace("red", "blue"))
    for term, old in [(call, initial), ("action::twice colors::red", literal)]:
        replay(old, reject=True)
        assert compile_graph(term) != old
    provider.write_text(imports + instance)

    # A second provider is checked even when its instance is unused.
    other, spare = root / "other.no", root / "spare.lno"
    other.write_text(data)
    second = "%import other\n" + imports + instance.replace("colors::", "other::")
    spare.write_text(bird(second))
    entry.write_text(imports + use + "%import spare\n" + goal)
    assert compile_graph(call) == initial
    spare.write_text(bird(second.replace("red", "blue")))
    replay(initial)
    both = imports + use + "%import other\n%import spare\n"
    pair = "%synth use : colors::color & other::color\n"
    entry.write_text(both + pair)
    mixed = compile_graph("<action::start, action::start>")
    left.write_text("%import spare\n")
    entry.write_text(both.replace("%import spare", "%import left") + pair)
    replay(mixed, reject=True)

    # The same indirect provider is harmless when unused, but its
    # equations must still type check against the right nominal carrier.
    entry.write_text(imports + use + "%import left\n" + goal)
    replay(initial)
    for invalid in (second.replace("other::red", "colors::red"),
                    second.replace("  start = other::red\n", ""),
                    second.replace("step x = x", "step x = other::red")):
        spare.write_text(bird(invalid))
        replay(initial, reject=True)
    spare.unlink()
    replay(initial, reject=True)

    # A constructor used by the provider can be private to the proof's
    # caller. Naming it in a proof requires its own direct import.
    (root / "tones.no").write_text("%data tone : type where\n  light : tone\n")
    tones = "%import tones\n"
    colors.write_text(tones + data + "  tint : tones::tone -o color\n")
    tinted = instance.replace("colors::red", "colors::tint tones::light")
    provider.write_text(imports + tones + tinted)
    entry.write_text(imports + use + goal)
    private = compile_graph(call)
    entry.write_text(imports + use + tones + goal)
    exposed = compile_graph("action::twice (colors::tint tones::light)")
    entry.write_text(imports + use + goal)
    replay(exposed, reject=True)
    replay(private)
    provider.write_text(imports + tinted)
    replay(private, reject=True)

    # A case label resolves in the provider. Its arm may use a private
    # import even when only the start method is called by the entry file.
    switch = imports + tones + instance.replace("step x = x", """step c = case c of
    colors::red => colors::tint tones::light
    colors::tint t => colors::tint t
    colors::blue => colors::red""")
    provider.write_text(switch)
    switched = compile_graph("action::start")
    # A local named blue shadows term references but leaves the label global.
    opened = switch.replace("%instance", "%open colors\n%instance")
    opened = opened.replace("colors::blue =>", "blue =>").replace(
        "step c = case c", "step blue = case blue")
    provider.write_text(opened)
    assert compile_graph("action::start") == switched
    for bad in (switch.replace(tones, ""),
                switch.replace("colors::blue =>", "blue =>"),
                opened + "    red => colors::red\n"):
        provider.write_text(bad)
        replay(switched, reject=True)

    # The class and helper can also be local to the caller.
    colors.write_text(data)
    entry.write_text("%import colors\n%open colors\n" + methods + local + goal)
    compile_graph("twice start")

    # The class, data and instance may share one sibling.
    (root / "signals.no").write_text(data + methods + local)
    entry.unlink()
    entry = entry.with_suffix(".lno")
    entry.write_text(bird("%import signals\n%synth use : signals::color\n"))
    bundled = compile_graph("signals::twice signals::start")
    entry.write_text(bird("%import signals\n%open signals\n%synth use : color\n"))
    assert compile_graph("twice start") == bundled

    # The same imported method can be an ordinary caller or the
    # payload of a refinement. The source fixes which graph is required.
    opened = "%import signals\n%open signals\n"
    ordinary = opened + "%synth use : color -o color\n"
    entry.write_text(bird(ordinary))
    method = compile_graph("step")
    checked = (opened + "%use foundation\n%synth use : refine (color -o color) "
               "(f => eq color (f red) red & eq color (f blue) blue)\n")
    entry.write_text(bird(checked))
    replay(method, reject=True)
    direct = compile_graph("b k => k step <p x => x, refl color blue>")
    helper = compile_graph("b k => k twice <p x => x, refl color blue>")
    entry.write_text(bird(ordinary))
    replay(direct, reject=True)

    # The identity instance makes either helper body satisfy both
    # observations. Only the proof that references twice changes.
    entry.write_text(bird(checked))
    (root / "signals.no").write_text(data + methods.replace("step (step x)", "step x") + local)
    replay(direct)
    replay(helper, reject=True)
    assert compile_graph("b k => k twice <p x => x, refl color blue>") != helper

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    proof, graph, entry = (root / name for name in ("proof", "graph", "main.no"))
    (root / "flags.no").write_text("%data flag : type where\n  high : flag\n")
    (root / "shades.no").write_text("%data hue : type where\n  red : hue\n")
    shades = "%import shades\n"
    paint = "%import paint\n"
    (root / "ops.no").write_text(shades + """%import flags
%data tag : type -> type where
  mark : (0 t : type) -> tag t
%class action a where
  start : a
  emit : shades::hue -> a
  sample : shades::hue
  dye : flags::flag -> a
  through : ((shades::hue -> a) -> a) -> a
  relay : tag (tag a) -o tag (tag a)
  reveal : tag (tag shades::hue) -> a
  withTag : (tag (tag shades::hue) -> a) -> a
""")
    imports = "%import flags\n%import ops\n"

    def provider_for(carrier, value):
        return imports + shades + f"""%instance ops::action {carrier} where
  start = {value}
  emit x = {value}
  sample = shades::red
  dye x = {value}
  through f = {value}
  relay x = x
  reveal x = {value}
  withTag f = {value}
"""

    (root / "paint.no").write_text(provider_for("shades::hue", "shades::red"))
    (root / "ink.no").write_text(paint + provider_for("flags::flag", "flags::high"))
    caller = imports + "%import ink\n"
    goal = "%synth use : flags::flag\n"

    # The declared input of emit fixes the omitted carrier of start.
    # A direct import also permits writing out that same argument.
    entry.write_text(caller + paint + shades + goal)
    explicit = "ops::emit (ops::start {shades::hue})"
    forced = compile_graph(explicit)
    unrelated = compile_graph("ops::emit (ops::sample {shades::hue})")
    constructor = compile_graph("ops::emit shades::red")
    nested = compile_graph("ops::emit (ops::emit ops::start)")
    entry.write_text(caller + paint + goal)
    assert compile_graph("ops::emit ops::start") == forced
    proof.write_text("use = " + explicit + "\n")
    run(rust, "--compile-proof", proof, entry, reject=True)
    proof.unlink()
    replay(constructor, reject=True)

    # The result of sample always has type hue. Matching that result
    # determines nothing about its carrier, unlike the result of start.
    compile_graph("ops::emit (ops::sample {flags::flag})")
    replay(unrelated, reject=True)

    # A call can receive an independently visible operand. If its own
    # carrier was forced, it cannot in turn force a private operand.
    compile_graph("ops::emit (ops::dye flags::high)")
    replay(nested, reject=True)

    # Matching both tag applications fixes the carrier of relay.
    compile_graph("ops::withTag (x => ops::reveal (ops::relay x))")

    # The flag instance alone cannot supply the hidden hue instance.
    entry.write_text(caller + goal)
    compile_graph("ops::start")
    replay(forced, reject=True)

    # Both branches share the same start node. The callback parameter
    # has the type of emit but cannot force a private carrier.
    pair = "%synth use : flags::flag & flags::flag\n"
    entry.write_text(caller + paint + shades + pair)
    shared = compile_graph("<ops::emit ops::start, ops::through (f => ops::emit ops::start)>")
    local = compile_graph("<ops::emit ops::start, ops::through (f => f ops::start)>")
    entry.write_text(caller + paint + pair)
    replay(shared)
    replay(local, reject=True)

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    proof, graph, entry = (root / name for name in ("proof", "graph", "main.no"))
    (root / "flags.no").write_text("%data flag : type where\n  high : flag\n")
    (root / "shades.no").write_text("%data hue : type where\n  red : hue\n")
    (root / "ops.no").write_text("""%import shades
%class action a where
  start : a
  emit : shades::hue -> a
%class show a where
  step : a ⊸ a
seed : {0 a : type}, [action a, show a]. a
seed a = step start
outer : {0 a : type}, [action a, show a]. shades::hue -> a
outer a x = step (emit x)
""")
    common = "%import flags\n%import shades\n%import ops\n"
    (root / "paint.no").write_text(common + """%instance ops::action shades::hue where
  start = shades::red
  emit t = shades::red
%instance ops::action flags::flag where
  start = flags::high
  emit t = flags::high
""")
    (root / "moves.no").write_text(common + """%instance ops::show flags::flag where
  step x = x
%instance ops::show shades::hue where
  step x = x
""")
    # Removing a direct import keeps every declaration reachable through
    # catalog. A caller must import each provider whose evidence it uses.
    (root / "catalog.no").write_text("%import paint\n%import moves\n")
    imports = "%import catalog\n%import flags\n%import ops\n%import moves\n%import paint\n"
    goal = "%synth use : flags::flag\n"
    entry.write_text(imports + goal)
    seed = compile_graph("ops::seed")
    start = compile_graph("ops::start")
    for missing in ("paint", "moves", "ops"):
        entry.write_text(imports.replace(f"%import {missing}\n", "") + goal)
        replay(seed, reject=True)
        replay(start, reject=missing != "moves")

    # Both functions have two evidence binders. Only the immediate
    # carrier of seed is determined by outer's visible operand domain.
    entry.write_text(imports + "%import shades\n" + goal)
    forced = compile_graph("ops::outer (ops::seed {shades::hue})")
    nested = compile_graph("ops::outer (ops::outer ops::seed)")
    named = compile_graph("ops::outer shades::red")
    entry.write_text(imports + goal)
    assert compile_graph("ops::outer ops::seed") == forced
    replay(nested, reject=True)
    replay(named, reject=True)

print("Closed sibling modules passed source replay, private dependency and scope checks")
