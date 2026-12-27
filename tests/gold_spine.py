"""Check LF inhabitation and typing of public graphs with Gold proofs."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


if not __debug__ or len(sys.argv) != 6:
    raise SystemExit("Usage: gold_spine.py NO NO_CHECK NO_LEAN NO_GOLD NO_LEAN_PROJECTION")

no, check, lean, gold, projection = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False, reason=None):
    p = subprocess.run([tool, *args], cwd=root, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=120,
                       umask=0 if args[0] in ("--prove-gold-spine", "--prove-gold-events") else -1)
    assert p.returncode == (1 if reject else 0), (args, p.stdout[:120], p.stderr[:300])
    if reject:
        assert p.stderr and not p.stdout, args
    if reason is not None:
        assert reason in p.stderr, (args, p.stderr[:300])
    return p.stdout


def compile_graph(source, body, *, name=None):
    term.write_text(f"{name or source.stem} = {body}\n")
    dag.write_bytes(run(check, "--compile-proof", term, source))
    term.unlink()
    run(check, "--verify-proof", dag, source)


def opening(source, body, *, name=None):
    compile_graph(source, body, name=name)
    values = run(lean, "--spine-values", dag, source)
    assert values.startswith(b"$values ")
    record.write_bytes(values)
    run(lean, "--link-spine", source, plan, record, dag)
    return values


def issue(source, mode, *, reject=False):
    status = run(projection, "--prove-gold-spine", mode, source, dag, proof, reject=reject)
    assert b"$values" not in status and b"NO-LF-1" not in status, status


def refusals(source):
    # Only the source is literate. The graph stays raw even as graph.lno.
    graph = dag.read_bytes()
    assert b"var 1\n" in graph
    limit = 256 * 1024
    for bad in (b"\xff" + graph[1:], graph[:-1], graph.ljust(limit + 1),
                graph.replace(b"var 1\n", b"var 0\n", 1),
                b"\\begin{code}\n" + graph + b"\\end{code}\n"):
        dag.write_bytes(bad)
        issue(source, "plain", reject=True)
        assert not proof.exists() and not proof.is_symlink()
    dag.write_bytes(graph)

    other = root / "other.lno"
    original = source.read_bytes()
    # A literal proof term is outside the fixed-check grammar.
    # The same graph still passes ordinary LF replay.
    other.write_bytes(original + b">%check 0 : nat\n")
    run(check, "--verify-proof", dag, other)
    run(lean, "--spine-plan", other, reject=True)
    issue(other, "plain", reject=True)
    assert not proof.exists()
    for bad in (b"\xff" + original[1:], original.ljust(limit + 1), original.replace(b"\n\n", b"\n")):
        other.write_bytes(bad)
        issue(other, "padded", reject=True)
        assert not proof.exists() and not proof.is_symlink()
    # Conversely, the LF goal below has a plan. Its eta-short witness
    # typechecks, but the selected spine needs the second lambda.
    other.write_text(">a : type\n>%synth use : 1 f : a -o a, 1 x : a. a\n")
    term.write_text("use = f => f\n")
    dag.write_bytes(run(check, "--compile-proof", term, other))
    term.unlink()
    run(check, "--verify-proof", dag, other)
    run(lean, "--spine-plan", other)
    run(lean, "--spine-values", dag, other, reject=True)
    issue(other, "plain", reject=True)
    assert not proof.exists()
    dag.write_bytes(graph)
    other.unlink()

    proof.write_bytes(b"occupied")
    issue(source, "padded", reject=True)
    assert proof.read_bytes() == b"occupied"
    proof.unlink()
    if os.name == "posix":
        proof.symlink_to("absent")
        issue(source, "plain", reject=True)
        assert proof.is_symlink() and not proof.exists()
        proof.unlink()


def refuse(mode, name, data):
    changed = root / name
    changed.write_bytes(data)
    run(lean, "--spine-plan", changed)  # Still a supported LF obligation.
    run(projection, "--verify-gold-spine", mode, changed, proof, reject=True)
    changed.unlink()


def verify(source, mode, *, claim=b"inhabitation relative to the declared globals"):
    run(gold, "verify", mode, plan, proof)
    plan.unlink()
    assert list(root.iterdir()) == [proof]
    status = run(projection, "--verify-gold-spine", mode, source, proof)
    assert claim in status, status
    assert b"$values" not in status and b"NO-LF-1" not in status, status
    if source.suffix == ".lno":
        # The writer must bind the original prose even on equal-length edits.
        raw = source.read_bytes()
        line = next(row for row in raw.splitlines() if row.strip())
        assert not line.lstrip().startswith((b">", rb"\begin{code}"))
        letter = next(bytes([x]) for x in line if bytes([x]).isalpha())
        changed = raw.replace(letter, letter.swapcase(), 1)
        assert changed != raw and len(changed) == len(raw)
        refuse(mode, "edit.lno", changed)


def exercise(source, mode, left, right, old, new):
    plan.write_bytes(run(lean, "--spine-plan", source))

    # Two valid inhabitants choose different routes on this one plan.
    # Linking to a specific graph checks more than bare inhabitation.
    first = opening(source, left)
    second = opening(source, right)
    assert first != second
    record.write_bytes(first)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    run(lean, "--link-spine", source, plan, record)
    record.unlink()
    public = plan.read_bytes()
    plan.unlink()

    # Lean issues from the second graph, with no plan or values file.
    if source.suffix == ".lno":
        refusals(source)
    assert list(root.iterdir()) == [dag]
    issue(source, "plain")
    assert set(root.iterdir()) == {dag, proof}
    if os.name == "posix":
        assert proof.stat().st_mode & 0o777 == 0o600
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain")

    # Keep a direct Rust writer check for the padded profile, using
    # the first inhabitant of the same literate obligation.
    if mode == "padded":
        proof.unlink()
        plan.write_bytes(public)
        record.write_bytes(first)
        run(gold, "prove", mode, plan, record, proof)
        record.unlink()
        verify(source, mode)
    other = "plain" if mode == "padded" else "padded"
    run(projection, "--verify-gold-spine", other, source, proof, reject=True)

    original = source.read_bytes()
    assert original.rstrip().endswith(old)
    refuse(mode, "changed" + source.suffix, original.rstrip().removesuffix(old) + new + b"\n")
    if source.suffix == ".lno":
        # Even the exact unlit text cannot reuse the literate proof.
        masked = b"\n".join(b" " + row[1:] if row.startswith(b">") else b" " * len(row)
                            for row in original.split(b"\n"))
        refuse(mode, "masked.no", masked)
        bad = root / "bad.lno"
        for data in (original.replace(b"\n\n", b"\n"), b"\xff" + original[1:]):
            bad.write_bytes(data)
            run(lean, "--spine-plan", bad, reject=True)
            run(projection, "--verify-gold-spine", mode, bad, proof, reject=True)
        bad.unlink()
    proof.write_bytes(proof.read_bytes()[:-1])
    run(projection, "--verify-gold-spine", mode, source, proof, reject=True)


def module_spine(directory):
    # The signature is shared by the operation and the caller. A blank
    # sibling lets us vary just the extension while keeping every byte.
    directory.mkdir()
    types = "Two sorts\n\n>a : type\n>b : type\n"
    operation = "%import types\n%open types\njoin : a -o a -o b\nseed : a\n"
    imports = "%import types\n%open types\n%import ops\n%open ops\n"
    goal = "%synth exchange : 1 x y : a. b\n"
    source = directory / "exchange.no"
    (directory / "note.no").write_text("\n")
    (directory / "types.lno").write_text(types)
    (directory / "ops.no").write_text("%import note\n" + operation)
    source.write_text(imports + goal)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    first = opening(source, "x y => join x y")
    left = dag.read_bytes()
    second = opening(source, "x y => join y x")
    assert first != second and dag.read_bytes() != left
    record.write_bytes(first)
    run(lean, "--link-spine", source, plan, record)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)

    # A wrapper cannot grant the caller access to a private operation.
    (directory / "wrapper.no").write_text("%import ops\n")
    source.write_text("%import types\n%open types\n%import wrapper\n" + goal)
    run(lean, "--spine-plan", source, reject=True)
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, record, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    source.write_text(imports + goal)
    (directory / "wrapper.no").unlink()
    record.unlink()
    plan.unlink()

    issue(source, "plain")
    dag.unlink()
    moved = directory.rename(directory.with_name("moved"))
    source = moved / source.name
    assert run(lean, "--spine-plan", source) == public
    plan.write_bytes(public)
    verify(source, "plain")

    def changed():
        assert run(lean, "--spine-plan", source) != public
        run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    def invalid():
        run(lean, "--spine-plan", source, reject=True)
        run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # Keep the entry unchanged. Distinguish edits to an admissible
    # signature from failures to load a unique, acyclic dependency.
    kinds, ops, note = (moved / name for name in ("types.lno", "ops.no", "note.no"))
    kinds.write_text(types.replace("Two", "Any"))
    changed()
    kinds.write_text(types)
    original = ops.read_text()
    for edit in (original.replace("join", "pair"), original.replace("seed : a", "seed : b")):
        ops.write_text(edit)
        changed()
    ops.write_text(original)
    literate = note.rename(note.with_suffix(".lno"))
    changed()
    note.write_text("\n")
    invalid()
    literate.unlink()
    note.unlink()
    invalid()
    note.write_text("%import ops\n")
    invalid()
    note.write_text("\n")
    assert run(lean, "--spine-plan", source) == public


def definitions(directory, *, split):
    # Exercise a single file with ordinary data and an indexed example
    # whose signature and definitions live in separate siblings.
    source = directory / "use.no"
    kind, index = ("nat -> type", " 0") if split else ("type", "")
    token, parcel = "token" + index, "parcel" + index
    data = f"""%data token : {kind} where
  tick : {token}
%data parcel : {kind} where
  pack : {token} -o {token} -o {parcel}
"""
    bodies = f"""keep : {token} -o {token} = x => x
join : {token} -o {token} -o {parcel} = x y => pack (keep x) y
unused : {token} = keep tick
"""
    goal = f"%synth use : 1 x y : {token}. {parcel}\n"
    if split:
        code = "".join(">" + line for line in data.splitlines(True))
        (directory / "datum.lno").write_text("Two data families\n\n" + code)
        imports = "%import datum\n%open datum\n"
        source.write_text(imports + "%import helpers\n%open helpers\n" + goal)

    def install(text):
        if split:
            (directory / "helpers.no").write_text(imports + text)
        else:
            source.write_text(data + text + goal)

    install(bodies)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    direct = opening(source, "x y => pack x y")
    constructor = dag.read_bytes()
    first = opening(source, "x y => join x y")
    second = opening(source, "x y => join y x")
    assert len({direct, first, second}) == 3
    record.write_bytes(first)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    record.write_bytes(second)

    # The new body has the same type. Check the old graph against the
    # new plan so rejection cannot come from a stale public plan alone.
    changed = bodies.replace("pack (keep x) y", "pack (keep y) x")
    install(changed)
    revised = run(lean, "--spine-plan", source)
    assert revised != public
    plan.write_bytes(revised)
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()

    called = dag.read_bytes()
    dag.write_bytes(constructor)
    assert run(lean, "--spine-values", dag, source) == direct
    dag.write_bytes(called)

    # Every definition must check before a proof is supplied, including
    # unused bodies. An arbitrary postulate cannot replace a definition.
    for bad in (bodies.replace("keep tick", "keep pack"),
                bodies.replace("keep tick", "keep later") + f"later : {token} = tick\n",
                bodies.replace("keep tick", "unused"),
                bodies.replace("x => x", "x => tick"),
                bodies.replace(" = x => x", "")):
        install(bad)
        run(lean, "--spine-plan", source, reject=True)
        issue(source, "plain", reject=True)
        assert not proof.exists()
    install(bodies)
    plan.unlink()
    record.unlink()
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain", claim=b"inhabitation from checked data and definitions")
    for edit in (changed, bodies.replace("keep tick", "tick")):
        install(edit)
        assert run(lean, "--spine-plan", source) != public
        run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)


def class_spine(directory):
    source = directory / "advance.no"
    methods = directory / "actions.no"
    provider = directory / "switch.no"
    (directory / "colors.lno").write_text(
        "Signal colors\n\n> %data color : type where\n>   red : color\n>   blue : color\n")
    signature = """%class action a where
  start : a
  step : a -o a
twice : [action A]. A ⊸ A = x => step (step x)
spare : [action A]. A = start
"""
    implementation = """%import colors
%open colors
%import actions
%instance actions::action color where
  start = red
  step x = case x of
    red => blue
    blue => red
"""
    methods.write_text(signature)
    provider.write_text(implementation)
    (directory / "wrapper.no").write_text("%import switch\n")
    imports = "%import colors\n%import actions\n%import switch\n"
    goal = "%synth advance : colors::color -o colors::color\n"
    source.write_text(imports + goal)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    # A caller can be read from the selected class plan itself.
    record.write_bytes(run(lean, "--spine-values", source))
    run(lean, "--link-spine", source, plan, record)
    record.unlink()
    run(projection, "--prove-gold-spine", "plain", source, proof)
    verify(source, "plain", claim=b"inhabitation from checked class instances with coherent dispatch")
    proof.unlink()
    plan.write_bytes(public)

    # A supplied identity still fails without selecting another caller.
    compile_graph(source, "x => x")
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    first = opening(source, "x => actions::step x")
    second = opening(source, "x => actions::twice x")
    assert first != second

    # Changing the import order and opening actions preserves the call.
    called = dag.read_bytes()
    source.write_text("%import switch\n%import actions\n%open actions\n%import colors\n" + goal)
    plan.write_bytes(run(lean, "--spine-plan", source))
    opening(source, "x => twice x")
    assert dag.read_bytes() == called

    # Change only the direct edge to the provider or the class.
    # In either case all three modules remain reachable.
    for indirect in (imports.replace("switch", "wrapper"), imports.replace("%import actions\n", "")):
        source.write_text(indirect + goal)
        run(lean, "--spine-plan", source, reject=True)
        run(lean, "--spine-values", dag, source, reject=True)
        issue(source, "plain", reject=True)
        assert not proof.exists()
    source.write_text(imports + goal)

    # A valid edit to the transition still invalidates this graph.
    provider.write_text(implementation.replace("red => blue", "red => red"))
    run(lean, "--spine-plan", source)
    run(lean, "--spine-values", dag, source, reject=True)
    provider.write_text(implementation.replace("    blue => red\n", ""))
    run(lean, "--spine-plan", source, reject=True)

    # Rust can assume a postulate in the instance. A checked class
    # proof cannot silently turn it into a declared global.
    assumed = implementation.replace("%instance", "assumed : color\n%instance")
    provider.write_text(assumed.replace("start = red", "start = assumed"))
    compile_graph(source, "x => actions::twice x")
    run(lean, "--spine-plan", source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.write_bytes(called)
    provider.write_text(implementation)
    for bad in (signature.replace("step (step x)", "step start"),
                signature.replace("A = start", "A = twice")):
        methods.write_text(bad)
        run(lean, "--spine-plan", source, reject=True)
    methods.write_text(signature)

    plan.unlink()
    record.unlink()
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain", claim=b"inhabitation from checked class instances with coherent dispatch")

    # Both arrow spellings compile to the same graph. The proof
    # still commits to the exact source, including the unused helper.
    for changed in (signature.replace("A ⊸ A", "A -o A"),
                    signature.replace("A = start", "A = step start")):
        methods.write_text(changed)
        revised = run(lean, "--spine-plan", source)
        assert revised != public
        plan.write_bytes(revised)
        opening(source, "x => actions::twice x")
        assert dag.read_bytes() == called
        for path in (plan, record, dag):
            path.unlink()
        run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)


def read_caller(source):
    shown = run(lean, "--spine-proof", record, source)
    assert b"@" not in shown
    term.write_bytes(shown)
    assert run(check, "--compile-proof", term, source) == dag.read_bytes()
    term.unlink()
    return shown


def contextual_dispatch(directory):
    # Both providers are direct. Only paint and ops import shades.
    source = directory / "use.no"
    (directory / "flags.no").write_text("%data flag : type where\n  high : flag\n")
    (directory / "shades.no").write_text("%data hue : type where\n  red : hue\n")
    (directory / "ops.no").write_text("""%import flags
%import shades
%class action a where
  start : a
  echo : flags::flag -> a
  emit : flags::flag -o shades::hue -> a
""")
    imports = "%import flags\n%import ops\n"
    (directory / "paint.no").write_text(imports + """%import shades
%instance ops::action shades::hue where
  start = shades::red
  echo y = shades::red
  emit x h = case x of
    flags::high => shades::red
""")
    (directory / "ink.no").write_text(imports + """%import paint
%instance ops::action flags::flag where
  start = flags::high
  echo y = flags::high
  emit x h = x
""")
    caller = imports + "%import ink\n"
    both = caller + "%import paint\n"
    goal = "%synth use : flags::flag -o flags::flag\n"
    source.write_text(both + goal)

    # To spend x, emit needs a second operand. Its declared domain
    # fixes the private carrier for start or echo.
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    first = opening(source, "x => ops::emit x ops::start")
    second = opening(source, "x => ops::emit x (ops::echo flags::high)")
    assert first != second
    run(lean, "--verify-closed", source, dag)
    # Only the public parent carrier can be printed here. The child
    # must recover its private type from that exact second operand.
    shown = read_caller(source)
    assert b"flags::flag" in shown and b"shades::" not in shown
    record.write_bytes(first)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)

    # The hue instance stays reachable through ink, but only a
    # direct import authorizes the inner call.
    source.write_text(caller + goal)
    run(lean, "--spine-plan", source, reject=True)
    run(lean, "--spine-proof", record, source, reject=True)
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    source.write_text(both + goal)
    issue(source, "plain")
    dag.unlink()
    record.unlink()
    verify(source, "plain", claim=b"inhabitation from checked class instances with coherent dispatch")
    source.write_text(caller + goal)
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # The scalar goal already has a plan over public calls.
    # A checked caller outside that plan cannot select a wider one.
    source.write_text(both + "%synth use : flags::flag\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    assert opening(source, "ops::start") != opening(source, "ops::echo flags::high")
    compile_graph(source, "ops::emit flags::high ops::start")
    run(lean, "--verify-closed", source, dag)
    run(lean, "--spine-values", dag, source, reject=True)


def mixed_source(directory):
    # All three observations select a single shortest caller. The
    # inverse must accept the original bare helper on the same plan.
    source = examples / "winch.lno"
    plan.write_bytes(run(lean, "--spine-plan", source))
    chosen = run(lean, "--spine-values", source)
    assert opening(source, "r k => k reversed <p h => h, <p h => h, p h => h>>",
                   name="test") == chosen
    dag.unlink()
    record.unlink()
    run(projection, "--prove-gold-spine", "plain", source, proof)
    verify(source, "plain", claim=b"proof that one linear LF function satisfies every listed observation")
    proof.unlink()

    # Without a forwarding helper the second sort requires a genuine
    # composition. No operation accepts a lamp as its input.
    source = directory / "use.no"
    decls = """%use foundation
%data switch : type where
  up : switch
  down : switch
%data lamp : type where
  dark : lamp
  bright : lamp
%class change a where toggle : a ⊸ a
%class report a where display : a ⊸ lamp
%instance change switch where
  toggle x = case x of
    up => down
    down => up
%instance report switch where
  display x = case x of
    up => bright
    down => dark
"""
    def goal(tests):
        return decls + f"%synth use : refine (switch ⊸ lamp) (f => {tests})\n"

    source.write_text(goal("eq lamp (f up) dark & eq lamp (f down) bright"))
    plan.write_bytes(run(lean, "--spine-plan", source))
    assert run(lean, "--spine-values", source) == opening(
        source, "r k => k (x => display (toggle x)) <p h => h, p h => h>")
    dag.unlink()
    record.unlink()
    # Equal images for distinct inputs are unreachable for these
    # bijections. Conflicting outputs for a repeated input also fail.
    for tests in ("eq lamp (f up) dark & eq lamp (f down) dark",
                  "eq lamp (f up) dark & eq lamp (f up) bright"):
        source.write_text(goal(tests))
        run(lean, "--spine-plan", source)
        error = b"no permitted nonempty class-function path"
        run(lean, "--spine-values", source, reject=True, reason=error)
        run(lean, "--spine-proof", source, reject=True, reason=error)
        run(projection, "--prove-gold-spine", "plain", source, proof, reject=True, reason=error)
        assert not proof.exists()


def grouped_dispatch(directory):
    # Bare heads and explicit lambdas have separate assignments.
    # The two dictionary arguments of afterFeed stay in source order.
    source = examples / "dispenser.lno"
    plan.write_bytes(run(lean, "--spine-plan", source))
    terms = ("readLamp", "x => readLamp x", "afterFeed", "x => afterFeed x")
    choices = [opening(source, body, name="inspect") for body in terms]
    assert len(set(choices)) == len(terms)
    record.write_bytes(choices[2])
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    issue(source, "plain")
    dag.unlink()
    record.unlink()
    verify(source, "plain", claim=b"inhabitation from checked class instances with ordered dictionary dispatch")
    proof.unlink()
    plan.write_bytes(run(lean, "--spine-plan", source))
    record.write_bytes(run(lean, "--spine-values", source))
    run(lean, "--link-spine", source, plan, record)
    # readLamp alone uses one dictionary. The other bare head needs
    # two, and an explicit application under a lambda adds nodes.
    assert record.read_bytes() == choices[0]
    compile_graph(source, "readLamp", name="inspect")
    assert run(lean, "--spine-proof", source) == read_caller(source)
    dag.unlink()
    record.unlink()
    run(projection, "--prove-gold-spine", "padded", source, proof)
    verify(source, "padded", claim=b"inhabitation from checked class instances with ordered dictionary dispatch")

    # Removing a direct edge leaves the provider reachable through
    # catalog. The initial class still supplies two public choices.
    ops = directory / "ops.no"
    signature = """%data flag : type where
  high : flag
%class initial a where
  start : a
  reset : a
%class advance a where
  step : a ⊸ a
seed : {0 a : type}, [initial a, advance a]. a
seed a = step start
"""
    ops.write_text(signature)
    (directory / "starts.no").write_text(
        "%import ops\n%instance ops::initial ops::flag where\n  start = ops::high\n  reset = ops::high\n")
    (directory / "steps.no").write_text(
        "%import ops\n%instance ops::advance ops::flag where\n  step x = x\n")
    (directory / "catalog.no").write_text("%import starts\n%import steps\n")
    source = directory / "use.no"
    text = "%import catalog\n%import ops\n%import starts\n%import steps\n%synth use : ops::flag\n"
    source.write_text(text)
    plan.write_bytes(run(lean, "--spine-plan", source))
    opening(source, "ops::seed")
    assert b"ops::flag" in read_caller(source)
    source.write_text(text.replace("%import steps\n", ""))
    run(lean, "--spine-plan", source)
    run(lean, "--spine-values", dag, source, reject=True)
    source.write_text(text)
    ops.write_text(signature.replace("[initial a, advance a]", "[advance a, initial a]"))
    plan.write_bytes(run(lean, "--spine-plan", source))
    run(lean, "--spine-values", dag, source, reject=True)
    opening(source, "ops::seed")
    assert b"ops::flag" in read_caller(source)

    # A single constraint can also return a type other than its carrier.
    # A transitive import brings the implementation into the snapshot,
    # but only a direct edge makes it a caller choice.
    ops.write_text("""%data color : type where
  red : color
  blue : color
%data text : type where
  warm : text
  cool : text
%class show a where display : a ⊸ text
""")
    (directory / "show.no").write_text("""%import ops
%instance ops::show ops::color where
  display x = case x of
    ops::red => ops::warm
    ops::blue => ops::cool
""")
    (directory / "catalog.no").write_text("%import show\n")
    imports = "%import ops\n%import catalog\n"
    source.write_text(imports + "%synth use : ops::text\n")
    run(lean, "--spine-plan", source, reject=True)
    run(lean, "--spine-values", source, reject=True)
    visible = imports + "%import show\n"
    source.write_text(visible + "%synth use : ops::text\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    assert opening(source, "ops::display ops::red") != opening(source, "ops::display ops::blue")
    run(lean, "--verify-closed", source, dag)
    source.write_text(visible + "%synth use : ops::color ⊸ ops::text\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    assert opening(source, "ops::display") != opening(source, "x => ops::display x")
    run(lean, "--verify-closed", source, dag)


def mixed_observations(directory):
    # A helper and a composition use the same two classes on two
    # different input states. Only their visible caller choice differs.
    (directory / "device.no").write_text("""%data dispenser : type where
  spare : dispenser
  last : dispenser
  empty : dispenser
%data lamp : type where
  green : lamp
  amber : lamp
  red : lamp
%class feeder a where feed : a ⊸ a
%class panel a where readLamp : a ⊸ lamp
afterFeed : {0 a : type}, [feeder a, panel a]. a ⊸ lamp
afterFeed a x = readLamp (feed x)
""")
    (directory / "provider.no").write_text("""%import device
%open device
%instance feeder dispenser where
  feed x = case x of
    spare => last
    last => empty
    empty => empty
%instance panel dispenser where
  readLamp x = case x of
    spare => green
    last => amber
    empty => red
""")
    (directory / "catalog.no").write_text("%import provider\n")
    source = directory / "use.no"
    imports = "%import device\n%import catalog\n%import provider\n%open device\n%use foundation\n"
    pred = "(f => eq lamp (f last) red & eq lamp (f spare) amber)"
    claim = f"%synth use : refine (dispenser ⊸ lamp) {pred}\n"
    source.write_text(imports + claim)
    plan.write_bytes(run(lean, "--spine-plan", source))
    case = f"pack (dispenser ⊸ lamp) {pred}"
    helper = opening(source, f"{case} afterFeed <refl lamp red, refl lamp amber>")
    # Changing only the erased presentation preserves the route.
    assert opening(source, "r k => k afterFeed <p h => h, refl lamp amber>") == helper
    body = opening(source, "r k => k (x => readLamp (feed x)) <p h => h, p h => h>")
    assert helper != body
    assert b"device::dispenser" in read_caller(source)
    run(lean, "--verify-closed", source, dag)
    record.write_bytes(helper)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)

    # Each equation and the direct provider edge belong to the statement.
    for changed in (imports + claim.replace("spare) amber", "spare) red"),
                    imports.replace("%import provider\n", "") + claim):
        source.write_text(changed)
        run(lean, "--spine-values", dag, source, reject=True)
        issue(source, "plain", reject=True)
        assert not proof.exists()
    source.write_text(imports + claim)
    issue(source, "plain")
    dag.unlink()
    record.unlink()
    verify(source, "plain", claim=b"proof that one linear LF function satisfies every listed observation")
    source.write_text(imports + claim.replace("spare) amber", "spare) red"))
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # A disconnected machine adds only irrelevant states. Its type
    # still occupies real source slots before the dispenser.
    spare = directory / "spare.no"
    other = """%data position : type where
  p0 : position
  p1 : position
  p2 : position
  p3 : position
  p4 : position
  p5 : position
%class wheel a where hold : a ⊸ a
%instance wheel position where hold x = x
"""
    spare.write_text(other)
    added = "%import spare\n" + imports
    source.write_text(added + claim)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    first = opening(source, f"{case} afterFeed <refl lamp red, refl lamp amber>")
    second = opening(source, "r k => k (x => readLamp (feed x)) <p h => h, p h => h>")
    assert first != second
    run(lean, "--verify-closed", source, dag)
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # The original snapshot and the unvisited instance remain binding.
    spare.write_text(other.replace("p5", "p6"))
    assert run(lean, "--spine-plan", source) != public
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    spare.write_text(other.replace("hold x = x", "hold x = p0"))
    run(lean, "--spine-plan", source, reject=True)
    spare.write_text(other)
    source.write_text(added.replace("%import provider\n", "") + claim)
    run(lean, "--spine-values", dag, source, reject=True)
    source.write_text(added + claim.replace("spare) amber", "last) amber"))
    run(lean, "--spine-plan", source)
    run(lean, "--spine-values", source, reject=True, reason=b"no permitted nonempty class-function path")

    # With a single observation the full state table fits by itself.
    # A longer public frame can rule it out before evaluation.
    def wheel(name, stem):
        return (f"%data {name} : type where\n" +
                "".join(f"  {stem}{i} : {name}\n" for i in range(18)))

    spare.write_text(wheel("dial", "d") + wheel("reading", "v") +
                     "%class wheel a where\n  hold : a ⊸ a\n  tell : a ⊸ reading\n"
                     "%instance wheel dial where\n  hold x = x\n  tell x = case x of\n" +
                     "".join(f"    d{i} => v{i}\n" for i in range(18)))
    single = added + claim.replace(" & eq lamp (f spare) amber", "")
    source.write_text(single)
    full = run(lean, "--spine-plan", source)
    plan.write_bytes(full)
    caller = "r k => k afterFeed (p h => h)"
    initial = opening(source, caller)
    original = dag.read_bytes()

    # The same incoming edge count can need more addition cells when
    # several dial positions give one reading. Only the results change.
    wheel_code = spare.read_text()
    shared = wheel_code.replace("d1 => v1", "d1 => v0").replace("d2 => v2", "d2 => v0")
    assert len(shared.encode()) == len(wheel_code.encode())
    spare.write_text(shared)
    folded = run(lean, "--spine-plan", source)
    assert len(folded) < len(full)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    plan.write_bytes(folded)
    opening(source, caller)
    assert dag.read_bytes() == original
    run(lean, "--verify-closed", source, dag)
    spare.write_text(wheel_code)
    plan.write_bytes(full)
    record.write_bytes(initial)

    source.write_text(single + "# " + "⚙" * 600 + "\n")
    compact = run(lean, "--spine-plan", source)
    assert len(compact) < len(full)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    plan.write_bytes(compact)
    opening(source, caller)
    assert dag.read_bytes() == original
    run(lean, "--verify-closed", source, dag)


def constrained(directory):
    source = directory / "findAction.no"
    (directory / "colors.no").write_text("""%data color : type where
  red : color
  green : color
  amber : color
""")
    (directory / "actions.no").write_text("""%class action a where
  start : a
  step : a -o a
twice : [action A]. A ⊸ A = x => step (step x)
""")
    imports = "%import colors\n%open colors\n%import actions\n%open actions\n"
    provider = directory / "provider.no"
    implementation = imports + """%instance action color where
  start = red
  step x = case x of
    red => green
    green => amber
    amber => red
"""
    provider.write_text(implementation)
    (directory / "wrapper.no").write_text("%import provider\n")
    predicate = "f => eq color (f red) amber"
    text = (imports + "%import provider\n%use foundation\n" +
            f"%synth findAction : refine (color -o color) ({predicate})\n")

    def package(body, endpoint="amber"):
        return (f"pack (color -o color) ({predicate}) "
                f"(x => {body}) (refl color {endpoint})")

    source.write_text(text)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    first = opening(source, package("twice x"))
    called = dag.read_bytes()
    second = opening(source, package("step (step x)"))
    assert first != second
    record.write_bytes(first)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)

    # Regroup and rename the predicate binder. Its graph stays the same.
    grouped = "((refine ((color) -o (color))) ((g => (((eq (color)) ((g) (red))) (amber)))))"
    source.write_text(text.split("refine (")[0] + grouped + "\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    opening(source, package("twice x"))
    assert dag.read_bytes() == called
    source.write_text(text)

    # Changing the first transition makes one step sufficient and
    # invalidates the previously reached two-step implementation.
    provider.write_text(implementation.replace("red => green", "red => amber"))
    plan.write_bytes(run(lean, "--spine-plan", source))
    run(lean, "--spine-values", dag, source, reject=True)
    opening(source, package("step x"))
    provider.write_text(implementation)
    record.unlink()
    plan.unlink()

    # Rust permits a definitionally equal endpoint. The checked
    # projection requires the literal public endpoint even in refl.
    compile_graph(source, package("twice x", "(twice red)"))
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.write_bytes(called)
    source.write_text(text.replace("%import provider", "%import wrapper"))
    run(lean, "--spine-plan", source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()

    source.write_text(text)
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    claim = b"proof of an LF function satisfying the checked input/output constraint"
    verify(source, "plain", claim=claim)
    for other in ("f => eq color (f red) green", "f => eq color (f amber) red"):
        source.write_text(text.replace(predicate, other))
        assert run(lean, "--spine-plan", source) != public
        run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # Prove the graph emitted by search itself. Keep the solver's
    # spelling of the function and both erased and visible operands.
    source.write_text(text)
    proof.unlink()
    public = run(lean, "--spine-plan", source)
    dag.write_bytes(run(no, "--proof-graph", source))
    run(check, "--verify-proof", dag, source)
    plan.write_bytes(public)
    record.write_bytes(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, record, dag)
    plan.unlink()
    record.unlink()
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain", claim=claim)


def wide_actions(directory):
    # Many distinct operations preserve the same four states. A path
    # still picks just one edge at each step. Its full assignment must
    # admit a padded proof, even with wide incoming and outgoing sums.
    source = directory / "preserve.no"
    methods = [f"stay{i}" for i in range(64)]
    text = """%use foundation
%data phase : type where
  idle : phase
  ready : phase
  busy : phase
  done : phase
%class actions a where
"""
    text += "".join(f"  {name} : a -o a\n" for name in methods)
    text += "%instance actions phase where\n"
    text += "".join(f"  {name} x = x\n" for name in methods)
    predicate = "f => eq phase (f ready) ready"
    source.write_text(text + f"%synth preserve : refine (phase -o phase) ({predicate})\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    opening(source, f"pack (phase -o phase) ({predicate}) (x => stay42 x) (refl phase ready)")
    run(gold, "prove", "padded", plan, record, proof)
    dag.unlink()
    record.unlink()
    verify(source, "padded", claim=b"proof of an LF function satisfying the checked input/output constraint")


def restore(directory):
    source = directory / "restore.no"
    prefix = """%use foundation
%data gate : type where
  lowered : gate
  raised : gate
%class motion a where
  toggle : a -o a
twice : [motion A]. A ⊸ A = x => toggle (toggle x)
%instance motion gate where
  toggle x = case x of
    lowered => raised
    raised => lowered
"""
    test = "f => eq gate (f lowered) lowered & eq gate (f raised) raised"
    text = prefix + f"%synth restore : refine (gate -o gate) ({test})\n"
    source.write_text(text)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    package = f"pack (gate -o gate) ({test}) "
    explicit = opening(source, package + "twice <refl gate lowered, refl gate raised>")
    mixed = opening(source, package + "twice <p h => h, refl gate raised>")
    assert explicit == mixed

    # Keep the caller and both introductions. Only exchange the two
    # children of its erased proof, which have different endpoints.
    header, *rows, bind = dag.read_text().splitlines()
    application = rows[int(bind.split()[-1])]
    pair = int(application.split()[-1])
    op, first, second = rows[pair].split()
    assert op == "pair" and first != second
    rows[pair] = f"pair {second} {first}"
    dag.write_text("\n".join([header, *rows, bind, ""]))
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    chain = opening(source, "b k => k (x => toggle (toggle x)) <refl gate lowered, p h => h>")
    assert chain != mixed
    record.write_bytes(mixed)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)

    # Ordinary LF also admits the empty path. Discover the decoder's
    # callers independently of which one it happens to return first.
    reachable = {run(no, "--range", "--bits", row.split()[0], "--proof-graph", source)
                 for row in run(no, "--bit-depth", "13", source).splitlines()
                 if b") restore = " in row}
    compile_graph(source, "b k => k (x => x) <p h => h, p h => h>")
    assert dag.read_bytes() in reachable
    run(lean, "--spine-values", dag, source, reject=True)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()

    # The source-only search chooses a nonempty path. Require its exact
    # rendered graph to be reachable and issue from that graph.
    record.write_bytes(run(lean, "--spine-values", source))
    term.write_bytes(run(lean, "--spine-proof", source))
    dag.write_bytes(run(check, "--compile-proof", term, source))
    term.unlink()
    assert dag.read_bytes() in reachable
    run(check, "--verify-proof", dag, source)
    assert run(lean, "--spine-values", dag, source) == record.read_bytes()
    run(lean, "--link-spine", source, plan, record, dag)
    record.unlink()
    plan.unlink()
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain", claim=b"proof of an LF function satisfying the checked input/output constraint")
    source.write_text(text.replace("(f raised) raised", "(f raised) lowered"))
    assert run(lean, "--spine-plan", source) != public
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # Reset merges both inputs. The empty path would satisfy the
    # first goal, but every nonempty path sends raised to lowered.
    proof.unlink()
    reset = text.replace("lowered => raised", "lowered => lowered")
    conflict = text.replace("(f raised) raised", "(f lowered) raised")
    for impossible in (reset, conflict):
        source.write_text(impossible)
        run(lean, "--spine-plan", source)
        run(lean, "--spine-values", source, reject=True)
        run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
        assert not proof.exists()

    # The partial goal needs a single observation. A supplied identity
    # still fails projection even though search can solve this source.
    source.write_text(reset.replace(" & eq gate (f raised) raised", ""))
    compile_graph(source, "b k => k (x => x) (p h => h)")
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.unlink()
    assert not list(root.iterdir())
    status = run(projection, "--prove-gold-spine", "plain", source, proof)
    assert b"$values" not in status and b"NO-LF-1" not in status, status
    plan.write_bytes(run(lean, "--spine-plan", source))
    claim = b"proof of an LF function satisfying the checked input/output constraint"
    verify(source, "plain", claim=claim)
    source.write_text(text)
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)


def linear_cover(directory):
    source = directory / "collect.no"
    goal = "%synth collect : (nat -o nat) -o (nat -o nat) -o nat -o nat -o receipt\n"
    short = "receipt : type\nshort : int -o receipt\n"
    source.write_text(short + goal)
    run(lean, "--spine-plan", source)
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()

    # A solution exists, but a supplied nested call lies outside
    # this plan. It must fail without falling back to search.
    source.write_text(short + "pay : int -o int -o receipt\n" + goal)
    compile_graph(source, "f g x y => pay (f (g x)) y")
    run(lean, "--verify-relative", source, dag)
    issue(source, "plain", reject=True)
    dag.unlink()
    assert not list(root.iterdir())
    status = run(projection, "--prove-gold-spine", "plain", source, proof)
    assert b"$values" not in status and b"NO-LF-1" not in status
    plan.write_bytes(run(lean, "--spine-plan", source))
    verify(source, "plain")
    refuse("plain", "short.no", (short + goal).encode())


def ground_choice(directory):
    source = directory / "offer.no"
    source.write_text("""token : type
bundle : type
first : token
second : token
more : token -o token
combine : {1 x : token} -> token -> bundle
finish : bundle -o void
%synth offer : void
""")
    public = run(lean, "--spine-plan", source)
    compile_graph(source, "finish (combine {more first} second)")
    run(lean, "--verify-relative", source, dag)
    issue(source, "plain", reject=True)
    assert not proof.exists()

    # Supply a nondefault caller, then let the writer solve from
    # source alone. Either proof verifies against the same public plan.
    compile_graph(source, "finish (combine {second} first)")
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain")
    proof.unlink()
    run(projection, "--prove-gold-spine", "padded", source, proof)
    plan.write_bytes(public)
    verify(source, "padded")
    refuse("padded", "edited.no", source.read_bytes() + b"# other statement\n")


def linear_tree(directory):
    source = directory / "assign.no"
    rules = """a : type
b : type
flex : type
bundle : type
red : a -o flex
blue : b -o flex
take : flex -o a -o a -o bundle
finish : bundle -o void
"""
    # Each slot can be reached separately, but the last two
    # positions compete for the only input of type a.
    source.write_text(rules + "%synth assign : a -o b -o b -o void\n")
    run(lean, "--spine-plan", source)
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()

    source.write_text(rules + "%synth assign : a -o a -o b -o void\n")
    public = run(lean, "--spine-plan", source)
    run(projection, "--prove-gold-spine", "plain", source, proof)
    plan.write_bytes(public)
    verify(source, "plain")
    proof.unlink()

    compile_graph(source, "x y z => finish (take (blue z) x y)")
    issue(source, "padded")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "padded")


def legacy_choice(directory):
    # The ordinary proof reader can use the selected pair rule
    # without a graph. Verification still uses the original source.
    source = examples / "swap.no"
    run(projection, "--prove-gold-spine", "plain", source, proof)
    plan.write_bytes(run(lean, "--spine-plan", source))
    verify(source, "plain")
    refuse("plain", "renamed.no", source.read_bytes().replace(b"%synth swap", b"%synth flip"))
    proof.unlink()

    # The first operand consumes the local input. Either global can
    # fill the reusable position. Both graphs keep the original plan.
    source = directory / "post.no"
    source.write_text("a : type\nb : type\nc : type\nx : b\ny : b\n"
                      "use : a -o b -> c\n%synth post : a -o c\n")
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    options = {opening(source, "v => use v " + name) for name in ("x", "y")}
    assert len(options) == 2 and run(lean, "--spine-values", source) in options
    record.unlink()
    plan.unlink()
    dag.write_bytes(dag.read_bytes()[:-1])
    issue(source, "plain", reject=True)
    dag.unlink()
    assert not list(root.iterdir())
    status = run(projection, "--prove-gold-spine", "plain", source, proof)
    assert b"$values" not in status and b"NO-LF-1" not in status
    plan.write_bytes(public)
    verify(source, "plain")
    refuse("plain", "other.no", source.read_bytes() + b"# different source\n")

    # The original rank can represent a wide caller without expanding
    # a separate alternative for each seed at every position.
    proof.unlink()
    source.write_text("a : type\nb : type\n" +
                      "".join(f"seed{i} : a\n" for i in range(128)) +
                      "fill : " + "a -o " * 24 + "b\n%synth post : b\n")
    public = run(lean, "--spine-plan", source)
    record.write_bytes(run(lean, "--spine-values", source))
    term.write_bytes(run(lean, "--spine-proof", source))
    assert run(lean, "--spine-proof", record, source) == term.read_bytes()
    dag.write_bytes(run(check, "--compile-proof", term, source))
    assert run(lean, "--spine-values", dag, source) == record.read_bytes()
    plan.write_bytes(public)
    run(lean, "--link-spine", source, plan, record, dag)
    for path in (term, dag, record, plan):
        path.unlink()
    for mode in ("plain", "padded"):
        run(projection, "--prove-gold-spine", mode, source, proof)
        plan.write_bytes(public)
        verify(source, mode)
        proof.unlink()

    # A supplied caller still fixes every argument independently.
    plan.write_bytes(public)
    opening(source, "fill " + " ".join(f"seed{i}" for i in range(24)))
    term.write_bytes(run(lean, "--spine-proof", record, source))
    assert run(check, "--compile-proof", term, source) == dag.read_bytes()
    for path in (term, record, plan):
        path.unlink()
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain")

    # A proposal with a local head still opens the original exchange
    # plan. Verify the proof with both independent readers.
    proof.unlink()
    source = examples / "exchange.no"
    public = run(lean, "--spine-plan", source)
    run(projection, "--prove-gold-spine", "padded", source, proof)
    plan.write_bytes(public)
    verify(source, "padded")

    # A literal index is enough for a checked assignment. The writer
    # must not depend on spelling its caller in the display grammar.
    proof.unlink()
    source = directory / "literal.no"
    source.write_text("p : nat -> type\nq : nat -> type\nf : 1 n : nat. p n\n"
                      "k : {0 i : nat}. p i -o p i -o q i\n%synth use : p 3 -o q 3\n")
    public = run(lean, "--spine-plan", source)
    run(projection, "--prove-gold-spine", "plain", source, proof)
    plan.write_bytes(public)
    verify(source, "plain")


def wide_choice(directory):
    # Eight choices at each of 85 positions give 2^255 drawings,
    # plus one blank. The rank and its complement need padded lowering.
    source = directory / "swatch.no"
    colors = [f"tile{i}" for i in range(8)]
    width = 85
    text = ("p : nat -> type\nq : nat -> type\nblank : q 1\n"
            + "".join(f"{name} : p 1\n" for name in colors)
            + "draw : " + "p 1 -o " * width + "q 1\n%synth swatch : q 1\n")
    source.write_text(text)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    blank = opening(source, "blank")
    solid = opening(source, "draw " + " ".join([colors[-1]] * width))
    tiles = (colors[i % len(colors)] for i in range(width))
    drawing = opening(source, "draw " + " ".join(tiles))
    assert len({blank, solid, drawing}) == 3
    assert max(map(int, drawing.split()[1:])).bit_length() > 253
    record.write_bytes(blank)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)

    # A different result index gives another admissible goal, but
    # neither the original graph nor its proof may cross to it.
    changed = text.replace("q 1", "q 2")
    source.write_text(changed)
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "padded", reject=True)
    assert not proof.exists()
    source.write_text(text)
    record.write_bytes(drawing)
    run(gold, "prove", "padded", plan, record, proof)
    record.unlink()
    dag.unlink()
    verify(source, "padded")
    refuse("padded", "changed.no", changed.encode())


def event_proofs():
    source = root / "take.no"
    rows = root / "events"
    text = """a : type
b : type
c : type
combine : a -> b -o c
%synth take : a -> a -> b -o c
"""
    source.write_text(text)

    def trace(slot):
        compile_graph(source, f"x y z => combine {slot} z")
        events = run(check, "--events", dag, source)
        rows.write_bytes(events)
        words = run(lean, "--event-values", rows, dag, source)
        return dag.read_bytes(), events, words, run(lean, "--event-plan", dag, source)

    # The two unrestricted lookups have identical arithmetic openings.
    # Each proof must still bind the exact public graph.
    other, crossed, same, alternate = trace("y")
    graph, events, words, public = trace("x")
    assert words == same and graph != other and events != crossed and public != alternate

    # Make the linear binder unrestricted in the rows alone.
    fields = [line.split() for line in events.splitlines()]
    live = next(row for row in fields if row[0] == b"bind" and row[5] == b"1")
    live[5] = b"2"
    edited = b"".join(b" ".join(row) + b"\n" for row in fields)
    for invalid in (crossed, edited):
        rows.write_bytes(invalid)
        run(projection, "--prove-gold-events", "plain", dag, source, rows, proof,
            reject=True, reason=b"LF event assignment")
        assert not proof.exists()

    rows.write_bytes(events)
    proof.write_bytes(b"occupied")
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof,
        reject=True, reason=b"already exists")
    assert proof.read_bytes() == b"occupied"
    proof.unlink()

    claim = b"typing and linear usage of the supplied LF graph relative to the declared globals"
    for mode, wrong in (("plain", "padded"), ("padded", "plain")):
        rows.write_bytes(events)
        status = run(projection, "--prove-gold-events", mode, dag, source, rows, proof)
        assert b"$values" not in status and b"NO-EVENTS-2" not in status, status
        if os.name == "posix":
            assert proof.stat().st_mode & 0o777 == 0o600
        rows.unlink()
        plan.write_bytes(public)
        run(gold, "verify", mode, plan, proof)
        plan.unlink()
        assert set(root.iterdir()) == {source, dag, proof}
        verify_args = (dag, source, proof)
        status = run(projection, "--verify-gold-events", mode, *verify_args)
        assert claim in status and b"$values" not in status and b"NO-EVENTS-2" not in status, status
        run(projection, "--verify-gold-events", wrong, *verify_args, reject=True)
        dag.write_bytes(other)
        run(projection, "--verify-gold-events", mode, *verify_args, reject=True)
        dag.write_bytes(graph)
        source.write_text(text.replace("a -> a -> b -o c", "a -> a -> b -> c"))
        run(projection, "--verify-gold-events", mode, *verify_args, reject=True)
        source.write_text(text)
        proof.unlink()


def factored_packet(source):
    # Select a late stamp and a different seal. The source alone must
    # determine the plan checked by the proof recipient.
    source.write_text("tag : type\nred : tag\nblue : tag\nstamp : tag -> type\n"
                      "seal : tag -> type\npacket : tag -> type\n"
                      "send : (0 t : tag) -> stamp t -o seal t -o packet t\n" +
                      "".join(f"s{i} : stamp red\nk{i} : seal red\n" for i in range(96)) +
                      "%synth item : tag\n%query packet item\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    term.write_text("item = red\n%check (send red s95 k0) : (packet item)\n")
    dag.write_bytes(run(check, "--compile-proof", term, source))
    term.unlink()
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=b"simultaneous LF inhabitation")


with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, proof = (
        root / path for path in ("plan", "term", "graph.lno", "proof.lno"))
    factored_packet(Path(public) / "packet.no")


def open_pattern(source):
    facts = """a : type
x : a
y : a
pair : a -> a -> type
cross : pair x y
both : pair x x
again : pair x x
other : pair y y
"""
    claim = b"simultaneous LF inhabitation in source order relative to the declared globals"

    def graph(text):
        term.write_text(text)
        dag.write_bytes(run(check, "--compile-proof", term, source))
        term.unlink()
        run(lean, "--verify-relative", source, dag)

    # Different answers and different proofs of one answer all matter.
    source.write_text(facts + "%query pair X X\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    choices = []
    for name, x in (("both", "x"), ("again", "x"), ("other", "y")):
        graph(f"%check {name} : (pair {x} {x})\n")
        choices.append(run(lean, "--spine-values", dag, source))
    assert len(set(choices)) == 3
    record.write_bytes(choices[0])
    run(lean, "--link-spine", source, plan, record)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    record.unlink()
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=claim)
    refuse("plain", source.name, (facts + "%query pair _ _\n").encode())
    proof.unlink()

    # An open answer can require applying a function to a named
    # argument. Use the graph that Rust found and the source-only writer.
    rules = """a : type
x : a
y : a
p : a -> type
q : a -> type
px : p x
py : p y
mx : p x -o q x
my : p y -o q y
%query q X
"""
    source.write_text(rules)
    public = run(lean, "--spine-plan", source)
    dag.write_bytes(run(no, "--proof-graph", source))
    run(check, "--verify-proof", dag, source)
    for supplied in (True, False):
        if supplied:
            issue(source, "plain")
            dag.unlink()
        else:
            run(projection, "--prove-gold-spine", "plain", source, proof)
        plan.write_bytes(public)
        verify(source, "plain", claim=claim)
        proof.unlink()

    # There is still a function and an argument, but their indices
    # disagree. A query result alone cannot justify the application.
    source.write_text(rules.replace("px : p x\n", "").replace("my : p y -o q y\n", ""))
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()

    # Both graphs pass LF replay and have identical proof terms. The
    # planner takes the captured operand from the type of the named fact.
    source.write_text(facts + "%synth pick : a\n%query pair pick X\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    graph("pick = x\n%check both : (pair pick x)\n")
    record.write_bytes(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, record, dag)
    graph("pick = x\n%check both : (pair pick pick)\n")
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    dag.unlink()
    record.unlink()
    run(projection, "--prove-gold-spine", "padded", source, proof)
    verify(source, "padded", claim=claim)
    proof.unlink()

    # One proof can witness either goal when first = x. The exact
    # goal still matters for linking, even after LF conversion.
    subject = """a : type
x : a
y : a
p : a -> a -> type
%synth first : a
w : p first x
%query p X X
"""
    source.write_text(subject)
    public = run(lean, "--spine-plan", source)
    choices = []
    for actual in ("p first x", "p first first"):
        graph(f"first = x\n%check w : ({actual})\n")
        choices.append((dag.read_bytes(), run(lean, "--spine-values", dag, source)))
        plan.write_bytes(public)
        issue(source, "plain")
        dag.unlink()
        verify(source, "plain", claim=claim)
        proof.unlink()
    assert choices[0][1] != choices[1][1]
    plan.write_bytes(public)
    for submitted, values in choices:
        dag.write_bytes(submitted)
        for _, candidate in choices:
            record.write_bytes(candidate)
            run(lean, "--link-spine", source, plan, record, dag, reject=candidate != values)

    # The same declaration admits first = y with independent holes.
    # The equality fails for y even though choosing x would succeed.
    source.write_text(subject.replace("X X", "_ _"))
    graph("first = y\n%check w : (p first x)\n")
    bad = dag.read_bytes()
    assert bad.count(b"query (p %0 %1)") == 1
    dag.write_bytes(bad.replace(b"query (p %0 %1)", b"query (p %0 %0)"))
    source.write_text(subject)
    run(lean, "--verify-relative", source, dag, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()


with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    open_pattern(Path(public) / "pattern.no")


def terminal_goals(source):
    facts = """a : type
x : a
y : a
p : a -> type
q : a -> type
px : p x
py : p y
alt : p y
qy : q y
"""
    claim = b"simultaneous LF inhabitation in source order relative to the declared globals"

    # No numeric name is available. A solution must bind n to the
    # numeral in the fact, and changing it changes the public statement.
    literal = "p : nat -> type\npy : p 1\n%synth n : nat\n%query p n\n"
    source.write_text(literal)
    plan.write_bytes(run(lean, "--spine-plan", source))
    run(projection, "--prove-gold-spine", "plain", source, proof)
    verify(source, "plain", claim=claim)
    refuse("plain", source.name, literal.replace("p 1", "p 2").encode())
    proof.unlink()

    # A graph can use a literal operand and an earlier proof binding
    # together. Source-only issuance must use the very same public plan.
    code = ("p : nat -> type\nq : nat -> type\none : p 1\n"
            "use : (0 i : nat) -> p i -o q i\n"
            "%synth n : nat\n%synth t : p n\n%query q n\n")
    source.write_text(code)
    public = run(lean, "--spine-plan", source)
    term.write_text("n = 1\nt = one\n%check (use 1 t) : (q n)\n")
    dag.write_bytes(run(check, "--compile-proof", term, source))
    term.unlink()
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(public)
    verify(source, "plain", claim=claim)
    refuse("plain", source.name, code.replace("query q n", "query q 1").encode())
    proof.unlink()
    run(projection, "--prove-gold-spine", "padded", source, proof)
    plan.write_bytes(public)
    verify(source, "padded", claim=claim)
    proof.unlink()

    def checked_solution():
        shown = run(lean, "--spine-proof", source)
        term.write_bytes(shown)
        run(check, "--verify-proof", term, source)
        term.unlink()
        return shown

    def graph_and_search(text, changed, *, binding=None, chosen=(), search_mode="plain"):
        source.write_text(text)
        public = run(lean, "--spine-plan", source)
        graph = run(no, "--proof-graph", source)
        dag.write_bytes(graph)
        run(check, "--verify-proof", dag, source)
        if chosen:
            # Reopen the ordinary graph, including fresh endpoints.
            # The marked caller must still issue on the same plan.
            run(lean, "--verify-relative", source, dag)
            record.write_bytes(run(lean, "--spine-values", dag, source))
            read_caller(source)
            record.unlink()
            issue(source, "plain")
            dag.unlink()
            plan.write_bytes(public)
            verify(source, "plain", claim=claim)
            proof.unlink()
            rows = run(no, "--bit-depth", "8", source).splitlines()
            bits, = [row.split()[0] for i, row in enumerate(rows)
                     if row.endswith(b") " + chosen[0]) and
                     tuple(rows[i+1:i+len(chosen)]) == chosen[1:]]
            graph = run(no, "--range", "--bits", bits, "--proof-graph", source)
            dag.write_bytes(graph)
            run(check, "--verify-proof", dag, source)
        record.write_bytes(run(lean, "--spine-values", dag, source))
        projected = read_caller(source)
        assert tuple(projected.splitlines()[:len(chosen)]) == chosen
        record.unlink()
        issue(source, "plain")
        dag.unlink()
        plan.write_bytes(public)
        verify(source, "plain", claim=claim)
        refuse("plain", source.name, changed.encode())
        proof.unlink()
        solved = checked_solution()
        if binding is not None:
            assert projected.splitlines()[0] == solved.splitlines()[0] == binding
        run(projection, "--prove-gold-spine", search_mode, source, proof)
        plan.write_bytes(public)
        verify(source, search_mode, claim=claim)
        proof.unlink()
        return graph

    # One binding needs both a hidden index and an erased callback.
    # The two keys agree in type and usage, but the public graphs differ.
    single = ("u : type\nx : u\np : u -> type\nkey : p x\nalt : p x\ntoken : type\n"
              "lift : {0 i : u}, {0 f : u -o u}. p i -> token\n%synth t : token\n")
    graph_and_search(single, single.replace("alt :", "spare :"))
    compile_graph(source, "lift {x} {z => z} key", name="t")
    graph = dag.read_bytes()
    events = run(check, "--events", dag, source)
    compile_graph(source, "lift {x} {z => z} alt", name="t")
    assert graph != dag.read_bytes() and events == run(check, "--events", dag, source)
    rows = root / "events"
    rows.write_bytes(events)
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof)
    args = ("--verify-gold-events", "plain", dag, source, proof)
    run(projection, *args)
    dag.write_bytes(graph)
    run(lean, "--verify-events", rows, dag, source)
    rows.unlink()
    run(projection, *args, reject=True)
    proof.unlink()

    # A direct inhabitant gives the existing planner priority. The
    # old graph must keep its original single-goal proof statement.
    source.write_text(single.replace("%synth t", "ok : token\n%synth t"))
    plan.write_bytes(run(lean, "--spine-plan", source))
    compile_graph(source, "ok", name="t")
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=b"proof of inhabitation relative to the declared globals")
    proof.unlink()

    # The identity callback and its tag must agree on the hidden type.
    # Changing the result to u admits ku instead of kv on a different plan.
    callback = """u : type
v : type
token : type
tag : type -> type
lift : {0 a : type}. (a -o v) -> tag a -> token
ku : tag u
kv : tag v
%query token
"""
    graph_and_search(callback, callback.replace("a -o v", "a -o u"))

    # With only tags for u, the local argument cannot supply a v.
    source.write_text(callback.replace("kv : tag v", "kv : tag u"))
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()

    # The arithmetic premise and a linear callback must be discharged
    # together, also when the query follows a synthesized declaration.
    mixed = """u : type
start : type
go : start
token : type
lift : (u -o u) -> token
win : type
join : lt 1 2 -> token -> win
%query win
"""
    prefixed = "flag:type\nyes:flag\n%synth permit:flag\n" + mixed
    graph = graph_and_search(mixed, mixed.replace("lt 1 2", "lt 0 2"))
    graph_and_search(prefixed, prefixed.replace("%query win", "%query start"))

    # A false premise has no decision. Even with another valid proof
    # available, a supplied decision for the false goal must fail.
    false_goal = mixed.replace("lt 1 2", "lt 3 2")
    source.write_text(false_goal)
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()
    source.write_text(false_goal.replace("%query win", "fallback : win\n%query win"))
    checked_solution()
    assert b"num 1\n" in graph and b"decide\n" in graph
    dag.write_bytes(graph.replace(b"num 1\n", b"num 3\n"))
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.unlink()

    # Only 2 has a mark and is greater than 1. Check the decision
    # as an earlier binding and as a proof operand.
    natural = ("mark : nat -> type\none : mark 1\ntwo : mark 2\n"
               "q : nat -> type\n%synth n : nat\n")
    bound = natural + "%synth test : lt 1 n\n%query mark n\n"
    applied = natural + "accept : lt 1 n -> q n\n%query q n\n"
    graph_and_search(bound, bound.replace("lt 1 n", "lt 0 n"), binding=b"n = 2")
    graph_and_search(applied, applied.replace("%query q n", "%query mark n"), chosen=(b"n = 2",))

    # Both inputs are earlier choices. The reversed inequality is
    # solvable too, but exchanging the values invalidates this decision.
    paired = natural + "%synth m : nat\naccept : lt n m -> q m\n%query q m\n"
    graph = graph_and_search(paired, paired.replace("lt n m", "lt m n"),
                             chosen=(b"n = 1", b"m = 2"), search_mode="padded")
    swap = {b"num 1\n": b"num 2\n", b"num 2\n": b"num 1\n"}
    dag.write_bytes(b"".join(swap.get(line, line) for line in graph.splitlines(True)))
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.unlink()

    # Here decide is itself the terminal proof. Of the two marked
    # values, only 2 exceeds 1.
    direct = natural + "%query lt 1 n\n"
    graph_and_search(direct, direct.replace("lt 1 n", "lt n 2"), chosen=(b"n = 2",))

    # The comparison constrains only the branch that uses accept.
    # The record for skip must fail against the graph for accept.
    source.write_text(applied.replace("%synth n", "skip : q 0\n%synth n"))
    plan.write_bytes(run(lean, "--spine-plan", source))
    for n, answer in ((0, "skip"), (2, "(accept decide)")):
        term.write_text(f"n = {n}\n%check {answer} : (q n)\n")
        dag.write_bytes(run(check, "--compile-proof", term, source))
        term.unlink()
        if n == 2:
            run(lean, "--link-spine", source, plan, record, dag, reject=True)
        record.write_bytes(run(lean, "--spine-values", dag, source))
        run(lean, "--link-spine", source, plan, record, dag)
        read_caller(source)
    record.unlink()
    plan.unlink()

    # Changing the earlier result alone invalidates the decision.
    # Reject the graph even though skip proves q 0.
    graph = dag.read_bytes()
    assert b"num 2\n" in graph
    dag.write_bytes(graph.replace(b"num 2\n", b"num 0\n"))
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.unlink()

    # Both the captured operand and the fixed query literal belong
    # to the statement. Exercise the largest supported natural.
    def numerals(value):
        return (f"cell : nat -> nat -> type\nfirst : cell 0 {value}\n"
                f"%query cell 0 N\n%query cell 0 {value}\n")

    top = (1 << 256) - 1
    graph_and_search(numerals(top), numerals(top - 1))
    for value in (top + 1, "01"):
        source.write_text(numerals(value))
        run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
        assert not proof.exists()

    # The claim binds the ground query. Either proof of p y can supply it.
    source.write_text(facts + "%query p y\n")
    plan.write_bytes(run(lean, "--spine-plan", source))
    values = []
    for name in ("py", "alt"):
        term.write_text(f"%check {name} : (p y)\n")
        dag.write_bytes(run(check, "--compile-proof", term, source))
        term.unlink()
        values.append(run(lean, "--spine-values", dag, source))
    assert values[0] != values[1]
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=claim)
    refuse("plain", source.name, (facts + "%query p x\n").encode())
    proof.unlink()

    # Both terminal goals refer to the same binding. Changing the last
    # query in a supplied graph must not trigger a replacement search.
    mixed = facts + "%synth item : a\n%query p item\n%query q item\n"
    source.write_text(mixed)
    graph = run(no, "--proof-graph", source)
    assert b"query (q (item))" in graph
    dag.write_bytes(graph.replace(b"query (q (item))", b"query (p (item))"))
    issue(source, "padded", reject=True)
    assert not proof.exists()
    dag.write_bytes(graph)
    plan.write_bytes(run(lean, "--spine-plan", source))
    record.write_bytes(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, record, dag)
    dag.unlink()
    record.unlink()
    run(projection, "--prove-gold-spine", "padded", source, proof)
    verify(source, "padded", claim=claim)
    proof.unlink()

    # Each query has a witness, but they need different choices of item.
    source.write_text(mixed.replace("py : p y\nalt : p y\n", ""))
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()

    # Relative replay can follow item through middle to y. A record
    # for item = y must still open to that exact proof term.
    source.write_text("""a : type
x : a
y : a
p : a -> type
py : p y
%synth middle : a
%synth item : a
r : (0 u : a) -> p u -> type
fact : r y py
%query r item py
""")
    plan.write_bytes(run(lean, "--spine-plan", source))

    def choose_item(middle, item):
        term.write_text(f"middle = {middle}\nitem = {item}\n%check fact : (r item py)\n")
        dag.write_bytes(run(check, "--compile-proof", term, source))
        term.unlink()
        run(lean, "--verify-relative", source, dag)

    choose_item("y", "y")
    record.write_bytes(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, record, dag)
    read_caller(source)
    choose_item("y", "middle")
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    record.write_bytes(run(lean, "--spine-values", dag, source))
    run(lean, "--link-spine", source, plan, record, dag)
    read_caller(source)
    record.unlink()
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=claim)
    proof.unlink()
    plan.write_bytes(run(lean, "--spine-plan", source))

    # Both projections have type a, but only the first makes py an
    # inhabitant of p item. A supplied failure cannot trigger search.
    choose_item("fst <y,x>", "middle")
    dag.write_bytes(dag.read_bytes().replace(b"\nfst ", b"\nsnd "))
    run(lean, "--verify-relative", source, dag, reject=True)
    run(lean, "--spine-values", dag, source, reject=True)
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.unlink()
    run(projection, "--prove-gold-spine", "plain", source, proof)
    verify(source, "plain", claim=claim)
    proof.unlink()


with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    terminal_goals(Path(public) / "query.no")


def binding_sequence(source):
    # Distinct proofs of p x share an index. The last two choices must
    # still agree on the actual term assigned to item.
    code = """a : type
x : a
y : a
p : a -> type
q : a -> type
px : p x
again : p x
py : p y
qx : q x
qy : q y
%synth item : a
%synth token : p item
%synth receipt : q item
"""
    source.write_text(code)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    records = []
    for item, token in [("x", "px"), ("x", "again"), ("y", "py")]:
        term.write_text(f"item = {item}\ntoken = {token}\nreceipt = q{item}\n")
        dag.write_bytes(run(check, "--compile-proof", term, source))
        term.unlink()
        run(check, "--verify-proof", dag, source)
        values = run(lean, "--spine-values", dag, source)
        record.write_bytes(values)
        run(lean, "--link-spine", source, plan, record, dag)
        records.append(values)
    assert len(set(records)) == 3
    record.write_bytes(records[0])
    run(lean, "--link-spine", source, plan, record)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    record.unlink()

    # A supplied graph with a mismatched last binding cannot trigger
    # fallback to search, even though the public source is solvable.
    graph = dag.read_bytes()
    assert b"bind receipt " in graph
    dag.write_bytes(graph.replace(b"bind receipt ", b"bind wrong "))
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.write_bytes(graph)
    claim = b"simultaneous LF inhabitation in source order relative to the declared globals"
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=claim)
    refuse("plain", source.name, code.replace("again", "other").encode())
    proof.unlink()

    # Source-only issuance uses exactly the same public statement.
    run(projection, "--prove-gold-spine", "padded", source, proof)
    plan.write_bytes(public)
    verify(source, "padded", claim=claim)
    proof.unlink()

    # The schedule parses, but the final family operand has the wrong
    # type. Refuse before trying to open either missing private input.
    source.write_text(code.replace("receipt : q item", "receipt : q token"))
    reason = b"unsupported or oversized LF binding sequence"
    run(projection, "--prove-gold-spine", "plain", source, dag, proof,
        reject=True, reason=reason)
    run(projection, "--verify-gold-spine", "plain", source, proof,
        reject=True, reason=reason)
    assert not proof.exists()

    conflict = code.replace("py : p y\nqx : q x\n", "")
    source.write_text(conflict)
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()

    # A fixed comparison constrains both earlier fills. Moving it
    # across the ticket preserves the witness but changes its scope.
    prefix = ("mark : nat -> type\none : mark 1\ntwo : mark 2\n"
              "%synth n : nat\n%synth m : nat\n")
    ticket = "%synth ticket : mark n\n"
    later = "%check decide : lt n m\n"
    source.write_text(prefix + ticket + later)
    term.write_text("n = 1\nm = 2\nticket = one\n")
    graph = run(check, "--compile-proof", term, source)
    term.unlink()
    dag.write_bytes(graph)
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=b"each fixed %check")

    source.write_text(prefix + later + ticket)
    dag.write_bytes(graph)
    run(check, "--verify-proof", dag, source)
    run(lean, "--spine-values", dag, source)
    assert run(lean, "--spine-plan", source) != public
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # The reversed comparison has its own independently checked
    # solution. Neither the old proof nor the old graph works here.
    source.write_text(prefix + ticket + later.replace("lt n m", "lt m n"))
    term.write_bytes(run(lean, "--spine-proof", source))
    alternative = run(check, "--compile-proof", term, source)
    term.unlink()
    assert alternative != graph
    run(lean, "--spine-values", dag, source, reject=True)
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)
    proof.unlink()
    issue(source, "plain", reject=True)
    assert not proof.exists()


with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    binding_sequence(Path(public) / "bindings.no")


def comparison_words():
    # Values near the word limit need no corresponding public literal.
    # Keep the source fixed while the graph supplies both operands.
    source = root / "comparison.no"
    code = ("mark : nat -> type\none : mark 1\ntwo : mark 2\n"
            "%synth n : nat\n%synth m : nat\n%check decide : lt n m\n")
    source.write_text(code)
    plan.write_bytes(run(lean, "--spine-plan", source))
    compile_graph(source, f"2\nm = {2**256 - 1}", name="n")
    graph = dag.read_bytes()
    issue(source, "padded")
    dag.unlink()
    run(gold, "verify", "padded", plan, proof)
    plan.unlink()
    args = ("--verify-gold-spine", "padded", source, proof)
    assert b"each fixed %check" in run(projection, *args)
    run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)

    # The same graph satisfies a different comparison. Its old proof
    # belongs to the original public source only.
    source.write_text(code.replace("lt n m", "ne n m"))
    dag.write_bytes(graph)
    run(check, "--verify-proof", dag, source)
    run(lean, "--spine-values", dag, source)
    run(projection, *args, reject=True)
    proof.unlink()

    # A reversed comparison has other solutions. A failed projection
    # must still stop without launching a replacement search.
    source.write_text(code.replace("lt n m", "lt m n"))
    run(lean, "--spine-values", source)
    issue(source, "padded", reject=True)
    assert not proof.exists()


def fixed_checks():
    source = root / "fixed.no"
    rows = root / "events"
    request = "%synth n : nat\n"
    named = request + "mark : nat -> type\nlater : mark 37\n%check later : mark n\n"
    decided = request + "%check decide : lt 36 n\n"

    # The assertions occupy no proof root or event slot. Only the
    # source distinguishes these two public judgments.
    def plans(code):
        source.write_text(code)
        compile_graph(source, "37", name="n")
        events = run(check, "--events", dag, source)
        assert events == run(no, "--events", dag, source)
        assert events.startswith(b"NO-EVENTS-3\n") and events.count(b"\nroot ") == 1
        return (dag.read_bytes(), events, run(lean, "--spine-plan", source),
                run(lean, "--event-plan", dag, source))

    graph, events, spine, usage = plans(named)
    other, same, second, changed = plans(decided)
    assert (graph, events) == (other, same)
    assert spine != second and usage != changed

    # The graph writer and source search both bind the checks. Verify
    # without the graph and reject a different assertion at the same path.
    for mode, code, alternate, supplied, public, linked in (
            ("plain", named, decided, (dag,), spine, usage),
            ("padded", decided, named, (), second, changed)):
        source.write_text(code)
        dag.write_bytes(graph)
        run(projection, "--prove-gold-spine", mode, source, *supplied, proof)
        dag.unlink()
        plan.write_bytes(public)
        run(gold, "verify", mode, plan, proof)
        plan.unlink()
        args = ("--verify-gold-spine", mode, source, proof)
        assert b"each fixed %check" in run(projection, *args)
        source.write_text(alternate)
        run(projection, *args, reject=True)
        source.write_text(code)
        run(projection, *args)
        proof.unlink()

        dag.write_bytes(graph)
        rows.write_bytes(events)
        run(projection, "--prove-gold-events", mode, dag, source, rows, proof)
        rows.unlink()
        plan.write_bytes(linked)
        run(gold, "verify", mode, plan, proof)
        plan.unlink()
        args = ("--verify-gold-events", mode, dag, source, proof)
        run(projection, *args)
        source.write_text(alternate)
        run(projection, *args, reject=True)
        source.write_text(code)
        run(projection, *args)
        proof.unlink()

    # A different assignment would pass. Never silently replace the
    # supplied one with a fresh search result.
    source.write_text(named.replace("37", "38"))
    assert run(lean, "--spine-proof", source).strip() == b"n = 38"
    issue(source, "plain", reject=True)
    assert not proof.exists()

    # A later binding cannot repair an earlier failed check or
    # retroactively put its name in scope.
    middle = decided + "%synth j : nat\n%check decide : lt 36 j\n"
    source.write_text(middle)
    term.write_text("n = 37\nj = 38\n")
    dag.write_bytes(run(check, "--compile-proof", term, source))
    term.unlink()
    rows.write_bytes(run(check, "--events", dag, source))
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof)
    args = ("--verify-gold-events", "plain", dag, source, proof)
    run(projection, *args)
    for bad in ("lt 37 n", "lt 36 j"):
        source.write_text(middle.replace("lt 36 n", bad))
        run(projection, *args, reject=True)
        run(lean, "--event-plan", dag, source, reject=True)
    source.write_text(middle)
    run(projection, *args)
    proof.unlink()


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, proof = (
        root / path for path in ("plan", "term", "graph.lno", "proof.lno"))
    fixed_checks()
    comparison_words()


def linked_events():
    source = root / "take.no"
    rows = root / "events"
    code = ("a : type\nx : a\ny : a\n%synth token : a\n"
            "join : a -> a -o a\n%synth use : a -o a\n")
    source.write_text(code)

    def trace(token):
        term.write_text(f"token = {token}\nuse = z => join token z\n")
        dag.write_bytes(run(check, "--compile-proof", term, source))
        term.unlink()
        run(check, "--verify-proof", dag, source)
        rows.write_bytes(run(check, "--events", dag, source))
        values = run(lean, "--event-values", rows, dag, source)
        return dag.read_bytes(), values, run(lean, "--event-plan", dag, source)

    # Either earlier definition supports the very same later caller.
    # The two plans must distinguish the original graphs even when the
    # derived usage assignments coincide.
    alternate, other, changed = trace("y")
    graph, words, public = trace("x")
    assert graph != alternate and public != changed and words == other
    reordered = code.replace("x : a\ny : a", "y : a\nx : a")
    source.write_text(reordered)
    run(check, "--verify-proof", dag, source)
    assert run(lean, "--event-plan", dag, source) != public
    source.write_text(code)
    events = rows.read_bytes()
    assert events.startswith(b"NO-EVENTS-3\n")
    rows.write_bytes(events[:events.rindex(b"root ")])
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof,
        reject=True, reason=b"LF event assignment")
    assert not proof.exists()

    for mode in ("plain", "padded"):
        rows.write_bytes(events)
        status = run(projection, "--prove-gold-events", mode, dag, source, rows, proof)
        assert b"$values" not in status and b"NO-EVENTS-3" not in status
        rows.unlink()
        plan.write_bytes(public)
        run(gold, "verify", mode, plan, proof)
        plan.unlink()
        args = ("--verify-gold-events", mode, dag, source, proof)
        status = run(projection, *args)
        assert b"typing and linear usage" in status and b"$values" not in status
        dag.write_bytes(alternate)
        run(projection, *args, reject=True)
        dag.write_bytes(graph)
        source.write_text(reordered)
        run(projection, *args, reject=True)
        source.write_text(code)
        proof.unlink()


def projected_events():
    # A linear binding and a callback share one pair node. Each use
    # checks its own binder, at a in the binding and b in the query.
    source, rows = root / "shared.no", root / "shared.rows"
    source.write_text("a : type\nb : type\ntoken : type\nwrap : (b -o b) -o token\n"
                      "%synth identity : a -o a\n%query token\n")

    def trace(left, right):
        term.write_text(f"identity = i => {left} <i,i>\n"
                        f"%check (wrap (j => {right} <j,j>)) : token\n")
        graph = run(check, "--compile-proof", term, source)
        assert graph.count(b"\npair ") == 1
        dag.write_bytes(graph)
        events = run(check, "--events", dag, source)
        assert events.count(b"\nalt ") == 2
        rows.write_bytes(events)
        return graph, run(lean, "--event-values", rows, dag, source)

    # Exchanging projections preserves usage but changes the public graph.
    other, same = trace("snd", "fst")
    graph, words = trace("fst", "snd")
    assert graph != other and words == same
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof)
    rows.unlink()
    args = ("--verify-gold-events", "plain", dag, source, proof)
    run(projection, *args)
    dag.write_bytes(other)
    run(projection, *args, reject=True)
    proof.unlink()


def arithmetic_events():
    # Both calls compute 4. Each graph shares one primitive between
    # the linear body of f and the erased argument of k.
    source, rows = root / "arithmetic.no", root / "arithmetic.rows"
    source.write_text("p : nat -> type\nk : (0 n : nat) -> p n\n"
                      "%synth f : nat -o nat\n%synth use : p 4\n")

    def trace(op, unit):
        term.write_text(f"f = i => {op} i 2\nuse = k (f ({op} 2 {unit}))\n")
        graph = run(check, "--compile-proof", term, source)
        assert graph.count(f"const {op} ".encode()) == 1
        dag.write_bytes(graph)
        rows.write_bytes(run(check, "--events", dag, source))
        return graph, rows.read_bytes(), run(lean, "--event-values", rows, dag, source)

    alternate, other, same = trace("mul", 1)
    graph, events, words = trace("add", 0)
    assert graph != alternate and events == other and words == same
    assert events.startswith(b"NO-EVENTS-3\n") and b"\nread 0\n" in events and b"\narg 0 " in events
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof)
    rows.unlink()
    args = ("--verify-gold-events", "plain", dag, source, proof)
    run(projection, *args)
    dag.write_bytes(alternate)
    run(projection, *args, reject=True)
    # Replacing only the operation leaves mul 2 0 in the erased
    # argument. That graph cannot establish the required index 4.
    dag.write_bytes(graph.replace(b"const add ", b"const mul "))
    run(lean, "--event-plan", dag, source, reject=True)
    proof.unlink()


def arithmetic_queries():
    # The second query constrains the same binding. Its first temporary
    # starts a fresh numbering even though both equations mention perBox.
    source, rows = root / "packing.no", root / "packing.rows"
    code = ("shipped : nat -> type\nred : shipped 14\nblue : shipped 23\n%synth perBox : nat\n"
            "%query shipped (add (mul 3 perBox) 2)\ncounted : nat -> type\naudit : counted 42\n"
            "%query counted (mul 6 perBox)\n")

    def trace(text):
        source.write_text(text)
        compile_graph(source, "7\n%check blue : shipped 23\n%check audit : counted 42", name="perBox")
        rows.write_bytes(run(check, "--events", dag, source))
        run(lean, "--verify-events", rows, dag, source)
        run(lean, "--spine-values", dag, source)
        return dag.read_bytes(), rows.read_bytes()

    # Commuting the factors preserves both answers and the usage rows.
    changed = code.replace("mul 3 perBox", "mul perBox 3")
    other, same = trace(changed)
    graph, events = trace(code)
    first = b"query %2 := (* 3 (perBox))\n"
    second = b"query %6 := (+ %2 2)\n"
    assert first + second + b"query (shipped %6)\n" in graph
    assert b"query %2 := (* 6 (perBox))\nquery (counted %2)\n" in graph
    assert events == same and other == graph.replace(first, b"query %2 := (* (perBox) 3)\n")

    stale = (other, graph.replace(first + second, second + first), graph.replace(b"%6", b"%7"))
    for bad in stale:
        dag.write_bytes(bad)
        issue(source, "plain", reject=True)
        assert not proof.exists()
    dag.write_bytes(graph)
    issue(source, "plain")
    dag.unlink()
    args = ("--verify-gold-spine", "plain", source, proof)
    run(projection, *args)
    source.write_text(changed)
    run(projection, *args, reject=True)
    proof.unlink()

    source.write_text(code)
    dag.write_bytes(graph)
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof)
    rows.unlink()
    args = ("--verify-gold-events", "plain", dag, source, proof)
    run(projection, *args)
    for bad in stale:
        dag.write_bytes(bad)
        run(projection, *args, reject=True)
    source.write_text(changed)
    dag.write_bytes(other)
    run(projection, *args, reject=True)
    proof.unlink()


def open_query_events():
    source, rows = root / "repeat.no", root / "repeat.rows"
    declarations = "a : type\nx : a\ny : a\np : a -> a -> type\n"
    facts = "xx : p x x\nyy : p y y\n"
    goals = "%synth pick : a\n%query p X X\n"
    source.write_text(declarations + facts + goals)

    def answer(value):
        # The two captures agree by unfolding the earlier binding.
        term.write_text(f"pick = {value}\n%check {value}{value} : p pick {value}\n")
        dag.write_bytes(run(check, "--compile-proof", term, source))
        run(lean, "--verify-relative", source, dag)
        return dag.read_bytes(), run(check, "--events", dag, source)

    other, uses = answer("y")
    graph, trace = answer("x")
    assert graph != other and trace == uses
    rows.write_bytes(trace)
    run(lean, "--verify-events", rows, dag, source)
    run(projection, "--prove-gold-events", "plain", dag, source, rows, proof)
    rows.unlink()
    args = ("--verify-gold-events", "plain", dag, source, proof)
    run(projection, *args)
    dag.write_bytes(other)
    run(projection, *args, reject=True)
    # Renaming the variable preserves the query pattern and the graph,
    # but the extracted source is part of the public statement.
    dag.write_bytes(graph)
    source.write_text(declarations + facts + goals.replace("X X", "Y Y"))
    run(lean, "--verify-relative", source, dag)
    run(projection, *args, reject=True)
    proof.unlink()

    # The inconsistent pair cannot fall back to proving just pick.
    source.write_text(declarations + "xy : p x y\n" + goals)
    run(projection, "--prove-gold-spine", "plain", source, proof, reject=True)
    assert not proof.exists()


def certified_events():
    receiver, producer, rows = (root / name for name in ("receiver.no", "both.no", "rows"))
    base = ("a : type\nx : a\ny : a\np : a -> type\npx : p x\npy : p y\n"
            "%synth pick : a\n")
    query = "%query p pick\n"
    receiver.write_text(base + query + query)
    producer.write_text("%rule left : first (p pick) px\n%rule right : first (p pick) py\n"
                        "%rule second : final (p pick) py\n%query first _ _\n%query final _ _\n")
    # The second proposal requires the first claim and the shared
    # receiver binding to agree on y. Keep both checked occurrences.
    term.write_bytes(run(no, "--certify", receiver, producer))
    dag.write_bytes(run(check, "--compile-proof", term, receiver))
    run(check, "--verify-proof", dag, receiver)
    run(lean, "--verify-relative", receiver, dag)
    rows.write_bytes(run(check, "--events", dag, receiver))
    for tool in (check, lean):
        run(tool, "--verify-events", rows, dag, receiver)
    run(projection, "--prove-gold-events", "plain", dag, receiver, rows, proof)
    rows.unlink()
    public = run(lean, "--event-plan", dag, receiver)
    plan.write_bytes(public)
    run(gold, "verify", "plain", plan, proof)
    plan.unlink()
    args = ("--verify-gold-events", "plain", dag, receiver, proof)
    run(projection, *args)

    # With one occurrence removed, the shorter graph is independently
    # valid. It must not inherit the proof for the repeated request.
    receiver.write_text(base + query)
    lines = dag.read_bytes().splitlines(keepends=True)
    assert lines[-4:-2] == lines[-2:]
    dag.write_bytes(b"".join(lines[:-2]))
    run(check, "--verify-proof", dag, receiver)
    run(lean, "--verify-relative", receiver, dag)
    assert run(lean, "--event-plan", dag, receiver) != public
    run(projection, *args, reject=True)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, proof = (root / name for name in ("plan", "term", "graph", "proof"))
    event_proofs()
    linked_events()
    projected_events()
    arithmetic_events()
    arithmetic_queries()
    open_query_events()
    certified_events()


def permutation_law(source):
    # Seven interchangeable operands put the full caller table beyond
    # the slot limit. Both projections must use the same order after
    # renaming the arguments of the second call.
    names = [f"x{i}" for i in range(7)]
    args = " ".join(names)
    reverse = " ".join(reversed(names))
    op = "a -o " * len(names) + "b"
    text = f"""%use foundation
a : type
b : type
%synth report : 1 f : {op}, 1 {args} : a. b & b
rel : 0 f : {op}, 0 {args} : a.
  eq b (fst (report f {args})) (snd (report f {reverse})) =
    f {args} => refl b (fst (report f {args}))
"""
    source.write_text(text)
    plan.write_bytes(run(lean, "--spine-plan", source))
    compile_graph(source, f"f {args} => <f {args}, f {reverse}>")
    issue(source, "plain")
    dag.unlink()
    verify(source, "plain", claim=b"proof that some LF caller satisfies all supported equations")
    refuse("plain", source.name, text.replace(reverse, args).encode())


with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    permutation_law(Path(public) / "report.no")


def correlated(source):
    claim = b"proof that some LF caller satisfies all supported equations"
    original = source.read_bytes()
    # Same binder types, filename and source length. The second call
    # now swaps the leads, so only crossed choices meet this law.
    swapped = original.replace(b"(snd (meter read x y))", b"(snd (meter read y x))")
    assert swapped != original and len(swapped) == len(original)
    other = root / source.name
    other.write_bytes(swapped)
    compile_graph(other, "read x y => <read x y, read y x>", name="meter")
    issue(source, "plain", reject=True)
    assert not proof.exists()
    dag.unlink()
    other.unlink()

    # The actual law is unchanged by simultaneously swapping both
    # displays. Supply one of these callers as an explicit graph.
    compile_graph(source, "read x y => <read y x, read y x>", name="meter")
    issue(source, "plain")
    dag.unlink()
    plan.write_bytes(run(lean, "--spine-plan", source))
    verify(source, "plain", claim=claim)
    refuse("plain", source.name, swapped)

    # The same branch cannot agree with itself after one swap.
    # The public plan is still available and the reader checks the file.
    conflict = swapped.replace(b"(snd (meter read y x))", b"(fst (meter read y x))")
    assert conflict != swapped
    other.write_bytes(conflict)
    run(lean, "--spine-plan", other)
    run(projection, "--verify-gold-spine", "plain", other, proof, reject=True,
        reason=b"proof failed")
    proof.unlink()
    run(projection, "--prove-gold-spine", "plain", other, proof, reject=True,
        reason=b"no caller in this plan")
    assert not proof.exists()


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    correlated(examples / "polarity.lno")


def open_laws(source):
    # The meter's public log fixes the first argument order only.
    claim = b"proof that some LF caller satisfies all supported equations"
    public = run(lean, "--spine-plan", source)
    plan.write_bytes(public)
    x = opening(source, "d x y => <fst d y x, snd d x y>", name="sample")
    y = opening(source, "d x y => <fst d y x, snd d y x>", name="sample")
    assert x != y and run(lean, "--spine-values", source) in (x, y)
    record.unlink()
    plan.unlink()

    # A valid graph for the opposite law cannot trigger another source
    # choice. The same name and types leave only the equation changed.
    original = source.read_bytes()
    changed = original.replace(b"(fst d y x)", b"(fst d x y)")
    assert changed != original and len(changed) == len(original)
    other = root / source.name
    other.write_bytes(changed)
    compile_graph(other, "d x y => <fst d x y, snd d y x>", name="sample")
    issue(source, "plain", reject=True)
    assert not proof.exists()
    other.unlink()
    dag.unlink()

    # One private request from each interface, checked by both readers.
    for mode in ("plain", "padded"):
        graph = ()
        if mode == "padded":
            compile_graph(source, "d x y => <fst d y x, snd d y x>", name="sample")
            graph = (dag,)
        status = run(projection, "--prove-gold-spine", mode, source, *graph, proof)
        assert claim in status and b"Proofs can disclose" in status, status
        assert all(tag not in status for tag in (b"$values", b"NO-LF-1", b"sample =", b"snd d"))
        if graph:
            dag.unlink()
        plan.write_bytes(public)
        verify(source, mode, claim=claim)
        refuse(mode, source.name, changed)
        proof.unlink()

    # Both services in this other example are determined by their laws.
    fixed = examples / "ticket.lno"
    run(projection, "--prove-gold-spine", "plain", fixed, proof,
        reject=True, reason=b"no private choice")
    run(projection, "--verify-gold-spine", "plain", fixed, proof,
        reject=True, reason=b"no private choice")
    assert not proof.exists()


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    open_laws(examples / "drift.lno")


with tempfile.TemporaryDirectory() as public:
    # The alternatives have independent argument choices. The second
    # function introduces a shorter possible head, so the plan must
    # bound conditional routing products to admit the padded profile.
    pair = Path(public) / "use.lno"
    pair.write_text("""Two choices

>a : type
>b : type
>f : a -o a -o b
>g : a -o b
>%synth use : 1 x y : a. b & b
""")
    purchase = Path(public) / "purchase.no"
    purchase.write_text("""station : type
ticket : station -> type
receipt : station -> type
coins : nat
credit : int
pay : {0 s : station} -> ticket s -o int -o receipt s
%synth purchase : (0 s : station) -> ticket s -o receipt s
""")
    for case in [
        (purchase, "plain", "s t => pay t coins", "s t => pay t credit",
         b"receipt s", b"receipt (s)"),
        (pair, "padded", "x y => <f x y, f x y>", "x y => <f y x, f x y>",
         b"b & b", b"b"),
        (examples / "push.no", "plain", "n a x xs => cons x xs", "cons",
         b"vec (add n 1) a", b"vec (add n 1) (a)"),
        (examples / "route.no", "plain",
         "n a x y z => <finish (pack x y) z, finish (pack z y) x>",
         "n a x y z => <finish (pack y x) z, finish (pack z y) x>",
         b"out n a & out n a", b"out n a"),
    ]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            plan, term, dag, record, proof = (
                root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
            exercise(*case)

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    module_spine(Path(public) / "source")

for split in (False, True):
    with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        plan, term, dag, record, proof = (
            root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
        definitions(Path(public), split=split)

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    class_spine(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    contextual_dispatch(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    mixed_source(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    grouped_dispatch(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    wide_actions(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    mixed_observations(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    constrained(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    restore(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    linear_cover(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    wide_choice(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    ground_choice(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    legacy_choice(Path(public))

with tempfile.TemporaryDirectory() as public, tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan, term, dag, record, proof = (
        root / path for path in ("plan", "term", "graph.lno", "values", "proof.lno"))
    linear_tree(Path(public))

print("Lean verified Core and indexed LF inhabitation from source and Gold proof alone")
