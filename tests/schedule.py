"""One indexed schedule must bind every parameter and invert every return."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (3, 4):
    raise SystemExit("Usage: python3 tests/schedule.py NO NO_LEAN [NO_CHECK]")
no, lean = (Path(arg).resolve() for arg in sys.argv[1:3])
checker = Path(sys.argv[3]).resolve() if len(sys.argv) == 4 else no
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, text=True, capture_output=True,
                       timeout=10, env={"PATH": "/nonexistent", "HOME": str(root)})
    expected = (1 if tool == lean else 2) if reject else 0
    assert p.returncode == expected, (args, p.returncode, p.stdout[:160], p.stderr)
    if reject:
        assert not p.stdout and p.stderr, args
        return p.stderr
    return p.stdout


def validate(text, reject=False, mode=None):
    plan.write_text(text)
    flags = (mode,) if mode else ()
    return run(lean, "--schedule", plan, *flags, reject=reject)


def replay(text, path, *inputs):
    # The projection and the query are checked against the same source.
    # Compare the explicit graphs, independently of LF surface spelling.
    plan.write_text(text)
    family = text.splitlines()[0].split()[1]
    proof, dag = root / "fold.proof", root / "fold.dag"
    proof.write_text(run(lean, "--schedule", plan, "--recursive", *inputs))
    run(checker, "--verify-schedule", family, plan, "--evidence", proof, path)
    dag.write_text(run(checker, "--compile-proof", proof, path))
    run(checker, "--verify-schedule", family, plan, "--evidence", dag, path)
    reference = root / "expected.proof"
    reference.write_text(run(no, "--proof", path))
    assert dag.read_text() == run(checker, "--compile-proof", reference, path)
    return proof


def project(path, reject=False, family="pres"):
    text = run(no, "--schedule", family, path)
    validate(text, reject)
    return text


def partial(path):
    return tuple(run(no, flag, "pres", path) for flag in ("--coverage", "--output-coverage"))


def replace(text, before, after):
    assert before in text
    return text.replace(before, after, 1)


def canonical(report):
    assert "index normalization conditional on canonical evaluation" in report, report
    assert "conditional on canonical typing" in report, report


def check_transport(schedule):
    canonical(validate(schedule))
    # Reassign every spelling. Constructor membership, slot order and the
    # common index substitution carry the information needed by the model.
    labels = schedule.splitlines()[1]
    names = [f"symbol{i}" for i, _ in enumerate(labels.split()[1:])]
    renamed = replace(schedule, labels, "symbols " + " ".join(names))
    canonical(validate(renamed))
    validate(renamed, mode="--normalized")

    # The lambda leaf must preserve the premise body. Substituting the
    # object function instead leaves the same outer head and indices.
    # The application-only model check cannot see this mistake.
    body = next(line for line in schedule.splitlines()
                if line.startswith("return ") and line.count("@") == 4)
    fields = body.split()
    fields[-1] = fields[-3]
    wrong = replace(schedule, body, " ".join(fields))
    canonical(validate(wrong))
    validate(wrong, mode="--normalized", reject=True)
    # The theorem is existential. Adding a second, correct leaf permits
    # selection of that leaf without claiming all answers are equivalent.
    leaf = schedule.split("clause presLam\n", 1)[1].split("end\n", 1)[0]
    validate(wrong + "clause alternate\n" + leaf + "end\n", mode="--normalized")

    first, second, third = [line.split() for line in schedule.splitlines()
                            if line.startswith("call ")]
    head = " ".join(third)
    # Permute the applied index or redirect the inherited evaluation.
    # These are known arguments. Local coverage alone still passes.
    call, level, app, fn, value, target, ty, proof, *typing = third
    for source, argument, evidence in [(value, fn, proof), (fn, second[2], proof),
                                       (fn, value, second[-2])]:
        fields = [call, level, app, source, argument, target, ty, evidence, *typing]
        changed = replace(schedule, head, " ".join(fields))
        report = validate(changed)
        validate(changed, mode="--normalized", reject=True)
        assert "conditional on canonical evaluation" not in report, report
        assert "conditional on canonical typing" not in report, report

    # A wrong typing argument cannot be hidden by a successful eval link.
    fields = first.copy()
    fields[-1] = second[-1]
    wrong = replace(schedule, " ".join(first), " ".join(fields))
    report = validate(wrong)
    validate(wrong, mode="--normalized", reject=True)
    assert "conditional on canonical evaluation" in report
    assert "conditional on canonical typing" not in report

    # The actual constructor declaration matters too. Move the evidence
    # grade without touching any clause or any local index equation.
    args = [line for line in schedule.splitlines() if line.startswith("arg ")]
    binder = args[-1].split()
    binder[2] = "many" if binder[2] == "1" else "1"
    ungraded = replace(schedule, args[-1], " ".join(binder))
    report = validate(ungraded)
    validate(ungraded, mode="--normalized", reject=True)
    assert "conditional on canonical typing" not in report


def open_world(original, demand):
    # A partial reduction under two complete blocks. The closure captures
    # hf while the final application still needs hy.
    source_text = replace(original, "%worlds () (eval", "%worlds (bind) (eval")
    source_text = replace(source_text, "%covers pres +E +D -Result.", "")
    grade = "1" if demand == "linear" else "w"
    context = (f"pi (0 y : tm) ({grade} hy : of y base) "
               f"(0 f : tm) ({grade} hf : of f (arr base base)).")
    before = f"""
        inputUnder : {context}
          of (app (app id (lam (x => app f x))) y) base =
          y hy f hf => ofApp (ofApp (ofLam (z hz => hz)) (ofLam (x hx => ofApp hf hx))) hy.
        """
    after = f"""
        answerUnder : {context}
          of (app (lam (x => app f x)) y) base =
          y hy f hf => ofApp (ofLam (x hx => ofApp hf hx)) hy.
        """
    source.write_text(source_text + before + after)
    evidence = root / "open.proof"
    evidence.write_text(run(no, "--proof", source))
    run(no, "--verify-proof", evidence, source)
    for action in ("--coverage", "--output-coverage"):
        run(no, action, "pres", source, reject=True)
    text = run(no, "--schedule", "pres", source)
    validate(text, reject=True)
    validate(text, mode="--recursive", reject=True)
    assert f"open {demand}" in validate(text, mode="--normalized")

    # The proof must refer to its own erased object and external type.
    header = next(line for line in text.splitlines() if line.startswith("world "))
    parameter, obj, proof = [line for line in text.splitlines() if line.startswith("local ")]
    qty = "many" if grade == "1" else "1"
    for old, new in [
        (header, replace(header, " 1 ", " 0 ")),
        (parameter, parameter.rsplit(" ", 1)[0] + " " + obj.split()[-1]),
        (obj, replace(obj, " 0 ", " 1 ")),
        (proof, " ".join(proof.split()[:2] + [qty] + proof.split()[3:])),
        (proof, replace(proof, "v1 v0", "v0 v1")),
        (proof, replace(proof, "v1 v0", "v2 v0")),
    ]:
        validate(replace(text, old, new), mode="--normalized", reject=True)

    renamed = source_text.replace("bind", "contextBlock")
    source.write_text(renamed)
    validate(run(no, "--schedule", "pres", source), mode="--normalized")

    # Ordinary evidence can use hy twice while ignoring hx. Linear
    # evidence cannot do either, even when the type mentions the same y.
    capture = after.replace("app f x", "app f y").replace("ofApp hf hx", "ofApp hf hy")
    source.write_text(source_text + before + capture)
    run(no, "--schedule", "pres", source, reject=demand == "linear")

    # A caller world alone cannot grant the input axes a new hypothesis.
    rogue = "%block foreign : block {0 x : tm}.\n%worlds (foreign) (eval"
    for world in (rogue, rogue.replace("(foreign)", "(bind | foreign)")):
        source.write_text(replace(source_text, "%worlds (bind) (eval", world))
        run(no, "--proof", source)
        run(no, "--schedule", "pres", source, reject=True)


def mixed_world(original, demand):
    # A block set is unordered. Each occurrence still points to its own
    # object, with the declared evidence grade. Keep the outer linear
    # hypothesis for later use and capture the inner reusable one twice.
    other = "1" if demand == "ordinary" else "w"
    extra = f"%block other : some {{B : tp}} block {{0 v : tm}} {{{other} d : of v B}}."
    source_text = replace(original, "%worlds (bind) (of", extra + "\n%worlds (bind | other) (of")
    source_text = replace(source_text, "%worlds () (eval", "%worlds (other | bind) (eval")
    source_text = replace(source_text, "%covers pres +E +D -Result.", "")
    capture = """
        mixedCapture : pi (0 y : tm) (1 hy : of y base)
          (0 f : tm) (w hf : of f (arr base base))
          (1 use : of y base -o of (lam (x => app f (app f x))) (arr base base) -o of y base).
          of y base =
          y hy f hf use => use hy (ofLam (x hx => ofApp hf (ofApp hf hx))).
    """
    source.write_text(source_text + capture)
    text = run(no, "--schedule", "pres", source)
    validate(text, reject=True)
    validate(text, mode="--recursive", reject=True)
    assert f"open {demand}" in validate(text, mode="--normalized")
    reordered = replace(source_text, "(other | bind)", "(bind | other)")
    source.write_text(reordered + capture)
    assert run(no, "--schedule", "pres", source) == text
    headers = [line for line in text.splitlines() if line.startswith("world ")]
    assert len(headers) == 2
    lines = text.splitlines()
    a, b = (lines.index(header) for header in headers)
    swapped = lines[:a] + lines[b:b+4] + lines[a:b] + lines[b+4:]
    validate("\n".join(swapped) + "\n", mode="--normalized")
    # Reject any malformed alternative, even when another schema suffices
    # for the lambda field, and keep each block's levels independent.
    for i in (0, 1):
        name = headers[1-i].split()[1]
        validate(replace(text, headers[i], "world " + name + " " + headers[i].split(" ", 2)[2]),
                 mode="--normalized", reject=True)
        # The implicit type index must agree in both alternatives.
        words = headers[i].split()
        words[-1] = words[-2]
        validate(replace(text, headers[i], " ".join(words)), mode="--normalized", reject=True)
        j = lines.index(headers[i]) + 3
        for bad in (replace(lines[j], "v1 v0", "v0 v1"),
                    replace(lines[j], "v1 v0", "v4 v0"),
                    " ".join(lines[j].split()[:2] + ["0"] + lines[j].split()[3:])):
            altered = lines.copy()
            altered[j] = bad
            validate("\n".join(altered) + "\n", mode="--normalized", reject=True)

    # Only the opposite grade is left. A block at the lambda's grade
    # is required even if the particular input has no hypotheses.
    lines = text.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("world bind "))
    del lines[start:start+4]
    validate("\n".join(lines) + "\n", mode="--normalized", reject=True)
    source.write_text(source_text + replace(capture, "(w hf :", "(1 hf :"))
    run(no, "--schedule", "pres", source, reject=True)


def specialized_world(original, demand):
    grade = "1" if demand == "linear" else "w"
    other = "w" if grade == "1" else "1"
    blocks = f"""
        %block atomic : block {{0 x : tm}} {{{grade} d : of x base}}.
        %block maps : some {{A : tp}} {{B : tp}}
          block {{0 x : tm}} {{{grade} d : of x (arr A B)}}.
        %block same : some {{A : tp}}
          block {{0 x : tm}} {{{other} d : of x (arr A A)}}.
    """
    world = "(bind | atomic | maps | same)"
    text = replace(original, "%worlds (bind) (of", blocks + "%worlds " + world + " (of")
    text = replace(text, "%worlds () (eval", "%worlds " + world + " (eval")
    text = replace(text, "%covers pres +E +D -Result.", "")
    source.write_text(text)
    packed = run(no, "--schedule", "pres", source)
    validate(packed, mode="--normalized")
    symbols = packed.splitlines()[1]
    renamed = "symbols " + " ".join(f"s{i}" for i, _ in enumerate(symbols.split()[1:]))
    validate(replace(packed, symbols, renamed), mode="--normalized")

    # Ask Rust's local-premise checker to use just the repeated
    # parameter pattern. The two copies must agree, as must the grade.
    prefix = text.split("%worlds", 1)[0] + "probe : type. %worlds (same) (probe)."
    for q, ty, ok in [(other, "arr base base", True),
                      (other, "arr base (arr base base)", False),
                      (grade, "arr base base", False)]:
        source.write_text(prefix + f" entry : (pi (0 x : tm) ({q} h : of x ({ty})). probe) -> probe.")
        run(no, source, reject=not ok)

    # Atomic and arrow patterns cover every closed type, but neither
    # accepts the unknown type introduced by the lambda field.
    source.write_text(text.replace("bind | ", ""))
    run(no, "--schedule", "pres", source, reject=True)
    lines = packed.splitlines()
    start = next(i for i, s in enumerate(lines) if s.startswith("world bind "))
    del lines[start:start+4]
    validate("\n".join(lines) + "\n", mode="--normalized", reject=True)
    # All erased parameters must be recoverable. Unused alternatives
    # still receive the same scope check as the generic binder.
    source.write_text(replace(text, "d : of x (arr A B)}.", "d : of x (arr A A)}."))
    validate(run(no, "--schedule", "pres", source), mode="--normalized", reject=True)


def contextual(original, demand):
    # A bare variable evaluates by a local premise. Its local preservation
    # proof is used at both the argument and the substituted body of id.
    grade = "1" if demand == "linear" else "w"
    block = (f"%block value : some {{B : tp}} block {{0 x : tm}} {{{grade} d : of x B}} "
             "{w e : eval x x} {w h : pres e d d}.")
    source_text = replace(original, "%worlds (bind) (of _ _).", "")
    source_text = replace(source_text, "%covers pres +E +D -Result.", "")
    source_text = replace(source_text, "%worlds () (eval",
                          block + "\n%worlds (value | bind) (of _ _) (eval")
    consume = f"""
        proofId : of id (arr base base) = ofLam (x dx => dx).
        localApp : pi (0 x : tm) ({grade} d : of x base) (w e : eval x x) (w h : pres e d d)
            (1 k : pres (evApp (evLam {{(z => z)}}) e e) (ofApp proofId d) d -> of x base -o of x base).
            of x base =
          x d e h k =>
            k (presApp {{id}} {{x}} {{x}} {{x}} {{(z => z)}} {{base}} {{base}}
                {{evLam {{(z => z)}}}} {{e}} {{e}} {{proofId}} {{d}} {{(z dz => dz)}} {{d}} {{d}}
                (presLam {{(z => z)}} {{base}} {{base}} {{(z dz => dz)}}) h h) d.
        """
    source.write_text(source_text + consume)
    text = run(no, "--schedule", "pres", source)
    assert f"open {demand}" in validate(text, mode="--normalized")
    validate(text, reject=True)
    validate(text, mode="--recursive", reject=True)
    # Reassign every symbol, including the self-reference.
    header, symbols = text.splitlines()[:2]
    names = [f"s{i}" for i in range(len(symbols.split()) - 1)]
    renamed = replace(text, symbols, "symbols " + " ".join(names))
    validate(renamed, mode="--normalized", reject=True)
    validate(replace(renamed, header, replace(header, "pres", names[symbols.split()[1:].index("pres")])),
             mode="--normalized")

    fields = text.split("world value ", 1)[1].split("field ", 1)[0].splitlines()[1:]
    _, _, _, ev, ih = fields
    # Removing the local clause, changing its conclusion, or binding
    # another evaluation breaks the joint row even if the types coincide.
    for old, new in [
        (ih + "\n", ""), (ev, replace(ev, "v1 v1", "v1 v0")),
        (ih, replace(ih, "v3 v2 v2", "v3 v2 v1")),
        (ih, replace(ih, "v3 v2 v2", "v2 v2 v2")),
        (ih, replace(ih, "many", "1")), (ev, replace(ev, "many", "0")),
    ]:
        validate(replace(text, old, new), reject=True, mode="--normalized")

    # Rust accepts a three-field context, but the omitted local clause
    # would leave preservation uncovered. An unrelated evaluation and
    # matching local clause also fail to establish the indexed rule.
    unrelated = replace(block, "eval x x", "eval (lit 0) (lit 0)")
    unrelated = replace(unrelated, "pres e d d", "pres e (ofLit {0}) (ofLit {0})")
    for changed in (replace(block, " {w h : pres e d d}", ""), unrelated):
        source.write_text(replace(source_text, block, changed))
        validate(run(no, "--schedule", "pres", source), reject=True, mode="--normalized")
    source.write_text(source_text + replace(consume, "(w h", "(1 h"))
    run(no, source, reject=True)
    # Merely having the right evaluation type does not make two
    # evaluation derivations interchangeable in the local clause.
    wrong = replace(consume, "(w h : pres e d d)", "(w e2 : eval x x) (w h : pres e2 d d)")
    source.write_text(source_text + replace(wrong, "x d e h k =>", "x d e e2 h k =>"))
    run(no, source, reject=True)
    # h's type mentions d only at quantity zero. Passing d twice to
    # live parameters is legal exactly for a reusable hypothesis.
    duplicate = replace(consume, "-> of x base -o of x base", "-> of x base -o of x base -o of x base")
    source.write_text(source_text + replace(duplicate, "h h) d.", "h h) d d."))
    run(no, source, reject=demand == "linear")


def local_result(original, demand):
    # (λz. λb. f (z b)) x evaluates to λb. f (y b) under x ↦ y.
    # The substituted third typing uses dy. Both live typings use df.
    grade = "1" if demand == "linear" else "w"
    block = ("%block step : some {B : tp} block "
             "{0 x : tm} {w d : of x B} {0 y : tm} {w dy : of y B} "
             "{w e : eval x y} {w h : pres e d dy}.")
    text = replace(original, "%worlds (bind) (of _ _).", "")
    text = replace(text, "%covers pres +E +D -Result.", "")
    text = replace(text, "%worlds () (eval", block + "\n%worlds (bind | step) (of _ _) (eval")
    fn = "(z => lam (b => app f (app z b)))"
    fun_body = "(b => app f (app y b))"
    result = f"(lam {fun_body})"
    domain = "(arr base base)"
    proof = "(z dz => ofLam (b db => ofApp df (ofApp dz db)))"
    answer = "(b db => ofApp df (ofApp dy db))"
    statement = (f"pres (evApp (evLam {{{fn}}}) e (evLam {{{fun_body}}})) "
                 f"(ofApp (ofLam {proof}) dx) (ofLam {answer})")
    consume = f"""
        routed : pi (0 f : tm) ({grade} df : of f {domain})
          (0 x : tm) (w dx : of x {domain}) (0 y : tm) (w dy : of y {domain})
          (w e : eval x y) (w h : pres e dx dy)
          (1 k : {statement} -> of {result} {domain} -o of {result} {domain}).
          of {result} {domain} =
          f df x dx y dy e h k =>
            k (presApp {{lam {fn}}} {{x}} {{y}} {{{result}}} {{{fn}}} {{{domain}}} {{{domain}}}
               {{evLam {{{fn}}}}} {{e}} {{evLam {{{fun_body}}}}}
               {{ofLam {proof}}} {{dx}} {{{proof}}} {{dy}} {{ofLam {answer}}}
               (presLam {{{fn}}} {{{domain}}} {{{domain}}} {{{proof}}}) h
               (presLam {{{fun_body}}} {{base}} {{base}} {{{answer}}}))
              (ofLam {answer}).
        """
    source.write_text(text + consume)
    schedule = run(no, "--schedule", "pres", source)
    assert f"open {demand}" in validate(schedule, mode="--normalized")
    # Raw LF can declare either grade. Different addresses cannot
    # preserve an observable linear read in the normalized schedule.
    for g, h in [("1", "1"), ("w", "1"), ("1", "w")]:
        changed = block.replace("{w d :", f"{{{g} d :").replace("{w dy :", f"{{{h} dy :")
        source.write_text(replace(text, block, changed))
        validate(run(no, "--schedule", "pres", source), reject=True, mode="--normalized")

    # Neither a matching type nor an in-scope variable suffices. Alter
    # each occurrence of the destination separately in the projected plan.
    lines = schedule.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("world step "))
    _, _, _, _, out, ev, ih = lines[start + 1:start + 8]
    for field, old, new in [(out, "v3 v0", "v1 v0"), (ev, "v1 v3", "v1 v1"),
                            (ih, "v1 v3", "v1 v1"), (ih, "v2 v4", "v2 v2")]:
        validate(replace(schedule, field, replace(field, old, new)), reject=True, mode="--normalized")
    source.write_text(text + replace(consume, "{dy}", "{dx}"))
    run(no, source, reject=True)


def matrix_binding():
    # Two identically spelled relations over separate imported signatures.
    # Only the first uses the transitive dependency.
    colors = root / "Colors.no"
    palette = "tone : type. clear : tone. shade : nat -> tone. s : tone -> tone."
    rules = """r : tone -> tone -> type. %mode r +M -V.
        base : r X X. step : r X Y -> r (s X) Y.
        %worlds () (r _ _). %freeze r tone."""
    (root / "Paint.no").write_text("%import Colors. %open Colors. " + rules)
    (root / "Ink.no").write_text(palette + rules)
    entry = "%import Paint. %import Ink."
    family = "Paint::r"
    for mode in ("coverage", "output-coverage"):
        export, verify = "--" + mode, "--verify-" + mode
        source.write_text(entry)
        colors.write_text(palette)
        original = run(no, export, family, source)
        plan.write_text(original)
        run(lean, export, plan)
        args = (verify, family, plan)
        for tool in {no, checker}:
            run(tool, source, *args)
            run(tool, *args, "--steps", "0", source, reject=True)
            run(tool, *args, "--verify-schedule", family, plan, source, reject=True)
            run(tool, export, family, *args, source, reject=True)
            run(tool, *args, "--evidence", plan, source, reject=True)
            run(tool, verify, "Ink::r", plan, source, reject=True)
            run(tool, verify, "r", plan, source, reject=True)

        # A smaller problem still passes Lean. It is the wrong problem.
        if mode == "coverage":
            choice = next(s for s in original.splitlines() if s.startswith("choice "))
            pruned = replace(original, "axis 3 ", "axis 2 ")
            plan.write_text(replace(pruned, choice + "\n", ""))
        else:
            plan.write_text("NO-OUTPUT-1 0\n")
        run(lean, export, plan)
        run(checker, *args, source, reject=True)
        plan.write_text(original + "\n")
        run(checker, *args, source, reject=True)
        plan.write_text(original)

        # Labels and a field's unprojected sort can change while the
        # syntactic choices stay identical. Arity and membership matter.
        for changed, same in [
            (replace(palette, "clear", "plain"), True),
            (replace(palette, "nat", "int"), True),
            (replace(palette, "nat", "nat -> nat"), False),
            (replace(palette, "clear : tone.", ""), False),
            (palette + " extra : tone.", False),
        ]:
            colors.write_text(changed)
            assert (run(no, export, family, source) == original) == same
            run(checker, *args, source, reject=not same)

        # The format also omits the relation name. A renamed signature
        # with the same constructor positions has the same problem.
        source.write_text(palette + rules.replace("r ", "renamed "))
        run(checker, verify, "renamed", plan, source)

        # Regeneration can succeed for a problem whose coverage fails.
        bad = (replace(rules, "base : r X X.", "") if mode == "coverage" else
               replace(rules, "step : r X Y -> r (s X) Y.", "step : r X X -> r (s X) X."))
        source.write_text(palette + bad)
        plan.write_text(run(no, export, "r", source))
        run(checker, verify, "r", plan, source)
        run(lean, export, plan, reject=True)

        # Text and graph replay may allocate different syntax for an
        # earlier binding. Later constructor identities must agree.
        source.write_text("a : type. %synth ident : a -o a. " + palette + rules)
        plan.write_text(run(no, export, "r", source))
        proof = root / "identity"
        for flag in ("--proof", "--proof-graph"):
            proof.write_text(run(no, flag, source))
            run(checker, verify, "r", plan, "--evidence", proof, source)

        # Freezing signed comparison declarations omits primitive decide.
        for op in ("int_lt", "int_ne"):
            prefix = f"lo : int. hi : int. witness : {op} lo hi. %check decide : {op} 0 1."
            if mode == "coverage":
                claim = f"r : {op} lo hi -> type. %mode r +X. base : r witness. %worlds () (r _)."
            else:
                claim = f"""tone : type. clear : tone. s : tone -> tone.
                    r : tone -> {op} lo hi -> type. %mode r +X -Y.
                    base : r clear witness. step : r X Y -> r (s X) Y.
                    %worlds () (r _ _). %freeze tone."""
            source.write_text(prefix + claim + f"%freeze {op} r.")
            for tool, flags in [(no, (export, "r")), (checker, (verify, "r", plan))]:
                assert "cannot enumerate built-in arithmetic evidence" in run(
                    tool, *flags, source, reject=True)

    # The recursive output x is fresh only if the call does not also
    # require it as an input. A transparent return type used to bypass
    # that check, producing the same matrix for the two signatures.
    relation = """color : type. red : color. blue : color. r : color -> color -> type.
        through : color -> color -> type = x y => r x y.
        swapRed : r red blue. swapBlue : r blue red.
        step : pi (0 x : color). r red x -> through red red."""
    directives = "%mode r +X -Y. %worlds () (r _ _). %freeze color r."
    source.write_text(relation + directives)
    plan.write_text(run(no, "--output-coverage", "r", source))
    run(lean, "--output-coverage", plan)
    verify = ("--verify-output-coverage", "r", plan)
    run(checker, *verify, source)
    changed = replace(relation, "r red x ->", "r x x ->")
    source.write_text(changed + directives)
    for tool, flags in [(no, ("--output-coverage", "r")), (checker, verify)]:
        assert "premise 1 input needs undetermined" in run(tool, *flags, source, reject=True)
    proof = root / "typed"
    proof.write_text("test = step blue swapRed.")
    for signature in (relation, changed):
        source.write_text(signature + "%synth test : r red red.")
        run(checker, "--verify-proof", proof, source, reject=signature == changed)


def source_binding():
    # A source projection commits to the caller's family and lexical roles.
    ack = examples / "ackermann.no"
    projection = run(no, "--schedule", "ack", ack)
    plan.write_text(projection)
    args = ("--verify-schedule", "ack", plan)
    for tool in {no, checker}:
        run(tool, ack, *args)
        run(tool, "--steps", "0", *args, ack, reject=True)
        run(tool, *args, "--rule-tree", "ack", ack, reject=True)
    source.write_text(ack.read_text() + "\nbad : void = 0.")
    run(checker, *args, source, reject=True)
    plan.write_text(projection + "\n")
    run(checker, *args, ack, reject=True)

    # Both orders are valid for zip. They measure different arguments.
    zipped = (examples / "tree-zip.no").read_text().split("%synth")[0]
    source.write_text(zipped)
    plan.write_text(run(no, "--schedule", "zip", source))
    new = replace(zipped, "%terminates X (zip X _ _)", "%terminates Y (zip _ Y _)")
    source.write_text(new)
    assert plan.read_text() != run(no, "--schedule", "zip", source)
    run(checker, "--verify-schedule", "zip", plan, source, reject=True)

    # Replay every supplied obligation, including the final query, before
    # accepting a plan whose declaration prefix is unchanged.
    stlc = examples / "stlc.no"
    proof, dag = root / "evidence", root / "evidence.dag"
    proof.write_text(run(no, "--proof", stlc))
    dag.write_text(run(checker, "--compile-proof", proof, stlc))
    source.write_text(replace(stlc.read_text(), "%query pres input (lit 42) base result typed _.",
                              "%query pres (lit 42) (lit 42) base evLit ofLit _."))
    for mode in ("coverage", "output-coverage", "schedule"):
        plan.write_text(run(no, "--" + mode, "pres", stlc))
        args = ("--verify-" + mode, "pres", plan)
        run(checker, *args, stlc, reject=True)
        assert plan.read_text() == run(no, "--" + mode, "pres", source)
        for cert in (proof, dag):
            run(checker, *args, "--evidence", cert, stlc)
            run(checker, "--evidence", cert, *args, source, reject=True)
        run(checker, *args, "--evidence", proof, "--evidence", dag, stlc, reject=True)
    run(checker, "--verify-proof", proof, "--evidence", dag, stlc, reject=True)

    # The closure and grades are part of the projected schedule.
    plan.write_text(run(no, "--schedule", "pres", stlc))
    raw = stlc.read_text().split("%synth")[0]
    source.write_text(raw.replace("%worlds () (eval", "%worlds (bind) (eval")
                      .replace("%covers pres +E +D -Result.", ""))
    assert run(no, "--schedule", "pres", source) != plan.read_text()
    run(checker, "--verify-schedule", "pres", plan, source, reject=True)

    # Same constructors, same arities and same input/output sorts. The
    # two relations differ only in their declaration identities.
    tree = (examples / "tree-fold.no").read_text().split("%query")[0]
    alias = tree[tree.index("fold : tree"):].replace("fold", "copy")
    for label in ("atRed", "atBlue", "atFork", "atWrap"):
        alias = alias.replace(label, "copy" + label)
    alias = alias.replace("%freeze tree shape copy.", "%freeze copy.")
    library = root / "Folds.no"
    library.write_text(tree + alias)
    source.write_text("%import Folds. %open Folds.")
    plan.write_text(run(no, "--schedule", "fold", source))
    run(checker, "--verify-schedule", "Folds::fold", plan, source)
    run(no, "--schedule", "copy", source)
    run(checker, "--verify-schedule", "copy", plan, source, reject=True)
    library.write_text(replace(tree + alias, "pair r l", "pair l r"))
    run(checker, "--verify-schedule", "fold", plan, source, reject=True)
    library.write_text(tree + alias)
    (root / "Hidden.no").write_text("%import Folds.")
    source.write_text("%import Hidden.")
    run(checker, "--verify-schedule", "Folds::fold", plan, source, reject=True)


def alias_domains():
    # Keep declaration order fixed so even standalone matrices agree.
    lib = root / "Domain.no"
    source.write_text("%import Domain. %open Domain.")
    direct = """u : type. z : u. other : type.
        t : type = u. s : u -> u.
        r : u -> u -> type. through : u -> u -> type = x y => r x y.
        %mode r +X -Y. %worlds () (r _ _).
        base : r z z. step : r X Y -> r (s X) Y.
        %terminates X (r X _). %freeze u r. %covers r +X -Y."""
    field = replace(direct, "s : u", "s : t")
    aliases = replace(field, "r : u -> u", "r : t -> t")
    aliases = replace(aliases, "r X Y -> r", "through X Y -> through")
    for action in ("coverage", "output-coverage", "schedule"):
        lib.write_text(direct)
        plan.write_text(run(no, "--" + action, "r", source))
        lib.write_text(aliases)
        run(checker, "--verify-" + action, "r", plan, source)
        if action == "schedule":
            run(lean, "--schedule", plan, "--recursive")
        else:
            run(lean, "--" + action, plan)

    # A nonrecursive rule remains well typed after the imported field
    # changes sort. Only the old recursive field must disappear.
    flat = replace(field, "r X Y -> r (s X) Y", "r (s X) z")
    lib.write_text(flat)
    plan.write_text(run(no, "--schedule", "r", source))
    run(lean, "--schedule", plan, "--recursive")
    lib.write_text(replace(flat, "type = u", "type = other"))
    assert "field " not in run(no, "--schedule", "r", source)
    run(checker, "--verify-schedule", "r", plan, source, reject=True)


def dependent_replay(paired, left, right):
    # A printed certificate answers one query. Use the exact ground goal
    # and compare the resulting LF graph to independent source search.
    base = paired.read_text().split("%query")[0]
    length = "(more (more zero))"
    path = "(step {(more zero)} (step {zero} stop))"
    pause = "(tick (pause idle))"
    inputs = (length, path, pause)
    for family, text, args, answer in [
        ("left", left, inputs, "bob"),
        ("right", right, (length, "(tick idle)", path), "alice"),
    ]:
        source.write_text(base + f"%query {family} {' '.join(args)} {answer}.")
        proof = replay(text, source, *args)
        # Change the index of the recursive child but keep the parent
        # length, all constructor labels and the returned side.
        proof.write_text(replace(proof.read_text(), "{(more zero)}", "{zero}"))
        run(checker, "--verify-proof", proof, source, reject=True)

    plan.write_text(left)
    for bad in [
        (path, pause), ("{"+length+"}", path, pause),
        (length, pause, path), ("(more zero)", path, pause),
        (length, "(step (more zero) (step {zero} stop))", pause),
        (length, "(step {zero} (step {zero} stop))", pause),
        (length, path, "alice"), (*inputs, "idle"),
    ]:
        run(lean, "--schedule", plan, "--recursive", *bad, reject=True)

    names = left.splitlines()[1].split()[1:]
    key = lambda name: "c" + str(names.index(name))
    step = next(line for line in left.splitlines() if line.startswith(f"constructor {key('step')} "))
    hidden = f"bind 0 0 implicit {key('length')}"
    child = f"bind 1 many visible @ {key('path')} v0"
    # These edits leave the coverage matrix and descent intact. Ground
    # replay needs an ordered telescope even for a skipped rule.
    for old, new in [
        (f"{step}\n{hidden}", f"{step}\n{hidden.replace('implicit', 'visible')}"),
        (child, replace(child, "v0", "v1")),
        (child, replace(child, "many", "1")),
        (f"rule rightIdle\n{hidden}", f"rule rightIdle\nbind 0 1 implicit {key('length')}"),
        (f"rule rightIdle\n{hidden}", f"rule rightIdle\nbind 0 0 implicit {key('clock')}"),
        (f"constructor {key('pause')} {key('clock')}\nbind 0 many visible {key('clock')}\n", ""),
    ]:
        altered = replace(left, old, new)
        validate(altered, mode="--termination")
        validate(altered, mode="--recursive")
        run(lean, "--schedule", plan, "--recursive", *inputs, reject=True)
        run(checker, "--verify-schedule", "left", plan, paired, reject=True)

    # Dropping the freeze on a sort reached only through a hidden field
    # still permits ordinary coverage. The old signature cannot be reused.
    source.write_text(replace(base, "%freeze length ", "%freeze "))
    plan.write_text(left)
    run(checker, "--verify-schedule", "left", plan, source, reject=True)
    partial = run(no, "--schedule", "left", source)
    assert "\nsignature\n" not in partial
    validate(partial, mode="--termination")
    validate(partial, mode="--recursive")
    run(lean, "--schedule", plan, "--recursive", *inputs, reject=True)
    run(checker, "--verify-schedule", "left", plan, source)


def indexed_answers(group):
    # The second pulse uses the first answer at the shorter depth.
    # The two relations exchange the lamp and path positions.
    lamp = examples / "lamp-echo.no"
    text = group(lamp, "echo")
    args = ("(s (s z))", "(step {(s z)} (step {z} stop))",
            "(cover {(s z)} (cover {z} red))")
    proof = replay(text, lamp, *args)
    # Blue and green have the same type here. The intermediate answer
    # must still agree with both premise proofs.
    proof.write_text(replace(proof.read_text(), "(cover {z} blue)", "(cover {z} green)"))
    run(checker, "--verify-schedule", "echo", plan, "--evidence", proof, lamp, reject=True)

    first, second = [s for s in text.splitlines() if s.startswith("call ") and " pulse " in s]
    _, _, _, depth, original, path = first.split()
    _, _, _, _, answer, _ = second.split()
    succ = "c" + str(text.splitlines()[1].split()[1:].index("s"))
    # Neither the wrong depth nor the wrong sort changes descent.
    for bad in [replace(second, depth, f"@ {succ} {depth}"), replace(second, answer, path)]:
        altered = replace(text, second, bad)
        validate(altered, mode="--termination")
        validate(altered, mode="--recursive", reject=True)
        run(lean, "--schedule", plan, "--recursive", *args, reject=True)
    # Reusing the input is a legal but different schedule. Its typed
    # witness cannot be used to answer the original LF query.
    other = replace(text, second, replace(second, answer, original))
    validate(other, mode="--recursive")
    proof.write_text(run(lean, "--schedule", plan, "--recursive", *args))
    run(checker, "--verify-proof", proof, lamp, reject=True)
    run(checker, "--verify-schedule", "echo", plan, lamp, reject=True)
    # A result cannot become the argument which justifies its own
    # premise, even if a different argument still decreases.
    cycle = replace(text, first, replace(first, original, answer))
    validate(cycle, mode="--termination", reject=True)
    validate(cycle, mode="--recursive", reject=True)
    # This particular query never needs echoGreen, but totality does.
    source.write_text(replace(lamp.read_text(), "echoGreen : echo stop green red.", ""))
    run(no, "--proof", source)
    group(source, "echo", recursive=False)


def group_schedules():
    def group(path, family, recursive=True):
        text = run(no, "--schedule", family, path)
        plan.write_text(text)
        run(checker, "--verify-schedule", family, plan, path)
        validate(text, mode="--termination")
        validate(text, mode="--recursive", reject=not recursive)
        return text

    # Root selection must not reorder either the complete set of
    # declarations or the common dictionary of constructor identities.
    parity = examples / "parity.no"
    even = group(parity, "even")
    odd = group(parity, "odd")
    assert even.partition("\n")[2] == odd.partition("\n")[2]
    run(checker, "--verify-schedule", "even", plan, parity, reject=True)
    for mode in (None, "--normalized"):
        validate(even, mode=mode, reject=True)
    # The same signature also permits a different, terminating relation
    # that never switches to odd. Only the source fixes the actual call.
    first = next(line for line in even.splitlines() if line.startswith("call ") and " odd " in line)
    alternate = replace(even, first, replace(first, " odd ", " even "))
    validate(alternate, mode="--recursive")
    run(checker, "--verify-schedule", "even", plan, parity, reject=True)
    validate(replace(even, "GROUP-1 even", "GROUP-1 absent"), mode="--termination", reject=True)
    # Even forwards the whole answer of odd. Keeping the same output
    # type but removing the possibility of 'no' from even is unsound.
    negative = "c" + str(even.splitlines()[1].split()[1:].index("no"))
    choice = next(s for s in even.splitlines() if s.startswith(f"choice {negative} "))
    narrowed = replace(even, choice + "\n", "")
    validate(narrowed, mode="--termination")
    validate(narrowed, mode="--recursive", reject=True)
    run(checker, "--verify-schedule", "even", plan, parity, reject=True)

    # An edit outside the requested member invalidates its projection.
    # Removing oddZ leaves descent intact, but odd z is now uncovered.
    original = parity.read_text().split("%query")[0]
    library = root / "Parity.no"
    library.write_text(original)
    source.write_text("%import Parity. %open Parity.")
    imported = group(source, "even")
    run(checker, "--verify-schedule", "Parity::even", plan, source)
    library.write_text(replace(original, "oddZ : odd z no.", ""))
    run(checker, "--verify-schedule", "even", plan, source, reject=True)
    assert group(source, "even", recursive=False) != imported
    for before, after in [
        ("bit even odd.", "bit even."),
        ("%worlds () (even _ _) (odd _ _).", ""),
        ("%worlds ()", "%block local : block {0 x : unary}. %worlds (local)"),
    ]:
        library.write_text(replace(original, before, after))
        run(no, source)
        run(no, "--schedule", "even", source, reject=True)

    # Both directions select the same lexicographic order at different
    # positions. A self call uses a previous cross-family answer.
    source.write_text("""
        unary : type.
        z : unary.
        s : unary -> unary.
        ack : unary -> unary -> unary -> type.
        flip : unary -> unary -> unary -> type.
        %mode ack +M +N -R.
        %mode flip +N +M -R.
        az : {0 n : unary} -> ack z n (s n).
        asZ : {0 m r : unary} -> flip (s z) m r -> ack (s m) z r.
        asS : {0 m n k r : unary} ->
          flip n (s m) k -> ack m k r -> ack (s m) (s n) r.
        fz : {0 n : unary} -> flip n z (s n).
        fsZ : {0 m r : unary} -> ack m (s z) r -> flip z (s m) r.
        fsS : {0 m n k r : unary} ->
          ack (s m) n k -> flip k m r -> flip (s n) (s m) r.
        %worlds () (ack _ _ _) (flip _ _ _).
        %terminates {M N} (ack M N _) (flip N M _).
        %freeze unary ack flip.
        %query ack (s (s z)) (s z) _.
    """)
    text = group(source, "ack")
    group(source, "flip")
    replay(text, source, "(s (s z))", "(s z)")
    evidence = root / "lex.proof"
    first = next(line for line in text.splitlines() if line.startswith("call "))
    for before, after in [
        ("member flip 1 0", "member flip 0 1"),
        ("member flip 1 0", "member flip 1"),
        ("member flip 1 0", "member ack 1 0"),
        (first, replace(first, "flip", "unlisted")),
        (first, replace(first, "flip", "ack")),
        (first, first.rsplit(" ", 1)[0]),
    ]:
        altered = replace(text, before, after)
        validate(altered, mode="--termination", reject=True)
        run(checker, "--verify-schedule", "ack", plan, source, reject=True)

    # The callee's arity determines both the argument row and the result
    # position. Its previous answer supplies the next unmeasured input.
    source.write_text("""
        tree : type. z : tree. s : tree -> tree.
        short : tree -> tree -> type.
        long : tree -> tree -> tree -> type.
        %mode short +N -R.
        %mode long +T +N -R.
        done : short z z.
        halt : {0 t : tree} -> long t z (s t).
        up : {0 n a r : tree} ->
          long (s n) n a -> long (s a) n r -> short (s n) r.
        down : {0 n r t : tree} -> short n r -> long t (s n) r.
        %worlds () (short _ _) (long _ _ _).
        %terminates M (long _ M _) (short M _).
        %freeze tree short long.
        %query short (s z) _.
    """)
    mixed = group(source, "short")
    group(source, "long")
    evidence.write_text(run(no, "--proof", source))
    result = replace(source.read_text(), "(s z) _.", "(s z) (s (s (s (s z)))).")
    source.write_text(result)
    run(checker, "--verify-proof", evidence, source)

    lines = mixed.splitlines()
    k = next(i for i, line in enumerate(lines) if line.startswith("call ") and " long " in line)
    first, observed, second, later = lines[k:k + 4]
    _, _, _, _, constructor, learned, measure = second.split()
    assert observed == "match " + learned
    for old, new in [(first, first + " " + measure), (observed, later)]:
        validate(replace(mixed, old, new), mode="--termination", reject=True)
    # A partial return match and a mistyped constructor application
    # both preserve descent. Neither supports recursive coverage.
    extra = replace(second, "@", "@ @") + " " + measure
    for old, new in [(observed, f"match @ {constructor} {learned}"), (second, extra)]:
        altered = replace(mixed, old, new)
        validate(altered, mode="--termination")
        validate(altered, mode="--recursive", reject=True)

    # The bit returned by q goes inside a tag indexed by the new size.
    # The reverse call must invert that tag at the callee's smaller size.
    tagged = """
        u : type. z : u. s : u -> u.
        bit : type. yes : bit. off : bit. flip : bit -> bit.
        mark : u -> type. tag : {0 n : u} -> bit -> mark n.
        p : pi (0 n : u). mark n -> type. q : u -> bit -> type.
        %mode p +N -M. %mode q +N -B.
        pz : p z (tag {z} yes). qz : q z yes. alternate : q z off.
        ps : {0 n : u} -> {0 b : bit} -> q n b -> p (s n) (tag {(s n)} b).
        qs : {0 n : u} -> {0 b : bit} -> p n (tag {n} b) -> q (s n) (flip b).
        %worlds () (p _ _) (q _ _).
        %terminates K (p K _) (q K _).
        %freeze u bit mark p q.
    """
    source.write_text(tagged + "%query p (s (s z)) _.")
    text = group(source, "p")
    group(source, "q")
    replay(text, source, "(s (s z))")
    evidence.write_text(run(no, "--proof", source))
    source.write_text(tagged + "%query p (s (s z)) (tag {(s (s z))} (flip yes)).")
    run(checker, "--verify-proof", evidence, source)
    # Neither forwarding a mark as a bit nor using a tag at the wrong
    # index affects descent. Both must invalidate recursive coverage.
    left = text.split("clause ps\n")[1]
    right = text.split("clause qs\n")[1]
    large = left.split("return ")[1].splitlines()[0]
    small = right.split("match ")[1].splitlines()[0]
    flipped = right.split("return ")[1].splitlines()[0]
    for op, old, new in [("return", flipped, small), ("return", large, small),
                         ("match", small, large)]:
        altered = replace(text, f"{op} {old}", f"{op} {new}")
        validate(altered, mode="--termination")
        validate(altered, mode="--recursive", reject=True)
        run(checker, "--verify-schedule", "p", plan, source, reject=True)
    # Coverage permits both answers and must handle every possible mark.
    source.write_text(tagged + "%query all q z _.")
    assert set(run(no, source).splitlines()) == {"q z yes", "q z off"}
    source.write_text(replace(tagged, "tag :", "other : {0 n : u} -> mark n. tag :"))
    group(source, "p", recursive=False)

    indexed_answers(group)

    # The two input sorts exchange positions across every call. The
    # hidden length belongs to the path. Even a path of the correct
    # sort and depth would be invalid at its parent's length.
    paired = examples / "paired-parity.no"
    routed = group(paired, "left")
    dependent_replay(paired, routed, group(paired, "right"))
    evidence.write_text(run(no, "--proof", paired))
    expected = replace(paired.read_text(), "(tick (tick idle)) _.", "(tick (tick idle)) alice.")
    source.write_text(replace(expected, "(tick (pause idle)) _.", "(tick (pause idle)) bob."))
    run(checker, "--verify-proof", evidence, source)
    symbols = routed.splitlines()[1].split()[1:]
    more = "c" + str(symbols.index("more"))
    pause = "c" + str(symbols.index("pause"))
    call = next(s for s in routed.splitlines() if s.startswith("call ") and " right " in s)
    _, slot, family, length, clock, path = call.split()
    # A paused clock never heads a recursive call, but can be passed
    # as the entire child of tick. Its field must transfer too.
    left, right = routed.split("member right ")
    field = next(s for s in right.splitlines() if s.startswith(f"choice @ {pause} ")).split()[3]
    ungraded = replace(right, f"field {field[1:]} many", f"field {field[1:]} 1")
    hidden = replace(right, f"field {field[1:]} many", f"field {field[1:]} many implicit")
    for bad in [
        replace(routed, call, f"call {slot} {family} @ {more} {length} {clock} {path}"),
        replace(routed, call, f"call {slot} {family} {length} {path} {path}"),
        left + "member right " + ungraded,
        left + "member right " + hidden,
    ]:
        validate(bad, mode="--termination")
        validate(bad, mode="--recursive", reject=True)
        run(checker, "--verify-schedule", "left", plan, paired, reject=True)


def check_termination():
    example = examples / "ackermann.no"
    original = example.read_text()
    proof = root / "ack.proof"
    proof.write_text(run(no, "--proof", example))
    # Replay the computed answer against the ground specification.
    source.write_text(replace(original, "(s z) _.", "(s z) (s (s (s (s (s z)))))."))
    run(no, "--verify-proof", proof, source)
    text = run(no, "--schedule", "ack", example)
    validate(text, mode="--termination")
    validate(text, mode="--recursive")
    replay(text, example, "(s (s z))", "(s z)")
    for bad in [("z",), ("z", "z", "z"), ("s z", "z"), ("(s s)", "z")]:
        run(lean, "--schedule", plan, "--recursive", *bad, reject=True)
    # Evidence for another input cannot satisfy the original query.
    proof.write_text(run(lean, "--schedule", plan, "--recursive", "z", "z"))
    run(checker, "--verify-schedule", "ack", plan, "--evidence", proof, example, reject=True)
    for mode in (None, "--normalized"):
        validate(text, mode=mode, reject=True)
    run(no, "--rule-tree", "ack", example, reject=True)

    # Both coordinates are essential, and their order matters. Growing
    # the first cannot be excused by the strict decrease in the second.
    for order in ["0", "1", "1 0", "0 0", "0 2"]:
        changed = replace(text, "ack 0 1", f"ack {order}")
        validate(changed, mode="--termination", reject=True)
        validate(changed, mode="--recursive", reject=True)
    _, first, second = [line for line in text.splitlines() if line.startswith("call ")]
    _, _, app, succ, m, n = first.split()
    up = f"{app} {succ}"
    for changed in [replace(first, m, f"{up} {m}"), replace(first, n, f"{up} {n}")]:
        validate(replace(text, first, changed), mode="--termination", reject=True)

    # The second premise may use the first answer but not its own.
    _, _, _, k = second.split()
    _, result = text.split(second + "\n")[1].splitlines()[0].split()
    wrong = replace(text, second, replace(second, k, result))
    validate(wrong, mode="--termination", reject=True)
    validate(wrong, mode="--recursive", reject=True)
    # Inverting the earlier answer as a successor loses the zero case.
    incomplete = replace(text, f"match {k}", f"match {up} {k}")
    validate(incomplete, mode="--termination")
    validate(incomplete, mode="--recursive", reject=True)

    # Removing a case keeps the call graph well-founded. Only a separate
    # input coverage check can detect this missing constructor.
    source.write_text("\n".join(line for line in original.splitlines()
                                if not line.startswith(("az :", "%query"))))
    missing = run(no, "--schedule", "ack", source)
    validate(missing, mode="--termination")
    validate(missing, mode="--recursive", reject=True)
    for path in (example, source):
        plan.write_text(run(no, "--coverage", "ack", path))
        run(lean, "--coverage", plan, reject=path == source)


def constructor_inputs():
    # A branching signature. The second call assembles a fresh tree
    # from a returned value and a parameter retained across both calls.
    source.write_text("""
        tree : type.
        leaf : tree.
        fork : tree -> tree -> tree.
        fold : tree -> tree -> tree -> type.
        %mode fold +X +Y -R.
        base : {0 y : tree} -> fold leaf y (fork leaf y).
        step : {0 x w y a r : tree} ->
          fold x (fork w y) a -> fold x (fork a y) r -> fold (fork x w) y r.
        %worlds () (fold _ _ _).
        %terminates M (fold M _ _).
        %freeze tree fold.
        %query fold (fork leaf leaf) leaf _.
    """)
    text = project(source, family="fold")
    assert "\nsignature\n" not in text
    validate(text, mode="--recursive")
    replay(text, source, "(fork leaf leaf)", "leaf")
    # Neither a partially applied constructor nor an omitted recursive
    # field preserves the invariant for the next request.
    call = [line for line in text.splitlines() if line.startswith("call ")][-1]
    fields = call.split()
    partial_call = " ".join(fields[:3] + fields[4:-1])
    field = next(line for line in text.splitlines() if line.startswith("field "))
    domain = text.split(field + "\n", 1)[1].splitlines()[0]
    for wrong in [replace(text, call, partial_call),
                  replace(text, field + "\n" + domain + "\n", "")]:
        validate(wrong)
        validate(wrong, mode="--termination")
        validate(wrong, mode="--recursive", reject=True)

    # Every axis and the output are trees, but a leaf stores a bit.
    # The first answer becomes the second input of the next call.
    payload = """
        bit : type. zero : bit. one : bit.
        tree : type. leaf : bit -> tree. up : tree -> tree.
        grow : tree -> tree -> tree -> type. %mode grow +X +Y -Z.
        gLeaf : {0 b : bit} -> {0 y : tree} -> grow (leaf b) y (up y).
        gUp : {0 x y a b : tree} ->
          grow x y a -> grow x a b -> grow (up x) y b.
        %worlds () (grow _ _ _). %terminates X (grow X _ _).
        %freeze bit tree grow.
        %query grow (up (leaf zero)) (leaf one) (up (up (leaf one))).
    """
    source.write_text(payload)
    indexed = run(no, "--schedule", "grow", source)
    validate(indexed, mode="--recursive")
    replay(indexed, source, "(up (leaf zero))", "(leaf one)")
    source.write_text(replace(payload, "%freeze bit tree", "%freeze tree"))
    partial = run(no, "--schedule", "grow", source)
    assert "\nsignature\n" not in partial
    validate(partial, mode="--termination")
    validate(partial, mode="--recursive", reject=True)


def ordered_replay():
    # Both clauses match a successor. One expands its child twice,
    # the other succeeds immediately. Coverage permits either answer.
    prefix = """
        depth : type. z : depth. s : depth -> depth.
        tree : type. leaf : tree. pair : tree -> tree -> tree.
        expand : depth -> tree -> type. %mode expand +N -T.
        zero : expand z leaf.
    """
    grow = """more : {0 n : depth} -> {0 t : tree} ->
        expand n t -> expand (s n) (pair t t).\n"""
    stop = "fallback : {0 n : depth} -> expand (s n) leaf.\n"
    suffix = """
        %worlds () (expand _ _). %terminates N (expand N _).
        %freeze depth tree expand.
    """
    ordered = prefix + grow + stop + suffix
    source.write_text(ordered + "%query all expand (s z) _.")
    assert len(run(no, source).splitlines()) == 2
    text = run(no, "--schedule", "expand", source)
    source.write_text(ordered + "%query expand (s z) (pair leaf leaf).")
    replay(text, source, "(s z)")
    # Exhaustion at the first match must not select the cheaper clause.
    deep = "(s " * 16 + "z" + ")" * 16
    reason = run(lean, "--schedule", plan, "--recursive", deep, reject=True)
    assert "expansion budget" in reason, reason
    malformed = run(lean, "--schedule", plan, "--recursive", "leaf", reject=True)
    assert "exhausted" not in malformed, malformed
    # Reversing the declarations changes which witness is produced.
    source.write_text(prefix + stop + grow + suffix + f"%query expand {deep} leaf.")
    replay(run(no, "--schedule", "expand", source), source, deep)


def interleaved():
    # The two proof slots have the same answer. The callee and the
    # parameter visibility change across the intervening premise.
    source.write_text("""
        tree : type. z : tree. s : tree -> tree. fork : tree -> tree -> tree.
        left : tree -> tree -> tree -> type. right : tree -> tree -> tree -> type.
        %mode left +X +Y -R. %mode right +Y +X -R.
        leftZ : pi (0 y : tree). left z y (s y).
        leftF : {0 x y t : tree} -> left (fork x y) t (s t).
        leftS : {0 x a : tree} -> right z x a ->
          pi (0 y b : tree). left x z b -> left (s x) y (fork a b).
        rightZ : {0 y : tree} -> right y z (s y).
        rightF : {0 x y t : tree} -> right t (fork x y) (s t).
        rightS : pi (0 x a : tree). left x z a ->
          {0 y b : tree} -> right z x b -> right y (s x) (fork a b).
        %worlds () (left _ _ _) (right _ _ _).
        %terminates X (left X _ _) (right _ X _).
        %freeze tree left right.
        %query left (s z) (s (s z)) _.
    """)
    text = run(no, "--schedule", "left", source)
    inputs = ("(s z)", "(s (s z))")
    proof = replay(text, source, *inputs)
    proof.write_text(replace(proof.read_text(), "(rightZ {z})", "(leftZ z)"))
    run(checker, "--verify-schedule", "left", plan, "--evidence", proof, source, reject=True)
    plan.write_text(replace(text, "clause leftS\nimplicit", "clause leftS\nnamed"))
    proof.write_text(run(lean, "--schedule", plan, "--recursive", *inputs))
    run(checker, "--verify-proof", proof, source, reject=True)
    # Recursion still covers the changed field. Ground printing needs a
    # shared grammar with unrestricted visible constructor arguments.
    field = next(line for line in text.splitlines() if line.startswith("field "))
    validate(replace(text, field, replace(field, "many", "1")), mode="--recursive")
    run(lean, "--schedule", plan, "--recursive", *inputs, reject=True)


def live_blocks():
    text = (examples / "linear-mirror.no").read_text()
    verify = ("--verify-schedule", "mirror", plan)

    def check_grade(declarations):
        # The clauses only mention leaf under erasure. The constructor's
        # own live grade must still be recoverable from this projection.
        source.write_text(declarations)
        linear = run(no, "--schedule", "mirror", source)
        names = linear.splitlines()[1].split()[1:]
        leaf, tree, coin = (f"c{names.index(n)}" for n in ("leaf", "tree", "coin"))
        field = f"constructor {leaf} {tree}\nbind 0 1 visible {coin}"
        plan.write_text(linear)
        run(checker, *verify, source)
        source.write_text(replace(declarations, "leaf : coin -o", "leaf : coin ->"))
        reusable = run(no, "--schedule", "mirror", source)
        assert reusable == replace(linear, field, replace(field, "0 1 visible", "0 many visible"))
        run(checker, *verify, source, reject=True)
        plan.write_text(reusable)
        run(checker, *verify, source)
        source.write_text(declarations)
        run(checker, *verify, source, reject=True)
        return linear

    linear = check_grade(text)
    verdict = validate(linear)
    assert "open payload" in verdict and "source unchecked" in verdict, verdict
    validate(linear, mode="--termination")
    validate(linear, mode="--normalized", reject=True)
    validate(linear, mode="--recursive", reject=True)
    run(lean, "--schedule", plan, "--recursive", "(leaf bill)", reject=True)

    # Descent still holds with a missing leaf, a new local tree, or
    # an output that duplicates the first recursive answer.
    for changed in [
        replace(text, "mirLeaf : {0 x : coin} -> mirror (leaf x) (leaf x).", ""),
        replace(text, "owns : block {1 x : coin}", "owns : block {1 x : tree}"),
        replace(text.split("witness :")[0], "(node d c)", "(node c c)"),
    ]:
        source.write_text(changed)
        changed_plan = run(no, "--schedule", "mirror", source)
        validate(changed_plan, mode="--termination")
        run(checker, *verify, source)
        validate(changed_plan, reject=True)
    plan.write_text(linear)

    # The block field has its own grade even when no clause mentions it.
    source.write_text(replace(text, "borrow : block {w", "borrow : block {1"))
    borrowed = "world borrow 0\nlocal 0 many "
    changed = replace(linear, borrowed, replace(borrowed, "many", "1"))
    assert run(no, "--schedule", "mirror", source) == changed
    run(checker, *verify, source, reject=True)
    spare = "spare : type.\n" + replace(text, "{w x : coin}", "{w x : spare}")
    source.write_text(spare)
    run(checker, *verify, source, reject=True)
    open_plan = run(no, "--schedule", "mirror", source)
    validate(open_plan, reject=True)
    validate(open_plan, mode="--recursive", reject=True)
    frozen = check_grade(replace(spare, "%freeze coin tree mirror.",
                                 "%freeze coin tree mirror spare."))
    symbols = frozen.splitlines()[1].split()[1:]
    assert f"sort c{symbols.index('spare')}" in frozen.splitlines()
    validate(frozen)

    # Replay genuine LF proofs under the same schedule. Erased labels
    # neither consume an assumption nor compensate for an unused payload.
    plan.write_text(linear)
    proof = root / "live.proof"
    for binders, term, valid in [
        ("(1 a b : coin)", "a b => node (leaf b) (leaf a)", True),
        ("(1 a b : coin)", "a b => leaf a", False),
        ("(1 a : coin)", "a => node (leaf a) (leaf a)", False),
        ("(1 a : coin)", "a => shared a", False),
        ("(w a : coin)", "a => node (shared a) (leaf a)", True),
        ("(0 a : coin) (1 b : coin)", "a b => tag {a} b", True),
        ("(1 a b : coin)", "a b => tag {a} b", False),
        ("(0 a : coin)", "a => tag {bill} a", False),
        ("(1 a : coin) (0 x : coin) (1 b : coin)",
         "a x b => node (tag {x} b) (tag {x} a)", True),
    ]:
        source.write_text(text + f"\n%synth probe : pi {binders}. tree.")
        proof.write_text(f"probe = {term}.")
        run(checker, *verify, "--evidence", proof, source, reject=not valid)

    # A plan verdict does not discharge the source's synthesis request.
    tag = examples / "linked-continuation.no"
    validate(run(no, "--schedule", "tag", tag))
    proof.write_text("take = c k => k (make {c}) (mark c).")
    run(checker, "--verify-schedule", "tag", plan, tag, reject=True)
    run(checker, "--verify-schedule", "tag", plan, "--evidence", proof, tag)


def ordered_open():
    # Both constructors prove tag (wrap c) (mark c). The DAG contains
    # only the one it uses, while the plan orders both alternatives.
    text = (examples / "linked-continuation.no").read_text()
    rule = "make : {0 t : token} -> tag (wrap t) (mark t)."
    proof, dag = root / "open.proof", root / "open.dag"

    def compile_binding(family, assignment):
        proof.write_text(assignment)
        dag.write_text(run(checker, "--compile-proof", proof, source))
        run(checker, "--verify-schedule", family, plan, "--evidence", dag, source)

    for first, second in [("make", "also"), ("also", "make")]:
        rules = "\n".join(rule.replace("make", name) for name in (first, second))
        source.write_text(replace(text, rule, rules))
        plan.write_text(run(no, "--schedule", "tag", source))
        for name in (first, second):
            compile_binding("tag", f"take = c k => k ({name} {{c}}) (mark c).")
            report = run(lean, "--schedule", plan, "--ordered", dag, reject=name != first)
            if name == first:
                assert "accept ordered evidence" in report and "source verification" in report
            else:
                assert "valid open execution" in report and "first ordered proof" in report
        compile_binding("tag", f"take = c k => k ({first} {{c}}) (other c).")
        assert "invalid continuation link" in run(
            lean, "--schedule", plan, "--ordered", dag, reject=True)

    # The later proof stays shallow, even when the first proof exceeds
    # its expansion allowance. The checked source includes the binding.
    declarations = """
        coin : type. bill : coin.
        tree : type. leaf : coin -o tree. step : tree -o tree.
        copy : tree -> tree -> type. %mode copy +X -Y.
        base : {0 c : coin} -> copy (leaf c) (leaf c).
        recur : {0 x y : tree} -> copy x y -> copy (step x) (step y).
        direct : {0 x : tree} -> copy (step x) (step x).
        %block owns : block {1 c : coin}.
        %worlds (owns) (coin) (tree) (copy _ _).
        %terminates X (copy X _). %freeze coin tree copy.
    """
    source.write_text(declarations)
    plan.write_text(run(no, "--schedule", "copy", source))
    inner = "(step " * 125 + "(leaf c)" + ")" * 125
    tree = f"(step {inner})"
    source.write_text(declarations + f"""
        %synth take : pi (1 c : coin) (1 k : copy {tree} {tree} -> tree -o tree). tree.
    """)
    compile_binding("copy", f"take = c k => k (direct {{{inner}}}) {tree}.")
    reason = run(lean, "--schedule", plan, "--ordered", dag, reject=True)
    assert "exhausted expansion budget" in reason, reason


def typed_blocks():
    text = (examples / "typed-mirror.no").read_text()
    verify = ("--verify-schedule", "mirror", plan)
    source.write_text(text)
    original = run(no, "--schedule", "mirror", source)
    validate(original)
    validate(original, mode="--recursive", reject=True)
    run(checker, *verify, source)
    # A block field alias preserves both its grade and the indexed signature.
    alias = replace(text, "%block bind", "via : tm -> tp -> type = x a => of x a. %block bind")
    source.write_text(replace(alias, "{1 h : of x A}", "{1 h : via x A}"))
    run(checker, *verify, source)
    many = replace(text, "of x a -o tree", "of x a -> tree")
    source.write_text(many)
    changed = run(no, "--schedule", "mirror", source)
    assert changed == replace(original, "bind 2 1 visible", "bind 2 many visible")
    run(checker, *verify, source, reject=True)
    # Both tables have the plan property. Only one matches the source.
    validate(changed)
    run(checker, *verify, source)
    source.write_text(text)
    run(checker, *verify, source, reject=True)

    validate(replace(original, "bind 2 1 visible", "bind 2 invalid visible"), reject=True)

    # Repeated blocks supply distinct variables even at the same type.
    probe = """
        swapped : pi (0 x : tm) (1 d : of x base) (0 y : tm) (1 e : of y base).
          tree = x d y e => node (leaf e) (leaf d).
    """
    source.write_text(text + probe)
    run(no, source)
    for invalid in (many + probe, text + replace(probe, "leaf e", "leaf d")):
        source.write_text(invalid)
        run(no, source, reject=True)

    # Check the kernel matcher independently. A type may be chosen
    # from an older block, never from inside its own extension.
    local = "%block local : some {A : tp} block {0 a : tp} {0 x : tm} {1 h : of x A}."
    missing = "%block absent : some {A : tp} block {0 x : tm} {1 h : of x base}."
    pair = "(0 a : tp) (0 x : tm) (1 h : of x a)"
    for extra, world, fields, valid in [
        ("", "shared", "(0 x : tm) (w h : of x (arr base base))", True),
        ("", "shared", "(0 x : tm) (w h : of x (arr base (arr base base)))", False),
        ("", "ambient | bind", pair, True),
        (local, "local", pair, False),
        (local, "local", replace(pair, "of x a", "of x base"), True),
        (missing, "absent", "(0 x : tm) (1 h : of x base)", False),
    ]:
        source.write_text(text + f"""
            {extra}
            inspect : type.
            %worlds ({world}) (inspect).
            use : (pi {fields}. inspect) -> inspect.
        """)
        run(no, source, reject=not valid)


def constructor_visibility():
    # Both signatures have exactly the same grades and arities. Even an
    # unrestricted field can require braces in the generated certificate.
    visible = """
        tree : type. z : tree. s : tree -> tree.
        fold : tree -> tree -> type. %mode fold +X -Y.
        fz : fold z z. fs : {0 n : tree} -> fold (s n) z.
        %worlds () (fold _ _). %terminates X (fold X _). %freeze tree fold.
        %query fold (s z) _.
    """
    source.write_text(visible)
    normal = run(no, "--schedule", "fold", source)
    assert "\nsignature\n" not in normal
    proof = replay(normal, source, "(s z)")
    hidden = replace(visible, "s : tree ->", "s : {w n : tree} ->")
    source.write_text(hidden.replace("(s n)", "(s {n})").replace("(s z)", "(s {z})"))
    run(checker, "--verify-schedule", "fold", plan, source, reject=True)
    run(checker, "--verify-proof", proof, source, reject=True)
    marked = run(no, "--schedule", "fold", source)
    validate(marked, mode="--recursive")
    proof = replay(marked, source, "(s {z})")
    run(lean, "--schedule", plan, "--recursive", "(s z)", reject=True)
    validate(replace(marked, " many implicit\n", " many implicit implicit\n"),
             mode="--recursive", reject=True)
    source.write_text(visible)
    plan.write_text(marked)
    run(checker, "--verify-schedule", "fold", plan, source, reject=True)
    run(checker, "--verify-proof", proof, source, reject=True)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, plan = root / "case.no", root / "schedule"
    group_schedules()
    check_termination()
    constructor_inputs()
    ordered_replay()
    interleaved()
    constructor_visibility()
    live_blocks()
    ordered_open()
    typed_blocks()
    source_binding()
    alias_domains()
    matrix_binding()
    for name in ("stlc", "linear-stlc"):
        example = examples / (name + ".no")
        original = example.read_text()
        schedule = project(example)
        # The nested product in ofLam retains its complete graded context.
        alias = replace(original, "ofLam :", "via : tm -> tp -> type = x a => of x a. ofLam :")
        alias = replace(replace(alias, "of x A -", "via x A -"), "of (F x) B", "via (F x) B")
        source.write_text(alias)
        assert run(no, "--schedule", "pres", source) == schedule
        report = validate(schedule)
        check_transport(schedule)
        demand = "linear" if name == "linear-stlc" else "ordinary"
        assert f"closed {demand}" in validate(schedule, mode="--normalized")
        open_world(original, demand)
        mixed_world(original, demand)
        specialized_world(original, demand)
        contextual(original, demand)
        local_result(original, demand)
        source.write_text(replace(original, "(ofLam d) (ofLam d)", "(ofLam d) (ofLam f)"))
        run(no, "--schedule", "pres", source, reject=True)
        grade = "1" if name == "linear-stlc" else "w"
        assert "4 of 6 recursive inputs inherited" in report
        assert "index normalization" in report
        assert f"substitution under grade {grade} with arguments [0,{grade}]" in report
        validate(schedule, mode="--recursive", reject=True)

        # The same declaration names in a different constructor order
        # still permit local coverage, but do not justify the model link.
        permuted = replace(original, "evApp : eval M (lam F) -> eval N V ->",
                           "evApp : eval N V -> eval M (lam F) ->")
        source.write_text(replace(permuted, "(evApp e1 e2 e3)", "(evApp e2 e1 e3)"))
        assert "conditional on" not in validate(project(source))
        inputs, outputs = partial(example)
        for flag, matrix in (("--coverage", inputs), ("--output-coverage", outputs)):
            plan.write_text(matrix)
            run(lean, flag, plan)

        # A literal has type base. Requiring a witness at arrow type in
        # presApp leaves both individual coverage projections *identical*.
        dead = "{0 impossible : of (lit 0) (arr base base)} -> "
        source.write_text(replace(original, "presApp : ", "presApp : " + dead))
        assert partial(source) == (inputs, outputs)
        assert project(source, reject=True) != schedule

        # Parameter declarations can be interleaved with proof arguments.
        interleaved = replace(original,
            "{0 dv : of v a} -> {0 dw : of w b} ->\n"
            "  pres e1 d1 (ofLam db) ->\n  pres e2 d2 dv ->",
            "pres e1 d1 (ofLam db) ->\n  pi (0 dv : of v a). pres e2 d2 dv ->\n"
            "  {0 dw : of w b} ->")
        source.write_text(interleaved)
        assert partial(source) == (inputs, outputs)
        moved = project(source)
        assert moved != schedule
        canonical(validate(moved))
        validate(moved, mode="--normalized")
        reordered = replace(interleaved, "{0 m n v w : tm}", "{0 w n m v : tm}")
        source.write_text(reordered)
        reordered_plan = project(source)
        canonical(validate(reordered_plan))
        validate(reordered_plan, mode="--normalized")
        assert f"arguments [0,{grade}]" in validate(moved)
        source.write_text(replace(interleaved, "pi (0 dv", dead + "pi (0 dv"))
        assert partial(source) == (inputs, outputs)
        project(source, reject=True)

    # An additional typing for lambdas at base cannot be returned at
    # arrow type. At arrow type the same extra constructor defeats the
    # ofLam inversion even though every input case still has a rule.
    base = (examples / "stlc.no").read_text()
    for arrow in (False, True):
        args = "{0 f : tm -> tm} -> " + ("{0 a b : tp} -> " if arrow else "")
        ty = "(arr a b)" if arrow else "base"
        d = "(extra {f} {a} {b})" if arrow else "(extra {f})"
        extra = f"extra : {args}of (lam f) {ty}.\n"
        rule = f"presExtra : {args}pres (evLam {{f}}) {d} {d}.\n"
        source.write_text(replace(replace(base, "eval :", extra + "eval :"),
                                  "presApp :", rule + "presApp :"))
        plan.write_text(run(no, "--coverage", "pres", source))
        run(lean, "--coverage", plan)
        project(source, reject=arrow)

    # Untrusted schedules cannot read an unreturned variable, use an
    # undeclared level, pick the wrong index for a return or lose descent.
    schedule = project(examples / "stlc.no")
    first, second, third = [line for line in schedule.splitlines() if line.startswith("call ")]
    body, arg, result = [line.split()[-1] for line in schedule.splitlines()
                         if line.startswith("match ")]
    position = first.split()[1]
    for before, after in [
        (third, replace(third, arg, result)),
        (f"match {arg}", f"match v{position}"),
        (f"return {result}", f"return {arg}"),
        (first, replace(first, f"call {position}", "call 0")),
        (f"match {arg}", f"match {body}"),
        (second, " ".join(second.split()[:-2] + second.split()[-2:][::-1])),
        ("end\n", ""),
    ]:
        validate(replace(schedule, before, after), reject=True)

    # Exchanging d1 and d2, or e1 and e2, keeps a known, smaller input.
    # Only the joint match with the parent's declared field type detects
    # the wrong source index. The LF checker also rejects this change.
    for pos in (-1, -2, 2):
        fields = first.split()
        fields[pos] = second.split()[pos]
        wrong = replace(schedule, first, " ".join(fields))
        assert "no matching inherited field" in validate(wrong)
    source.write_text(replace(base, "pres e1 d1 (ofLam db)", "pres e1 d2 (ofLam db)"))
    run(no, "--schedule", "pres", source, reject=True)

    # Both axes must project at the same child shape, even though their
    # outer families coincide. A wrong sibling passes local coverage.
    zip_source = examples / "tree-zip.no"
    zipped = project(zip_source, family="zip")
    validate(zipped, mode="--termination")
    source.write_text(replace(zip_source.read_text(), "%terminates X (zip X _ _)",
                              "%terminates {X Y} (zip X Y _)"))
    validate(run(no, "--schedule", "zip", source), mode="--recursive")
    assert "accept recursive schedule zip" in validate(zipped, mode="--recursive")
    validate(zipped, mode="--normalized", reject=True)
    witness = root / "proof"
    witness.write_text(run(no, "--proof", zip_source))
    run(no, "--verify-proof", witness, zip_source)
    left, right = [line for line in zipped.splitlines() if line.startswith("call ")]
    wrong = replace(zipped, left, " ".join(left.split()[:-1] + right.split()[-1:]))
    assert "no matching inherited field" in validate(wrong)
    validate(wrong, mode="--recursive", reject=True)
    # A missing field cannot be silently supplied from the input.
    field = next(line for line in zipped.splitlines() if line.startswith("field "))
    domain = zipped.split(field + "\n", 1)[1].splitlines()[0]
    missing = replace(zipped, field + "\n" + domain + "\n", "")
    validate(missing)
    validate(missing, mode="--recursive", reject=True)
    validate(replace(zipped, field, field.rsplit(" ", 1)[0] + " invalid"), reject=True)

    # Numbering is lexical, independent of the kernel arena. Source
    # lookup is still restricted to the importing module's actual scope.
    source.write_text("noise : type. unused : noise.\n" + base)
    assert project(source) == schedule
    tree = (examples / "tree-fold.no").read_text().split("%query")[0]
    (root / "Tree.no").write_text(tree)
    source.write_text("%import Tree. %open Tree.")
    folded = project(source, family="fold")
    assert folded == project(source, family="Tree::fold")
    validate(folded, mode="--recursive")
    (root / "Thin.no").write_text("%import Tree.")
    source.write_text("%import Thin.")
    run(no, "--schedule", "Tree::fold", source, reject=True)

print("Indexed schedules: binder coverage, indexed returns, descent and inherited inputs")
