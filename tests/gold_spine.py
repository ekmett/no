"""Check LF inhabitation from a source and Gold proof alone."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: gold_spine.py NO_CHECK NO_LEAN NO_GOLD NO_LEAN_PROJECTION")

check, lean, gold, projection = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def run(tool, *args, reject=False):
    p = subprocess.run([tool, *args], cwd=root, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=120, umask=0 if args[0] == "--prove-gold-spine" else -1)
    assert p.returncode == (1 if reject else 0), (args, p.stdout[:120], p.stderr[:300])
    if reject:
        assert p.stderr and not p.stdout, args
    return p.stdout


def opening(source, body):
    term.write_text(f"{source.stem} = {body}\n")
    dag.write_bytes(run(check, "--compile-proof", term, source))
    term.unlink()
    run(check, "--verify-proof", dag, source)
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
    # A checked declaration after the goal is valid LF but outside the
    # supported projection. The same graph still passes ordinary replay.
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


def verify(source, mode, *, derived=False):
    run(gold, "verify", mode, plan, proof)
    plan.unlink()
    assert list(root.iterdir()) == [proof]
    status = run(projection, "--verify-gold-spine", mode, source, proof)
    claim = (b"inhabitation from checked data and definitions" if derived else
             b"inhabitation relative to the declared globals")
    assert claim in status, status
    assert b"$values" not in status and b"NO-LF-1" not in status, status
    if source.suffix == ".lno":
        # The writer must bind the original prose even on equal-length edits.
        refuse(mode, "edit.lno", source.read_bytes().replace(b"Two", b"Any"))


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
    verify(source, "plain", derived=True)
    for edit in (changed, bodies.replace("keep tick", "tick")):
        install(edit)
        assert run(lean, "--spine-plan", source) != public
        run(projection, "--verify-gold-spine", "plain", source, proof, reject=True)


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
    for case in [
        (pair, "padded", "x y => <f x y, f x y>", "x y => <f y x, f x y>",
         b"b & b", b"b"),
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

print("Lean verified Core and indexed LF inhabitation from source and Gold proof alone")
