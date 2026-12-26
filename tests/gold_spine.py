"""Check LF inhabitation from a source and Gold proof alone."""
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
                       capture_output=True, timeout=120)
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


def exercise(source, mode, left, right, old, new):
    plan.write_bytes(run(lean, "--spine-plan", source))

    # Two valid inhabitants choose different routes on this one plan.
    # Linking to a specific graph checks more than bare inhabitation.
    first = opening(source, left)
    second = opening(source, right)
    assert first != second
    record.write_bytes(first)
    run(lean, "--link-spine", source, plan, record, dag, reject=True)
    dag.unlink()
    run(lean, "--link-spine", source, plan, record)

    # Pay for just one proof. Discard every private file and even the
    # public plan before asking Lean to reconstruct it from the source.
    run(gold, "prove", mode, plan, record, proof)
    record.unlink()
    run(gold, "verify", mode, plan, proof)
    plan.unlink()
    assert list(root.iterdir()) == [proof]
    status = run(projection, "--verify-gold-spine", mode, source, proof)
    assert b"inhabitation" in status, status
    assert b"$values" not in status and b"NO-LF-1" not in status, status
    other = "plain" if mode == "padded" else "padded"
    run(projection, "--verify-gold-spine", other, source, proof, reject=True)

    def refuse(name, data):
        changed = root / name
        changed.write_bytes(data)
        run(lean, "--spine-plan", changed)  # Still a supported LF obligation.
        run(projection, "--verify-gold-spine", mode, changed, proof, reject=True)
        changed.unlink()

    original = source.read_bytes()
    assert original.rstrip().endswith(old)
    refuse("changed" + source.suffix, original.rstrip().removesuffix(old) + new + b"\n")
    if source.suffix == ".lno":
        # The original spelling is public, including prose. Neither an
        # equal-length edit nor the exact unlit text may reuse this proof.
        refuse("edit.lno", original.replace(b"Two", b"Any"))
        masked = b"\n".join(b" " + row[1:] if row.startswith(b">") else b" " * len(row)
                            for row in original.split(b"\n"))
        refuse("masked.no", masked)
        bad = root / "bad.lno"
        for data in (original.replace(b"\n\n", b"\n"), b"\xff" + original[1:]):
            bad.write_bytes(data)
            run(lean, "--spine-plan", bad, reject=True)
            run(projection, "--verify-gold-spine", mode, bad, proof, reject=True)
        bad.unlink()
    proof.write_bytes(proof.read_bytes()[:-1])
    run(projection, "--verify-gold-spine", mode, source, proof, reject=True)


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

print("Lean verified Core and indexed LF inhabitation from source and Gold proof alone")
