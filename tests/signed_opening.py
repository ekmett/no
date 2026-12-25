"""Exercise signed source links across a checked change of destination order."""
from pathlib import Path
import subprocess
import tempfile

if not __debug__:
    raise SystemExit("Assertions are required")

root = Path(__file__).resolve().parents[1]
lean = root / "formal/.lake/build/bin/no-lean"
proof = root / "proof/target/release/no-replay"
no = root / "target/release/no"
check = root / "target/release/no-check"
cases = {
    "square": ("16", "int_mul (sub X 126) (sub X 126)", [(124,), (128,)]),
    "sum": ("8", "int_add X Y", [(1, 3), (3, 1)]),
}


def run(*args, reject=False, cwd=root):
    result = subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=60)
    if reject:
        assert result.returncode == 1 and not result.stdout, result
    else:
        assert result.returncode == 0, result
    return result.stdout


def driver(mode, directory):
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "SignedOpeningCases.lean",
        mode, directory, cwd=root / "formal")


def body(plan, full):
    """Compute payload bytes independently from declarations and a full vector."""
    header, *decls = plan.read_text().splitlines()
    size = int(header.split()[1]) // 8
    tag, *words = full.read_text().split()
    assert tag == "$values"
    values = iter(map(int, words))
    expanded = bytearray()
    for line in decls:
        if line == "v":
            value = next(values)
        elif line.startswith("k "):
            value = int(line.split()[1])
        else:
            continue
        expanded.extend(value.to_bytes(size, "little"))
    assert next(values, None) is None
    return expanded


def prepare(folder, name, width, expression, answers):
    folder.mkdir()
    (folder / "width").write_text(width)
    source = folder / "source.no"
    source.write_text(f"{name} : int -> type = z => not (lt z 0) & ne z 3 & lt z 10.\n"
                      f"%query {name} ({expression}).\n")
    plan = folder / "original.air"
    plan.write_text(run(lean, "--signed-plan", width, source))
    for label, hidden in zip(["left", "right"], answers, strict=True):
        answer = folder / f"{label}.answer"
        full = folder / f"{label}.original"
        claim = folder / f"{label}.claim"
        graph = folder / f"{label}.graph"
        inputs = " ".join(map(str, hidden))
        answer.write_text(f"$values 4 {inputs}\n")
        full.write_text(run(lean, "--signed-values", width, source, answer))
        claim.write_text(run(lean, "--link-signed", width, source, plan, full))
        assert claim.read_text().splitlines() == [
            f"%check decide : ({name} 4).", f"%inputs {inputs}."
        ]
        run(check, "--verify-proof", claim, source)
        graph.write_text(run(check, "--compile-proof", claim, source))
        run(check, "--verify-proof", graph, source)


def live_draws(folder):
    source = folder / "source.no"
    plan = folder / "original.air"
    graph = folder / "selected.graph"

    def selected(*options):
        text = run(no, "--proof", *options, source)
        graph.write_text(run(no, *options, "--proof-graph", source))
        run(check, "--verify-proof", graph, source)
        return text

    # Let the draw choose both the key and its retained private input.
    text = selected("--draw-answers")
    claim = folder / "selected.claim"
    claim.write_text(text)
    assert graph.read_text() == run(check, "--compile-proof", claim, source)

    # Enumerate the original paths without deduplicating keys, then
    # replay both preimages of 4 by address. No ordering is prescribed.
    labels = {(folder / f"{side}.claim").read_text(): side for side in ("left", "right")}
    paths = folder / "paths.no"
    paths.write_text(source.read_text().replace("%query square", "%query all square"))
    seen = set()
    for row in run(no, "--draw", paths).splitlines():
        if not row.endswith(" square 4"):
            continue
        text = selected("--range", "--bits", row.split()[0])
        side = labels[text]
        seen.add(side)
        assert graph.read_bytes() == (folder / f"{side}.graph").read_bytes()
        for other in labels.values():
            linked = run(lean, "--link-signed", "16", source, plan,
                         folder / f"{other}.original", graph, reject=other != side)
            if other == side:
                assert linked == text
    assert seen == {"left", "right"}


def signed_roots(folder):
    """Each live address retains its own signed operand, including in the graph."""
    source = root / "examples/signed-square.no"
    plan = folder / "square.air"
    plan.write_text(run(lean, "--signed-plan", "8", source))
    paths = folder / "roots.no"
    paths.write_text(source.read_text().replace("%query ", "%query all "))
    graph = folder / "root.graph"
    record = folder / "root.values"
    inputs = []
    for row in run(no, "--draw", paths).splitlines():
        options = ("--range", "--bits", row.split()[0])
        graph.write_text(run(no, "--proof-graph", *options, source))
        run(check, "--verify-proof", graph, source)
        record.write_text(run(lean, "--signed-values", "8", source, graph))
        text = run(lean, "--link-signed", "8", source, plan, record, graph)
        assert text == run(no, "--proof", *options, source)
        x = int(text.splitlines()[-1].removeprefix("%inputs ").removesuffix("."))
        assert row.endswith(f" positiveDigit {x*x}")
        inputs.append(x)
    assert sorted(inputs) == [-3, -2, -1, 1, 2, 3]


def late(folder):
    """Independently encode two private completions of one late key."""
    folder.mkdir()
    source = folder / "source.no"
    source.write_text(
        "p : int -> int -> int -> type = x y z => "
        "lt (int_mul (int_add x x) (int_add x 2)) 30 & "
        "not (ne (int_mul 2 x) (int_mul 3 y)) & ne z (-1). "
        "%query p _ _ (int_add (int_mul 0 (of_nat (2-T))) (int_mul (sub T 1) (sub T 1))).")
    plan = folder / "original.air"
    plan.write_text(run(lean, "--signed-plan", "8", source))
    for label, hidden in (("left", 0), ("right", 2)):
        answer = folder / f"{label}.answer"
        answer.write_text(f"$values 0 0 1 {hidden}\n")
        full = folder / f"{label}.original"
        full.write_text(run(lean, "--signed-values", "8", source, answer))
        compact = folder / f"{label}.compact"
        compact.write_text(run(proof, "--boundary", plan, full))
        claim = folder / f"{label}.claim"
        claim.write_text(run(lean, "--link-signed", "8", source, plan, compact))
        assert claim.read_text().splitlines() == ["%check decide : (p 0 0 1).",
                                                  f"%inputs {hidden}."]
        run(check, "--verify-proof", claim, source)


def prove(folder, label, kind, boundary):
    width = (folder / "width").read_text()
    plan = folder / f"{kind}.air"
    full = folder / f"{label}.{kind}"
    nonce = folder / f"{label}.{kind}.nonce"
    short = run(proof, "--boundary", plan, full)
    if kind == "original":
        boundary.write_text(short)
    else:
        assert boundary.read_text() == short
    pin = run(proof, "--commit", plan, boundary, nonce).strip()
    results = []
    for encoding, record in [("full", full), ("compact", boundary)]:
        file = folder / f"{label}.{kind}.{encoding}.fri"
        statement = run(proof, "--prove-fri", pin, plan, record, nonce, file).strip()
        for opening in full, boundary:
            run(proof, "--verify-projection", pin, plan, opening, nonce, statement, file)
        results.append((pin, nonce, statement, file))
        linked = run(lean, "--link-signed", width, folder / "source.no", plan, record,
                     folder / f"{label}.graph", reject=(kind == "ordered"))
        if kind == "original":
            assert linked == (folder / f"{label}.claim").read_text()
    return results[-1]


def verify(folder):
    opened = {}
    for label in "left", "right":
        boundary = folder / f"{label}.compact"
        for kind in "original", "ordered":
            opened[label, kind] = prove(folder, label, kind, boundary)
    assert (folder / "left.compact").read_bytes() != (folder / "right.compact").read_bytes()
    for (label, kind), (pin, nonce, claim, file) in opened.items():
        plan = folder / f"{kind}.air"
        other = "left" if label == "right" else "right"
        alternate = "original" if kind == "ordered" else "ordered"
        boundary = folder / f"{label}.compact"
        # Exchange only the hidden completion, or only the plan while
        # keeping the compact opening, nonce and expected pin fixed.
        run(proof, "--verify-projection", pin, plan, folder / f"{other}.compact",
            nonce, claim, file, reject=True)
        candidate = folder / f"{alternate}.air"
        run(proof, "--verify-projection", pin, candidate, boundary,
            nonce, claim, file, reject=True)
        # The other plan also has a valid opening under its own pin.
        other_pin, salt, _, _ = opened[label, alternate]
        run(proof, "--verify-projection", other_pin, candidate, boundary,
            salt, claim, file, reject=True)


run("lake", "env", "lean", "-DwarningAsError=true", "--run", "EvidenceDrawCases.lean",
    check, cwd=root / "formal")

with tempfile.TemporaryDirectory() as work:
    directory = Path(work)
    (directory / "cases").write_text("\n".join(cases) + "\n")
    for name, inputs in cases.items():
        prepare(directory / name, name, *inputs)
    square = directory / "square"
    live_draws(square)
    signed_roots(directory)
    run(lean, "--signed-values", "8", square / "source.no", square / "left.answer")
    run(lean, "--signed-values", "8", square / "source.no", square / "right.answer", reject=True)
    # Compare signed numeric order with the same projection at two widths.
    shift = directory / "shift.no"
    shift.write_text("shift : int -> type = z => not (lt z (-50)) & lt z 50.\n"
                     "%query shift (sub 120 (int_mul X X)).\n")
    assert run(lean, "--answer-support", shift).splitlines() == [
        "shift (-49)", "shift (-24)", "shift (-1)", "shift 20", "shift 39"
    ]
    driver("prepare", directory)
    for name in cases:
        verify(directory / name)
    late(directory / "late")
    driver("check", directory)
    for name in cases:
        folder = directory / name
        for label in "left", "right":
            expected = body(folder / "ordered.air", folder / f"{label}.ordered")
            assert (folder / f"{label}.body").read_bytes() == expected
    print("Checked signed computed queries, width-sensitive ranks, hidden completions and separately pinned statements")
