"""Every successful invocation must perform the one operation requested."""
from pathlib import Path
import subprocess
import sys
import tempfile

no = Path(sys.argv[1]).resolve()
examples = Path(__file__).resolve().parents[1] / "examples"
goal, clues = examples / "apply.no", examples / "sudoku.clues"


def run(*args, reject=False):
    p = subprocess.run([no, *args], text=True, capture_output=True,
                       stdin=subprocess.DEVNULL, cwd=root, timeout=10)
    if reject:
        assert p.returncode == 2 and not p.stdout and p.stderr, (args, p)
        return p.stderr
    assert p.returncode == 0, (args, p)
    return p.stdout


with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    for path, verify, produce in [
        (clues, "--verify-unique", "--unique"),
        (goal, "--verify-unique-term", "--unique-term"),
        (goal, "--term-witness", "--term-air"),
        (goal, "--verify-proof", "--proof"),
    ]:
        # Even if discovery could succeed, a missing or replaced certificate
        # must never disappear behind another operation or an early exit.
        for other in (produce, "--help", "--lsp"):
            for args in [(verify, "missing", other), (other, verify, "missing")]:
                error = run(*args, path, reject=True)
                assert "cannot read" not in error, error
        error = run(verify, "missing", verify, "replacement", path, reject=True)
        assert "cannot read" not in error, error

    for left, right in [
        (("--anf",), ("--witness",)),
        (("--proof-graph", "--draw"), ("--proof",)),
        (("--term-air",), ("--synth-trace",)),
        (("--core", "apply"), ("--no-jit",)),
        (("--steps", "0"), ("--steps", "10000")),
        (("--draw", "--seed", "1"), ("--seed", "2")),
        (("--bits", "-"), ("--cold",)),
        (("--cases", "absent"), ("--air", "16")),
    ]:
        for args in [(*left, *right), (*right, *left)]:
            error = run(*args, "absent", reject=True)
            assert "cannot read" not in error, error

    tape = root / "tape"
    tape.write_text("NO-COLUMNS-1 2 1 1 0 0 7 9 x")
    assert run(tape) == "NO-COLUMNS-1 1 2\n"
    for mode in ("--anf", "--witness", "--jit-proof"):
        run(mode, tape, reject=True)
    assert "cannot read" not in run("--verify-unique", "--unique", clues, reject=True)
    assert "unknown option" in run("--verfy-unique", reject=True)
    run("--cold", "--draw", goal, reject=True)
    assert "cannot read" not in run("--steps", "1", "--verify-unique", "absent", clues, reject=True)
    assert run("--proof", goal, "--bits", "-") == run(
        "--bits", "-", "--proof", goal) == "apply = f x => f x\n"
    assert run("--proof-graph", goal, "--bits", "-") == run(
        "--bits", "-", "--proof-graph", goal) == run("--proof-graph", goal)

    # Check the depth modifier before touching paths owned by other commands.
    depth = ("--synth-depth", "6")
    for args in [
        depth, ("--term-air",), ("--synth-air",), ("--synth-trace",),
        ("--core", "apply"), ("--anf",), ("--jit-proof",), ("--witness",),
        ("--certify", "missing"), ("--publish", "missing"), ("--draw-answers",),
        ("--verify-proof", "missing"), ("--compile-proof", "missing"),
    ]:
        for order in [(*depth, *args), (*args, *depth)]:
            assert "cannot read" not in run(*order, "absent", reject=True)
    for raw in ("", "-1", "+4", "1.5", "257", "9" * 100):
        assert "cannot read" not in run("--synth-depth", raw, "absent", reject=True)
    run("--synth-depth", reject=True)
    run("--synth-depth", "--proof", goal, reject=True)
    run(*depth, tape, reject=True)
    run("--synth-depth=4", goal, reject=True)

    identity = root / "public.no"
    identity.write_text("a : type\npublic %synth ident : a -o a\n")
    for limit in ("0", "256"):
        assert run(identity, "--synth-depth", limit, "--proof") == run("--proof", identity)

    # Six successive applications have one derivation. Raising the bound
    # admits it without changing the step allowance or evidence format.
    chain = root / "six links.no"
    text = "".join(f"t{i} : type\n" for i in range(7)) + "base : t0\n"
    text += "".join(f"go{i} : t{i-1} -o t{i}\n" for i in range(1, 7))
    text += "%synth found : t6\n"
    chain.write_text(text)
    assert "unresolved" in run("--proof", chain, reject=True)
    assert run("--bits", "-", chain) == run(chain, "--bits", "-", "--synth-depth", "4")
    assert "budget" in run("--steps", "1", *depth, "--proof", chain, reject=True)
    # Ordinary search can finish with a short application. A paid walk
    # must choose that head too, so it still needs one more level.
    assert run(chain, "--bits", "-", "--synth-depth", "5").endswith(" unresolved\n")
    run(chain, "--bits", "-", "--synth-depth", "5", "--proof", reject=True)
    term = run(*depth, "--proof", chain)
    assert run(chain, "--proof", "--synth-depth", "5") == term
    assert term.startswith("found = go6 (") and term.strip() in run(chain, *depth)
    graph = run(chain, "--proof-graph", *depth)
    assert graph.startswith("NO-LF-1\n")
    for mode in [("--bits", "-"), ("--draw",), ("--bit-depth", "0"), ("--luby", "100000")]:
        assert run(*mode, chain, *depth, "--proof-graph") == graph
    proof = root / "checked"
    for evidence in [term, graph]:
        proof.write_text(evidence)
        assert run("--verify-proof", proof, chain).startswith("verified 1 ")

    # A previously successful search keeps its original winner even
    # when an earlier declaration now has a sufficiently deep proof.
    shorter = "src : type\ndst : type\nx : src\nf : src -o dst\nfinish : dst -o t6\n"
    chain.write_text(text.replace("%synth", shorter + "%synth"))
    assert run("--proof", chain) == run(*depth, "--proof", chain) == "found = finish (f x)\n"

    # A source may contain several obligations. Only actual synthesis
    # requests consume this option, including those before a query.
    article = chain.with_suffix(".lno")
    mixed = text + "%synth again : t6\np : t6 -> type\nyes : p found\n%query p found\n"
    article.write_text("Notes\n\n" + "".join("> " + line for line in mixed.splitlines(True)))
    for mode in [(), ("--bits", "-")]:
        evidence = run(*mode, *depth, "--proof", article)
        assert evidence.startswith(term + "again = ") and "%check yes" in evidence
        proof.write_text(evidence)
        assert run("--verify-proof", proof, article).startswith("verified 3 ")
    article.write_text("%synth prose : type\n\n> t : type\n> x : t # %synth fake : t\n")
    assert "%synth" in run(*depth, article, reject=True)
    article.write_text("> p : type\n> yes : p\n> %query p\n")
    for mode in [(), ("--bits", "-")]:
        assert "%synth" in run("--proof", *mode, article, *depth, reject=True)

print("CLI: one operation, one certificate and valid modifiers in either order")
