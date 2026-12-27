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
    # Flag order preserves both the function and its eta expansion.
    forms = {}
    for row in run("--bit-depth", "4", goal).splitlines():
        bits, expected = row.split()[0], row.partition(") ")[2] + "\n"
        assert run("--proof", goal, "--bits", bits) == run("--bits", bits, "--proof", goal) == expected
        graph = run("--proof-graph", goal, "--bits", bits)
        assert graph == run("--bits", bits, "--proof-graph", goal)
        forms[expected] = graph
    assert set(forms) == {"apply = f => f\n", "apply = f x => f x\n"}
    assert len(set(forms.values())) == 2
    assert run("--proof-graph", goal) == forms[run("--proof", goal)]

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
    # The last short application is available at the boundary in both
    # modes. Depth four falls short and five suffices without any bits.
    term = run(*depth, "--proof", chain)
    for mode in [(), ("--bits", "-")]:
        run(chain, *mode, "--synth-depth", "4", "--proof", reject=True)
        assert run(chain, *mode, "--proof", "--synth-depth", "5") == term
    assert run(chain, "--bits", "-", "--synth-depth", "5") == "- [0/1, 1/1) " + term
    assert term.startswith("found = go6 (") and term.strip() in run(chain, *depth)
    graph = run(chain, "--proof-graph", *depth)
    assert graph.startswith("NO-LF-1\n")
    for mode in [("--bits", "-"), ("--draw",), ("--bit-depth", "0"), ("--luby", "100000")]:
        assert run(*mode, chain, *depth, "--proof-graph") == graph
    proof = root / "checked"
    for evidence in [term, graph]:
        proof.write_text(evidence)
        assert run("--verify-proof", proof, chain).startswith("verified 1 ")

    # The earlier head wins as soon as the bound admits it. The
    # shorter proof keeps its address even after the winner changes.
    shorter = "src : type\ndst : type\nx : src\nf : src -o dst\nfinish : dst -o t6\n"
    chain.write_text(text.replace("%synth", shorter + "%synth"))
    short = "found = finish (f x)\n"
    assert run("--proof", chain) == run("--proof", "--bits", "1", chain) == short
    run("--proof", "--bits", "0", chain, reject=True)
    assert run("--proof", "--synth-depth", "5", chain) == run(*depth, "--proof", chain) == term
    for bit, expected in [("0", term), ("1", short)]:
        evidence = run("--proof", "--bits", bit, "--synth-depth", "5", chain)
        assert evidence == run(*depth, "--proof", "--bits", bit, chain) == expected
        proof.write_text(evidence)
        assert run("--verify-proof", proof, chain).startswith("verified 1 ")

    # A source may contain several obligations. Only actual synthesis
    # requests consume this option, including those before a query.
    article = chain.with_suffix(".lno")
    mixed = text + "%synth again : t6\np : t6 -> type\nyes : p found\n%query p found\n"
    article.write_text("Notes\n\n" + "".join("> " + line for line in mixed.splitlines(True)))
    # The second fill can reuse found or reconstruct it independently.
    assert run(*depth, "--bits", "-", article) == "- [0/1, 1/1) need_bit 2\n"
    assert "need_bit 2" in run(*depth, "--bits", "-", "--proof", article, reject=True)
    for bit, again in [("0", "again = found\n"), ("1", term.replace("found", "again"))]:
        evidence = run("--bits", bit, *depth, "--proof", article)
        assert evidence == term + again + "%check yes : (p found)\n"
        if bit == "0":
            assert run(*depth, "--proof", article) == evidence
        proof.write_text(evidence)
        assert run("--verify-proof", proof, article).startswith("verified 3 ")
    article.write_text("%synth prose : type\n\n> t : type\n> x : t # %synth fake : t\n")
    assert "%synth" in run(*depth, article, reject=True)
    article.write_text("> p : type\n> yes : p\n> %query p\n")
    for mode in [(), ("--bits", "-")]:
        assert "%synth" in run("--proof", *mode, article, *depth, reject=True)

    # A late failure under x leaves 2**133 combinations of earlier
    # answers in its subtree. Give y a turn within the same step budget.
    wide = root / "wide.no"
    n = 133
    wide.write_text(
        "%use foundation\na : type\nx : a\ny : a\np : a -> type\npx : p x\npy : p y\n"
        "r : a -> type\nry : r y\n%synth pick : a\n" + "%query p _\n" * n + "%query r pick\n")
    assert run("--bits", "0" * (n + 1), wide).endswith(" no_answer\n")
    evidence = run("--steps", "10000", "--proof", wide)
    assert evidence == run("--proof", "--bits", "1" + "0" * n, wide)
    assert evidence == "pick = y\n" + "%check px : (p x)\n" * n + "%check ry : (r pick)\n"
    proof.write_text(evidence)
    assert run("--verify-proof", proof, wide) == f"verified {n + 2} LF obligations\n"

    # Higher-order and direct facts can prove the same query. Each
    # witness has one address and all three survive answer enumeration.
    routes = root / "routes.no"
    preamble = "a : type\nx : a\n%synth pick : a\ntoken : type\n"
    family = preamble + "tm : type\nid : tm\np : tm -> type\n"
    bridge = "bridge : (token -o token) -> p id\n"
    routes.write_text(family + bridge + "%query all p id\n")
    assert run("--bits", "-", routes) == "- [0/1, 1/1) pick = x\np id\n"
    mixed = family + "first : p id\nsecond : p id\n" + bridge
    routes.write_text(mixed + "%query all p id\n")
    assert run(routes) == "p id\n" * 3
    draws = run("--draw", routes).splitlines()
    assert sorted(line.split()[0] for line in draws[::2]) == ["0", "10", "11"]
    assert draws[1::2] == ["p id"] * 3
    routes.write_text(mixed + "%query p id\n")
    for bits, rule in [("0", "bridge"), ("10", "first"), ("11", "second")]:
        evidence = run("--proof", "--bits", bits, routes)
        assert evidence.startswith(f"pick = x\n%check {rule} ")
        proof.write_text(evidence)
        assert run("--verify-proof", proof, routes) == "verified 2 LF obligations\n"

    # The arithmetic setup fixes the input before any proof is admissible.
    routes.write_text(preamble + "p : nat -> type\nok : p 2\n"
                      "wrong : (token -o token) -> p 3\n%query all p (1+1)\n")
    assert run(routes) == "p 2\n"
    assert run("--bits", "-", routes) == "- [0/1, 1/1) pick = x\np 2\n"

    # Two fills give three derivations of p 1, one of p 2 and two
    # failed intervals. The public draw agrees with two direct facts.
    sample = root / "answers.no"
    prefix = "one : nat = 1\nother : nat = 2\n%synth pick : nat\n"
    problem = prefix + "p : nat -> type\nvia : p pick\nfixed : p 1\nbad : lt 1 0 -> p 3\n"
    draw = ("--draw-answers", "--weight", "via=2")
    for seed in ("1", "3"):
        sample.write_text("p : nat -> type\na : p 1\nb : p 2\n%query all p _")
        reference = run("--draw-answers", "--seed", seed, sample)
        sample.write_text(problem + "%query all p _")
        flags = (*draw, "--seed", seed)
        assert run(*flags, sample) == reference
        run(*flags, "--proof", sample, reject=True)
        sample.write_text(problem + "%query p _")
        answer = run(*flags, sample)
        assert answer == reference.splitlines(True)[0]
        text = run(*flags, "--proof", sample)
        assert f": ({answer.strip()})" in text and text.startswith("pick = ")
        proof.write_text(text)
        graph = run(*flags, "--proof-graph", sample)
        assert run("--compile-proof", proof, sample) == graph
        for evidence in (text, graph):
            proof.write_text(evidence)
            assert run("--verify-proof", proof, sample) == "verified 2 LF obligations\n"

    # Each signed preimage works with either fill. Retain the entire
    # first witness for the sole key, including its original input.
    sample.write_text(prefix + "p : int -> type\na : p 4\n%query p (int_mul X X)")
    assert run("--draw-answers", sample) == "p 4\n"
    census = subprocess.run([no, "--draw-answers", "--proof", "--trace-draws", sample],
                            check=True, text=True, capture_output=True, cwd=root, timeout=10)
    assert "class paths=4 mass=0b1 p 4" in census.stderr
    first = census.stderr.split(" [", 1)[0].split()[-1]
    assert census.stdout == run("--range", "--bits", first, "--proof", sample)
    assert census.stdout.splitlines()[-1] in ("%inputs 2", "%inputs -2")
    proof.write_text(census.stdout)
    assert run("--verify-proof", proof, sample) == "verified 2 LF obligations\n"

    sample.write_text(prefix + "p : nat -> type\nbad : lt 1 0 -> p 3\n%query p _")
    assert run(*draw, sample) == "no_answer\n"
    run(*draw, "--proof", sample, reject=True)
    # Even after a successful path, neither an unbounded query nor
    # an unassigned type in another synthesis branch permits a draw.
    partial = prefix + "p : nat -> type\nok : p 1\nopen : (0 x : nat) -> p x\n%query p _"
    blocked = ("out : type\nsafe : out\nrule : {0 t : type}. (t -o t) -o out\n"
               "%synth chosen : out\np : nat -> type\nok : p 1\n%query p _")
    for incomplete in [partial, blocked]:
        sample.write_text(incomplete)
        assert run("--proof", sample).endswith("%check ok : (p 1)\n")
        for flags in [(), ("--proof",), ("--proof-graph",)]:
            assert "unresolved" in run(*draw, *flags, sample, reject=True)
            assert "budget_exhausted" in run(*draw, *flags, "--steps", "1", sample, reject=True)

print("CLI: one operation, one certificate and valid modifiers in either order")
