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
    # Certify each proposal before committing to it. The verifier only
    # sees its signature, and a later failure cannot print a valid prefix.
    signature = root / "signature.no"
    signature.write_text("a : type\n")
    producer = root / "producer.no"
    certify = ("--certify", signature, producer)
    query = "%query test _ _\n"
    valid = "%rule pass : test nat 7\n"
    for value, reason in [("(-1)", "type mismatch"), ("[1]", "ground LF"),
                          ("private", "unknown LF name private")]:
        invalid = f"private : nat\n%rule try : test nat {value}\n"
        producer.write_text(invalid + query)
        assert reason in run(*certify, reject=True)
        producer.write_text(invalid + valid + query)
        assert run(*certify) == "%check 7 : nat\n"
    producer.write_text(valid + query + query)
    assert run(*certify) == "%check 7 : nat\n" * 2
    producer.write_text(valid + query + "%query test nat 8\n")
    assert "no ground certificate" in run(*certify, reject=True)
    producer.write_text(valid + "%rule invalid : test nat (-1)\n" + query + "%query test nat (-1)\n")
    assert "type mismatch" in run(*certify, reject=True)
    signature.write_text("a : missing\n")
    assert "unknown LF name missing" in run(*certify, reject=True)

    # The receiver reaches the check only after selecting its binding.
    # A missing name in a proposed proof invalidates just that proposal.
    # The same name in the source is a diagnostic for the whole request.
    receiver = ("%synth n : nat\nmark : nat -> type\nlater : mark 37\n"
                "%check later : mark n\n")
    signature.write_text(receiver + "%query mark n\n")
    producer.write_text("%rule bad : send (mark n) missing\n"
                        "%rule good : send (mark n) later\n%query send _ _\n")
    claim = root / "claim.proof"
    claim.write_text(run(*certify))
    assert claim.read_text() == "n = 37\n%check later : (mark n)\n"
    assert run("--verify-proof", claim, signature) == "verified 2 LF obligations\n"
    signature.write_text(receiver + "bad : missing\n%query mark n\n")
    assert "unknown LF name missing" in run(*certify, reject=True)

    # A missing source head cannot be repaired by another number.
    # An explicit address still reports the selected path's failure.
    direct = root / "direct.no"
    request = "%synth n : nat\n%query missing n\n"
    direct.write_text(request)
    for flags in ((), ("--no-jit",)):
        for mode in ((), ("--proof",)):
            assert "undefined relation missing/1" in run(*flags, *mode, direct, reject=True)
        assert "rejected: undefined relation missing/1" in run(*flags, "--bits", "0", direct, reject=True)
    assert "requires typed queries" in run("--proof-graph", direct, reject=True)

    # The final program owns the query. Later declarations can supply
    # an ordinary rule or a typed proof. A failed callback is local.
    for flags in ((), ("--no-jit",)):
        direct.write_text(request + "%rule late : missing X\n")
        assert run(*flags, direct) == "missing n\n"
        direct.write_text(request + "missing : nat -> type\nyes : missing 37\n")
        claim.write_text(run(*flags, "--proof-graph", direct))
        run("--verify-proof", claim, direct)
        direct.write_text("t : type\nx : t\n%synth pick : t\n"
                          "%rule apply : F A -> try F A\n"
                          "%rule bad : try missing pick -> out\n"
                          "%rule good : out\n%query out\n")
        assert run(*flags, direct) == "out\n"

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
        ("--certify", "missing"), ("--publish", "missing"),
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

    # Ordinary first-answer search can follow the whole forced chain.
    # Addressed search still defaults to four backward steps.
    chain = root / "six links.no"
    text = "".join(f"t{i} : type\n" for i in range(7)) + "base : t0\n"
    text += "".join(f"go{i} : t{i-1} -o t{i}\n" for i in range(1, 7))
    text += "%synth found : t6\n"
    chain.write_text(text)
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
    assert run(chain, "--proof-graph") == graph
    assert run(chain, "--synth-depth", "256", "--bits", "-", "--proof-graph") == graph
    for mode in [("--bits", "-"), ("--draw",), ("--bit-depth", "0"), ("--luby", "100000")]:
        assert run(*mode, chain, *depth, "--proof-graph") == graph
    proof = root / "checked"
    for evidence in [term, graph]:
        proof.write_text(evidence)
        assert run("--verify-proof", proof, chain).startswith("verified 1 ")

    # A publication and its signature use the same complete binding.
    public = root / "implementation.no"
    public.write_text(text.replace("%synth", "public %synth"))
    proof.write_text(run("--publish", chain, public))
    assert run("--verify-proof", proof, chain).startswith("verified 1 ")

    # Asking for all answers retains a fixed synthesis bound.
    mixed = root / "all.no"
    mixed.write_text(text + "p : t6 -> type\nseen : p found\n%query all p found\n")
    assert "unresolved" in run(mixed, reject=True)
    assert "unresolved" in run("--draw-answers", mixed, reject=True)
    assert run("--synth-depth", "5", mixed).strip() == "p found"

    # A short application can finish at depth five while the census
    # still sees an unexplored backward rule. Six covers both routes.
    assert "requires nat or int" in run("--draw-answers", *depth, mixed, reject=True)
    scalar = "p : nat -> type\nyes : p 2\n%query p _\n"
    for prefix in ("", "%find bad through 1 : not (n : nat. lt n 0)\n"):
        mixed.write_text(prefix + scalar)
        assert run("--draw-answers", mixed) == "p 2\n"
        assert "requires a %synth request" in run("--draw-answers", *depth, mixed, reject=True)
    run("--draw-answers", *depth, chain, reject=True)
    mixed.write_text(text + scalar)
    assert "unresolved" in run("--draw-answers", mixed, reject=True)
    assert "unresolved" in run("--synth-depth", "5", mixed, "--draw-answers", reject=True)
    assert run("--draw-answers", *depth, mixed) == "p 2\n"
    assert "budget_exhausted" in run("--draw-answers", *depth, "--steps", "1", mixed, reject=True)
    claim = run(*depth, "--draw-answers", "--proof", mixed)
    assert claim == term + "%check yes : (p 2)\n"
    proof.write_text(claim)
    dag = run("--draw-answers", "--proof-graph", mixed, *depth)
    assert dag == run("--compile-proof", proof, mixed)
    for evidence in (claim, dag):
        proof.write_text(evidence)
        assert run("--verify-proof", proof, mixed) == "verified 2 LF obligations\n"

    # A direct solution cannot license a draw while its sibling is open.
    mixed.write_text(text.replace("%synth", "direct : t6\n%synth") + scalar)
    error = run("--draw-answers", "--trace-draws", "--proof", "--synth-depth", "5", mixed, reject=True)
    assert "unresolved" in error and "probability=" not in error
    assert run("--draw-answers", *depth, mixed) == "p 2\n"

    # A longer proof can yield to its sibling. Both keep their addresses,
    # and a later law can require either one on an ordinary walk.
    shorter = "src : type\ndst : type\nx : src\nf : src -o dst\nfinish : dst -o t6\n"
    chain.write_text(text.replace("%synth", shorter + "%synth"))
    short = "found = finish (f x)\n"
    assert run("--proof", chain) == run("--proof", "--bits", "1", chain) == short
    run("--proof", "--bits", "0", chain, reject=True)
    for limit in ("5", "6"):
        assert run("--proof", "--synth-depth", limit, chain) in (term, short)
        leaves = run("--bit-depth", "1", "--synth-depth", limit, chain).splitlines()
        assert sorted(row.split(") ", 1)[1] + "\n" for row in leaves) == sorted([short, term])
    required = root / "required.no"
    for bit, expected in [("0", term), ("1", short)]:
        evidence = run("--proof", "--bits", bit, "--synth-depth", "5", chain)
        assert evidence == run(*depth, "--proof", "--bits", bit, chain) == expected
        proof.write_text(evidence)
        assert run("--verify-proof", proof, chain).startswith("verified 1 ")
        graph = run(*depth, "--proof-graph", "--bits", bit, chain)
        assert graph == run("--compile-proof", proof, chain)
        rhs = evidence.split(" = ", 1)[1].strip()
        required.write_text("%use foundation\n" + chain.read_text() +
                            f"law : eq t6 found ({rhs}) = refl t6 ({rhs})\n")
        assert run(*depth, "--proof", required) == expected
        assert run("--proof", required) == expected
        assert run("--synth-depth", "256", "--bits", bit, "--proof", required) == expected

    # One fill can run a deterministic recursive premise forever. Yield
    # its address and let the same continuation try other fills.
    branch = root / "branch.no"
    prefix = ("state : type\nleft : state\nright : state\np : state -> type\n"
              "spin : type\nagain : spin -> spin\nstuck : spin -> p left\ndone : p right\n")
    limited = ("--steps", "8192")
    query = "%query p pick\n"
    for request in ["%synth pick : state\n",
                    "token : type\nu : token\n%synth f : token -> state\npick : state = f u\n",
                    "%synth pair : state & state\npick : state = fst pair\n"]:
        branch.write_text(prefix + request + query)
        answer = run(*limited, "--proof", branch)
        assert answer.endswith("%check done : (p pick)\n")
        proof.write_text(answer)
        assert run("--compile-proof", proof, branch) == run(*limited, "--proof-graph", branch)

    # The successful fill exposes two query witnesses. Retrying the
    # still-live recursive branch cannot emit a witnessed answer twice.
    partial = (prefix.replace("p : state -> type", "p : state -> nat -> type")
                     .replace("spin -> p left", "spin -> p left 2")
                     .replace("done : p right", "yes : p right 0\nmore : p right 1"))
    branch.write_text(partial + "%synth pick : state\n%query all p pick _\n")
    first, second, status = run(*limited, branch).splitlines()
    assert sorted([first, second]) == ["p pick 0", "p pick 1"]
    assert status == "budget_exhausted"

    # A costly ordinary declaration can also run out of its slice.
    # Here the doubled computation is forced only on the left branch.
    slow = ("%data state : type where\n  left : state\n  right : state\nv0 : nat = 1\n"
            + "".join(f"v{i+1} : nat = add v{i} v{i}\n" for i in range(16))
            + "choose : state -> nat = s => case s of\n  left => v16\n  right => 0\n"
            + "%synth pick : state\n%check decide : lt (choose pick) 1\n")
    branch.write_text(slow)
    assert "budget_exhausted" in run(*limited, "--bits", "0", branch)
    assert run(*limited, "--proof", branch) == "pick = right\n"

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

    # Dropping an unrelated forced binding preserves all three proofs.
    # The two direct facts each have their own proof graph.
    standalone = mixed[mixed.index("token : type"):]
    routes.write_text(standalone + "%query all p id\n")
    assert run(routes).splitlines() == ["p id"] * 3
    claims = run("--witness", routes).splitlines()
    assert claims[::2] == ["p id"] * 3
    routes.write_text(standalone + "%query p id\n")
    checked = []
    for claim in claims[1::2]:
        proof.write_text(claim.strip() + "\n")
        checked.append(run("--compile-proof", proof, routes))
    assert len(set(checked)) == 3
    routes.write_text(standalone + "%query all p id\n")
    draws = run("--draw", routes).splitlines()
    assert all(r.endswith(") p id") for r in draws)
    assert sorted(r.split()[0] for r in draws) == ["0", "10", "11"]
    # The same public answer has many distinct derivations. The
    # ordinary walk can share the fact index across all of them.
    direct = "".join(f"proof{i} : p id\n" for i in range(512))
    names = standalone[:standalone.index("first :")]
    routes.write_text(names + direct + bridge + "%query all p id\n")
    assert run(routes).splitlines() == ["p id"] * 513
    # An arbitrary result type also supplies a bare callback. It can
    # escape both indices, so these witnesses do not close the search.
    for signature, fill in [(standalone, ""), (mixed, "pick = x\n")]:
        sig = signature + "magic : {0 t : type} -> t\n"
        routes.write_text(sig + "%query all p id\n")
        rows = run(routes).splitlines()
        assert rows[-1] == "unresolved" and set(rows[:-1]) == {"p id"}
        draws = run("--draw", routes).splitlines()
        assert draws[-1] == "unresolved"
        witnesses = run("--witness", routes).splitlines()
        routes.write_text(sig + "%query p id\n")

        def checked_graph(claim):
            proof.write_text(fill + claim + "\n")
            return run("--compile-proof", proof, routes)

        expected = {checked_graph(f"%check {term} : p id")
                    for term in ("first", "second", "bridge (i => i)", "bridge magic")}
        actual = {checked_graph(line.strip()) for line in witnesses if line.strip().startswith("%check ")}
        assert expected <= actual
        marker = ") pick = x" if fill else ") p id"
        addressed = {run("--range", "--bits", row.split()[0], "--proof-graph", routes)
                     for row in draws if row.endswith(marker)}
        assert expected <= addressed

    # Only one of these constructors has a projected rule. Each still
    # owns two different proofs of the comparison. Use the exact goal
    # and proof graph to distinguish them from duplicate search paths.
    arms = ["first : p id\n", "extra : lt 1 2 -> p id\n",
            "bridge : lt 1 2 -> (token -o token) -> p id\n"]
    claims = ["first", "extra decide", "extra truth",
              "bridge decide (i => i)", "bridge truth (i => i)"]
    for order in (arms, arms[::-1]):
        sig = family + "truth : lt 1 2\n" + "".join(order)
        routes.write_text(sig + "%query all p id\n")
        assert run(routes) == "p id\n" * len(claims)
        paths = run("--draw", routes).splitlines()
        assert paths[1::2] == ["p id"] * len(claims)
        routes.write_text(sig + "%query p id\n")
        expected = []
        for term in claims:
            proof.write_text(f"pick = x\n%check {term} : p id\n")
            expected.append(run("--compile-proof", proof, routes))
        actual = [run("--proof-graph", "--range", "--bits", path.split()[0], routes)
                  for path in paths[::2]]
        assert sorted(actual) == sorted(expected)

    # The arithmetic setup fixes the input before any proof is admissible.
    routes.write_text(preamble + "p : nat -> type\nok : p 2\n"
                      "wrong : (token -o token) -> p 3\n%query all p (1+1)\n")
    assert run(routes) == "p 2\n"
    assert run("--bits", "-", routes) == "- [0/1, 1/1) pick = x\np 2\n"

    # Signed comparison operands use their checked primitive, whether
    # written explicitly or selected during ordinary elaboration.
    sample = root / "signed.no"
    integer = "%synth n : int\n"
    for goal in ["lt", "int_lt"]:
        sample.write_text(integer + f"%query {goal} (-4) n\n%query {goal} n (-2)")
        text = run("--proof", sample)
        assert text.startswith("n = -3\n")
        proof.write_text(text)
        graph = run("--compile-proof", proof, sample)
        assert graph == run("--proof-graph", sample)
        proof.write_text(graph)
        run("--verify-proof", proof, sample)
        run("--draw-answers", sample, reject=True)
        sample.write_text(sample.read_text().replace("(-2)", "(-3)"))
        run("--verify-proof", proof, sample, reject=True)
        run("--proof", sample, reject=True)

    # Ranks retain the sign across zero. Replay the actual weighted
    # intervals with the hole removed.
    sample.write_text(integer + "%query lt (-3) n\n%query int_lt n 2\n%query ne n 0")
    # Unit weights for -2, 1 and the open literal branch leave five
    # eighths for the middle value.
    weights = ("--weight", "-1=5")
    rows = run("--bit-depth", "6", *weights, sample).splitlines()
    assert rows[-1] == "depth_exhausted" and "[0b0.001, 0b0.11) n = -1" in "\n".join(rows)
    paths = {row.split()[-1]: row.split()[0] for row in rows if ") n = " in row}
    assert set(paths) == {"-2", "-1", "1"}
    for value, bits in paths.items():
        args = ("--range", "--bits", bits, *weights)
        text = run(*args, "--proof", sample)
        assert text.startswith(f"n = {value}\n")
        proof.write_text(text)
        assert run("--compile-proof", proof, sample) == run(*args, "--proof-graph", sample)

    # Escaped signed values must survive the opaque trial and a
    # different earlier fill. A fixed check can also select a value.
    below = -(2**300 + 7)
    sample.write_text("%synth x : nat\n" + integer + "%query lt 36 x\n%query lt x 38\n"
                      + f"%query int_lt ({below-1}) n\n%query lt n ({below+1})")
    proof.write_text(run("--proof", sample))
    assert proof.read_text().startswith(f"x = 37\nn = {below}\n")
    run("--verify-proof", proof, sample)
    sample.write_text(integer+"p : int -> type\nonly : p (-7)\n%check only : p n")
    assert run("--proof", sample).strip() == "n = -7"
    sample.write_text(integer+"%check decide : lt n (-4)")
    proof.write_text(run("--proof", sample))
    run("--verify-proof", proof, sample)
    sample.write_text(sample.read_text().replace("n : int", "n : nat"))
    run("--verify-proof", proof, sample, reject=True)
    run("--proof", sample, reject=True)

    # A natural may be proposed from the checked continuation. The
    # original checks and queries still run on its selected value.
    sample = root / "natural.no"
    late = "%synth n : nat\n"
    for suffix in [
        "%query lt 36 n\n%query lt n 38",
        "mark : nat -> type\nlater : mark 37\n%check later : mark n",
        "%check decide : lt 36 n",
    ]:
        sample.write_text(late + suffix)
        assert "need_bit" in run("--bits", "-", "--proof", sample, reject=True)
        bits, = [row.split()[0] for row in run("--bit-depth", "1", sample).splitlines()
                 if ") n = 37" in row]
        for flags in [(), ("--bits", bits), ("--draw",)]:
            text = run(*flags, "--proof", sample)
            assert text.splitlines()[0] == "n = 37"
            proof.write_text(text)
            graph = run("--compile-proof", proof, sample)
            assert graph == run(*flags, "--proof-graph", sample)
            proof.write_text(graph)
            run("--verify-proof", proof, sample)
        assert run("--bit-depth", "0", sample) == "depth_exhausted\n"
        run("--steps", "1", "--proof-graph", sample, reject=True)

    # A rejection stops the symbolic trial. The next declaration or
    # guard still prevents publication when the actual term is tried.
    for extra in ["%check decide : lt n 37", "bad : missing"]:
        sample.write_text(late + "%check decide : lt 36 n\n" + extra)
        run("--proof", sample, reject=True)
        run("--proof-graph", sample, reject=True)

    # Empty source expressions and repeated declaration names cannot
    # become valid under another assignment. Check both entry points.
    for tail, reason in [
        ("%check decide :", "expected name, found end of declaration"),
        ("bad : nat =", "expected name, found end of declaration"),
        ("bad : nat\nbad =", "expected name, found end of declaration"),
        ("n : type", "duplicate LF name n"),
        ("%synth n : nat", "duplicate LF name n"),
        ("%rule n : p", "duplicate LF name n"),
    ]:
        sample.write_text(late + tail)
        for flags in [(), ("--proof",), ("--proof-graph",), ("--bits", "0")]:
            assert reason in run(*flags, sample, reject=True)

    # A counterexample must install its written name. An unsuccessful
    # search never installs it, even when it would have been a duplicate.
    sample.write_text(late)
    ranks = {row.split()[-1]: row.split()[0] for row in
             run("--bit-depth", "3", sample).splitlines() if ") n = " in row}
    sample.write_text(late + "%find n through 0 : not ((i : nat) -> lt i n)")
    assert "need_bit" in run("--bits", "-", sample)
    assert "duplicate LF name n" in run("--proof", sample, reject=True)
    assert "duplicate LF name n" in run("--range", "--bits", ranks["0"], sample, reject=True)
    assert run("--range", "--bits", ranks["1"], sample).endswith(" no_answer\n")

    # A dependent definition can fail on one branch and check on another.
    family = "p : nat -> type\nonly : p 2\n"
    for tail in ["%check only : p (add n 0)", "ok : p (add n 0) = only"]:
        sample.write_text(late + family + tail)
        assert "type mismatch" in run("--bits", "0", sample, reject=True)
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)
        assert run("--proof", sample) == "n = 2\n"

    # An unrelated comparison never asks for the later fact.
    sample.write_text(late + "p : nat -> type\nlater : p 37\n%query lt 5 10")
    rows = run("--bit-depth", "1", sample).splitlines()
    assert rows[0].endswith(") n = 0") and rows[-1] == "depth_exhausted"
    proof.write_text(run("--bits", rows[0].split()[0], "--proof", sample))
    run("--verify-proof", proof, sample)
    # The same two numeric slots occur under several direct facts.
    # The fixed tag and repeated index must match; sharing a value
    # still leaves both proofs of it available.
    sig = ("tag : type\nred : tag\nblue : tag\n%synth n : nat\n%synth m : int\n"
           "p : tag -> nat -> nat -> int -> type\n"
           "wrong : p blue 1 1 (-8)\nmismatch : p red 1 2 (-1)\n"
           "a : p red 37 37 (-3)\nb : p red 38 38 (-2)\nc : p red 37 37 (-3)\n")
    goal = "p red n n m"
    sample.write_text(sig + "%query " + goal)
    expected = []
    for who, x, y in [("a",37,-3), ("b",38,-2), ("c",37,-3)]:
        proof.write_text(f"n = {x}\nm = {y}\n%check {who} : {goal}\n")
        expected.append(run("--compile-proof", proof, sample))
    rows = run("--bit-depth", "10", sample).splitlines()
    bits = [row.split()[0] for row in rows if ") n = " in row]
    actual = [run("--range", "--bits", b, "--proof-graph", sample) for b in bits]
    assert sorted(actual) == sorted(expected)
    assert run("--proof-graph", sample) in expected and rows[-1] == "depth_exhausted"
    sample.write_text(sig+"q : nat -> type\nonly : q 38\n%query "+goal+"\n%query q n")
    witness = run("--proof", sample)
    assert witness.startswith("n = 38\nm = -2\n")
    proof.write_text(witness)
    run("--verify-proof", proof, sample)

    # A repeated variable must agree, while two anonymous positions
    # are independent. Distinct names can still be convertible.
    facts = ("tag : type\nx : tag\ny : tag\nalias : tag = x\n%synth n : nat\n"
             "p : nat -> tag -> tag -> type\nwrong : p 31 x y\ngood : p 37 x alias\n")
    for fields, values in [("X X", ["37"]), ("_ _", ["31", "37"])]:
        sample.write_text(facts + "%query p n " + fields)
        rows = run("--bit-depth", "6", sample).splitlines()
        assert sorted(row.split()[-1] for row in rows if ") n = " in row) == values
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)

    # Existing names and equal-valued literals are distinct checked
    # terms. A literal from a prior fact already has its own path.
    comparison = "%query lt 36 n\n%query lt n 38"
    for early, expected in [
        ("other : nat = 37\n", ["n = 37", "n = other"]),
        ("p : nat -> type\nfound : p 37\n", ["n = 37"]),
        ("special : lt 36 0\n", ["n = 0", "n = 37"]),
    ]:
        sample.write_text(early + late + comparison)
        rows = run("--bit-depth", "8", sample).splitlines()
        assert sorted(line.split(") ")[1] for line in rows if ") n = " in line) == expected
    sample.write_text("other : nat = 3\n" + late + "t : type\nok : t\n%query t")
    bit, = [row.split()[0] for row in run("--bit-depth", "1", sample).splitlines()
            if row.endswith(") n = other")]
    assert run("--bits", bit, "--proof", sample).startswith("n = other\n")

    # Intersect both strict bounds and a hole. Check the actual
    # addresses, including the non-uniform mass of the middle value.
    sample.write_text(late + "%query lt 36 n\n%query lt n 41\n%query ne n 38")
    rows = run("--bit-depth", "4", "--weight", "39=5", sample).splitlines()
    assert rows[-1] == "depth_exhausted"
    paths = {row.split()[-1]: row.split()[0] for row in rows if ") n = " in row}
    assert set(paths) == {"37", "39", "40"}
    for n, bits in paths.items():
        result = run("--range", "--bits", bits, "--weight", "39=5", "--proof", sample)
        assert result.startswith(f"n = {n}\n")
        proof.write_text(result)
        assert run("--verify-proof", proof, sample) == "verified 4 LF obligations\n"
    assert "[0b0.001, 0b0.11) n = 39" in "\n".join(rows)

    # Values above the inline width must survive rollback of the
    # opaque trial and allocation in the real proposal's number pool.
    large = (1 << 300) + 5
    sample.write_text(late + f"%query lt {large-1} n\n%query lt n {large+1}")
    evidence = run("--proof", sample)
    assert evidence.startswith(f"n = {large}\n")
    proof.write_text(evidence)
    assert run("--verify-proof", proof, sample) == "verified 3 LF obligations\n"
    sample.write_text(late + "%query lt 36 n\n%query lt n 37")
    run("--proof", sample, reject=True)
    sample.write_text(late + "%query lt 36 n")
    assert "unresolved" in run("--draw-answers", sample, reject=True)

    # A single trial can expose separate windows for two requests.
    # Cross comparisons still run on the concrete terms. An earlier
    # name is a distinct path, even at an equal numeral.
    pair = "%synth x : nat\n%synth y : nat\n"
    bounds = ("%query lt 36 x\n%query lt y 41\n%query lt x 38\n"
              "%query lt 39 y\n%query lt x y\n")
    sample.write_text(pair + bounds)
    answer = run("--proof", sample)
    assert answer.startswith("x = 37\ny = 40\n")
    proof.write_text(answer)
    graph = run("--compile-proof", proof, sample)
    rows = run("--bit-depth", "6", sample).splitlines()
    assert rows[-1] == "depth_exhausted"
    bits, = [line.split()[0] for line in rows if ") x = " in line]
    assert run("--range", "--bits", bits, "--proof-graph", sample) == graph
    proof.write_text(graph)
    run("--verify-proof", proof, sample)
    run("--draw-answers", sample, reject=True)
    sample.write_text(pair + bounds.replace("lt x y", "lt y x"))
    run("--proof", sample, reject=True)
    sample.write_text(pair + bounds.split("%query lt x y")[0]
                      .replace("y 41", "y 38").replace("39 y", "36 y"))
    rows = run("--bit-depth", "6", sample).splitlines()
    assert sorted(row for row in rows if row.startswith("y = ")) == ["y = 37", "y = x"]

    # A fact inserted before y already owns its literal. Pooled bounds
    # for y must survive the opaque rollback and the checked x binding.
    text = pair.replace("%synth y", "tag : nat -> type\nseen : tag 40\n%synth y")
    sample.write_text(text + bounds)
    assert run("--bit-depth", "6", sample).splitlines().count("y = 40") == 1
    sample.write_text(pair + bounds.replace("39 y", f"{large-1} y").replace("y 41", f"y {large+1}"))
    proof.write_text(run("--proof", sample))
    assert proof.read_text().startswith(f"x = 37\ny = {large}\n")
    run("--verify-proof", proof, sample)

    # The first check can be passed only on one earlier branch. The
    # trial that sees k's bound must also replay n's check concretely.
    text = ("kind : type\nred : kind\nblue : kind\n%synth pick : kind\n"
            "%synth n : nat\n%synth k : nat\np : kind -> type\nok : p blue\n"
            "%check ok : p pick\n%check decide : lt 36 n\n"
            "%check decide : lt 39 k\n%check decide : lt n k\n")
    sample.write_text(text)
    graph = run("--proof-graph", sample)
    proof.write_text(graph)
    run("--verify-proof", proof, sample)
    rows = run("--bit-depth", "6", sample).splitlines()
    bits = next(line.split()[0] for i, line in enumerate(rows)
                if ") pick = blue" in line and rows[i+1:i+3] == ["n = 37", "k = 40"])
    proof.write_text(run("--bits", bits, "--proof-graph", sample))
    run("--verify-proof", proof, sample)
    run("--steps", "64", "--proof", sample, reject=True)
    sample.write_text(text.replace("lt n k", "lt k k"))
    run("--proof", sample, reject=True)

    # Bounds move both ways through direct comparisons. Query order
    # cannot change the chain, and only concrete replay can certify it.
    for links in [("%query lt x y", "%query lt y 2"),
                  ("%query lt y 2", "%query lt x y"),
                  ("%check decide : lt x y",)]:
        sample.write_text(pair + "\n".join(links))
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)
        assert run("--proof", sample).startswith("x = 0\ny = 1\n")

    # The old arithmetic endpoint is still admissible via a named
    # proof. Its literal and the propagated one have separate paths.
    sample.write_text(pair + "exception : lt 20 4\n%query lt 19 x\n"
                      "%query lt 3 y\n%query lt x y")
    rows = run("--bit-depth", "8", sample).splitlines()
    assert rows[-1] == "depth_exhausted"
    for y, evidence in [(4, "exception"), (21, "decide")]:
        bits = next(line.split()[0] for i, line in enumerate(rows)
                    if ") x = 20" in line and rows[i+1] == f"y = {y}")
        proof.write_text(run("--range", "--bits", bits, "--proof", sample))
        assert f"%check {evidence} : (lt x y)" in proof.read_text()
        run("--verify-proof", proof, sample)

    # A cycle discharged by an assumption cannot disable the unrelated
    # z < w chain. An endpoint hole shifts both supported values.
    sample.write_text(pair + "%synth z : nat\n%synth w : nat\nexception : lt 1 0\n"
                      "%query lt x y\n%query lt y x\n%query lt x 1\n%query lt 0 y\n"
                      "%query lt 41 z\n%query ne z 42\n%query lt z w")
    proof.write_text(run("--proof", sample))
    assert "z = 43\nw = 44\n" in proof.read_text()
    run("--verify-proof", proof, sample)

    sample.write_text(pair.replace("nat", "int") + f"%query int_lt x y\n%query lt y (-{large})")
    proof.write_text(run("--proof", sample))
    assert proof.read_text().startswith(f"x = {-large-2}\ny = {-large-1}\n")
    run("--verify-proof", proof, sample)

    # A free signed component has no least point. Both strict and
    # unequal slots can use one translated assignment without claiming
    # to have exhausted the integers.
    free = pair.replace("nat", "int")
    for op in ("int_lt", "int_ne"):
        sample.write_text(free + f"%query {op} x y")
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)
        assert run("--bit-depth", "5", sample).splitlines()[-1] == "depth_exhausted"

    # The shared descendants must follow both predecessors. The
    # exclusions rule out three successive starting points.
    slots = "".join(f"%synth {x} : int\n" for x in "abcd")
    links = ["int_lt a c", "int_lt a d", "int_lt b c", "int_lt b d",
             "int_ne a b", "int_ne c d", "int_ne a (-2)", "int_ne b 0", "int_ne c 2"]
    for order in (links, reversed(links)):
        sample.write_text(slots + "".join(f"%query {q}\n" for q in order))
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)

    # A free middle slot can use a shift between the two bounds.
    # The same source also admits the old endpoint via a named proof.
    mixed = (free + "%synth z : int\nexception : int_lt 98 0\n%query int_ne y 7\n"
             "%query int_lt x y\n%query int_lt y z\n%query int_lt x 99\n%query int_lt 5 z")
    sample.write_text(mixed)
    rows = run("--bit-depth", "10", sample).splitlines()
    old = next(line.split()[0] for i, line in enumerate(rows)
               if ") x = 98" in line and rows[i+1:i+3] == ["y = 0", "z = 6"])
    proof.write_text(run("--bits", old, "--proof", sample))
    assert "%check exception : (int_lt x y)" in proof.read_text()
    run("--verify-proof", proof, sample)
    chain = mixed.replace("exception : int_lt 98 0\n%query int_ne y 7\n", "")
    sample.write_text(chain)
    proof.write_text(run("--proof-graph", sample))
    run("--verify-proof", proof, sample)

    # A prior fact owns the literal proposed for x. A name at the
    # same value remains a separate proof. Replay each graph once.
    sample.write_text("p : nat -> type\nfour : p 4\nknown : int = 4\n" + chain)
    rows = run("--bit-depth", "12", sample).splitlines()
    graphs = []
    for term in ("4", "known"):
        bits, = [line.split()[0] for i, line in enumerate(rows)
                 if f") x = {term}" in line and rows[i+1:i+3] == ["y = 5", "z = 6"]]
        graphs.append(run("--bits", bits, "--proof-graph", sample))
        proof.write_text(graphs[-1])
        run("--verify-proof", proof, sample)
    assert graphs[0] != graphs[1]

    # Consecutive positions cannot span these bounds. A nonconsecutive
    # assignment can still pass, including across a hole in the middle.
    sample.write_text(free + "%synth z : int\n%query int_lt x y\n%query int_lt y z\n"
                      f"%query int_lt x (-{large})\n%query int_lt {large} z\n%query int_ne y 0")
    proof.write_text(run("--proof-graph", sample))
    run("--verify-proof", proof, sample)
    for op, bound in [("int_lt", "x 99"), ("int_ne", "9 x")]:
        sample.write_text(free + f"%query {op} x y\n%query int_lt {bound}\n%query int_lt 9 y")
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)

    # The first guard blocks the trial. The next one can contribute
    # a bound only once both earlier values have actually been checked.
    three = "%synth n : nat\n%synth m : nat\n%synth k : nat\n"
    first = three + "%check decide : lt n m\n"
    chain = first + "%check decide : lt m k\n"
    for text in [chain, chain.replace("lt n m", "lt m n").replace("lt m k", "lt n k"),
                 chain.replace("nat", "int").replace("lt ", "int_lt ")]:
        sample.write_text(text)
        graph = run("--proof-graph", sample)
        proof.write_text(graph)
        run("--verify-proof", proof, sample)
        rows = run("--bit-depth", "6", sample).splitlines()
        assert rows[-1] == "depth_exhausted"
        bits = next(row.split()[0] for row in rows if ") n = " in row)
        assert run("--bits", bits, "--proof-graph", sample) == graph
        run("--steps", "32", "--proof", sample, reject=True)

    # A concrete rejection is final only at its own address. A later
    # syntax error remains a source error even after a scalar choice.
    sample.write_text(chain)
    rows = run("--bit-depth", "6", sample).splitlines()
    good = next(row.split()[0] for row in rows if ") n = 0" in row)
    sample.write_text(chain + "%check decide : lt k k\n")
    assert "budget exhausted" in run("--proof", sample, reject=True)
    assert "wrong polarity" in run("--bits", good, "--proof", sample, reject=True)
    sample.write_text(chain + "%check missing : nat\n")
    assert "unknown LF name missing" in run("--proof", sample, reject=True)

    # The earlier choice of m determines a different bound on each
    # branch. Its name also remains a candidate on later branches.
    sample.write_text("seven : nat = 7\n" + chain)
    rows = run("--bit-depth", "10", sample).splitlines()
    for m, k in [("1", "2"), ("1", "seven"), ("seven", "8")]:
        bits = next(line.split()[0] for i, line in enumerate(rows)
                    if ") n = 0" in line and rows[i+1:i+3] == [f"m = {m}", f"k = {k}"])
        proof.write_text(run("--bits", bits, "--proof-graph", sample))
        run("--verify-proof", proof, sample)

    # A later query reads the same earlier value. Its arithmetic
    # proposal cannot displace a literal or alias backed by a named rule.
    sample.write_text(first + "exception : lt 1 0\n%query lt m k\n%query ne 9 k")
    rows = run("--bit-depth", "8", sample).splitlines()
    assert rows[-1] == "depth_exhausted"
    for k, why in [("n", "exception"), ("0", "exception"), ("2", "decide")]:
        bits = next(line.split()[0] for i, line in enumerate(rows)
                    if ") n = 0" in line and rows[i+1:i+3] == ["m = 1", f"k = {k}"])
        proof.write_text(run("--bits", bits, "--proof", sample))
        assert f"%check {why} : (lt m k)" in proof.read_text()
        run("--verify-proof", proof, sample)
    sample.write_text(three + "%synth z : nat\n%check decide : lt n m\n"
                      "%query lt m k\n%query lt k z\n%query ne k 2\n")
    proof.write_text(run("--proof-graph", sample))
    run("--verify-proof", proof, sample)

    # Both applications share a forced prefix. The doubling check
    # can exhaust their first slices. A resumed rejection is still
    # local to its address, since a scalar outside these choices works.
    aliases = "b0 : type = a\n" + "".join(f"b{i+1} : type = b{i}\n" for i in range(3))
    objects = "".join(f"z{i} : b3\n" for i in range(8))
    sample.write_text("a : type\nelt : a\ntoken : a -> type\nalias : type = nat\n"
                      "source : type\nmore : source -o token elt\n"
                      "pack : {0 t : a}. token t -o alias\nstart0 : source\nstart1 : source\n"
                      + aliases + objects + "%synth chosen : nat\n"
                      "f : nat -> nat = i => add i i\n"
                      "%check decide : lt (f (f (f (f (f (f 0)))))) 1\n"
                      "mark : nat -> type\nzero : mark 0\n%check zero : mark (f chosen)\n")
    proof.write_text("chosen = 0\n")
    run("--verify-proof", proof, sample)
    result = subprocess.run([no, "--proof", sample], text=True, capture_output=True,
                            stdin=subprocess.DEVNULL, cwd=root, timeout=10)
    if result.returncode == 0:
        proof.write_text(result.stdout)
        run("--verify-proof", proof, sample)
    else:
        assert result.returncode == 2 and not result.stdout and "unresolved" in result.stderr, result

    # A name at 0 lets each form reach the query. The separately
    # checked term at 1 proves that the first key is not a full census.
    def open_argument(signature, ty, body, key):
        sample.write_text("seed : nat = 0\n" + signature +
                          f"%synth f : {ty}\np : nat -> type\nk : nat = {key}\n"
                          "via : p k\n%query p _")
        proof.write_text(f"f = {body}\n%check via : p 1\n")
        run("--verify-proof", proof, sample)
        proof.write_text(run("--proof-graph", sample))
        run("--verify-proof", proof, sample)
        rows = run("--bit-depth", "6", sample).splitlines()
        assert rows[-1] in ("unresolved", "depth_exhausted")
        assert "unresolved" in run("--draw-answers", sample, reject=True)

    token = "token : type\nyes : token\n"
    open_argument(token, "nat & token", "<1, yes>", "fst f")
    open_argument(token, "token & nat", "<yes, 1>", "snd f")
    open_argument(token, "token -> (token & (nat & token))", "x => <x, <1, x>>", "fst (snd (f yes))")
    arm = "a : type\nread : a -o nat\n"
    open_argument(arm, "nat + a", "inl 1", "cases f (x => x) read")
    open_argument(arm, "a + nat", "inr 1", "cases f read (x => x)")
    open_argument(token, "token -> (nat + nat)", "x => inr 1", "cases (f yes) (x => x) (x => x)")
    open_argument("id : type = (0 a : type) -> a -o a\n", "not ((1 n : nat) -> not id)",
                  "counter 1 (a x => x)", "unpack f (n x => x nat n)")
    open_argument(token, "not ((0 t : token) -> not nat)", "counter yes 1", "unpack f (t x => x)")
    open_argument("%data box : type where\n  mk : (n : nat) -> (0 h : lt n 2) -> box\n",
                  "box", "mk 1 decide", "box_case {nat} f (n h => n)")

    # Matching the conclusion actually determines the index here.
    sample.write_text("at : nat -> type\npin : (0 n : nat) -> at n\n%synth f : at 0\n"
                      "p : nat -> type\none : p 1\n%query p _")
    assert run("--draw-answers", sample).strip() == "p 1"

    sample.write_text("%synth f : nat & nat")
    assert any("unresolved" in line or "f = " in line
               for line in run("--bit-depth", "4", sample).splitlines())

    # A failed rigid first component never reaches a scalar choice.
    sample.write_text("empty : type\n%synth f : empty & nat")
    assert run("--bit-depth", "4", sample).strip() == "no_answer"

    # Two fills give three derivations of p 1, one of p 2 and two
    # failed intervals. The public draw agrees with two direct facts.
    sample = root / "answers.no"
    draw = ("--draw-answers", "--weight", "via=2")
    # Two earlier names do not bound the binding. Verify an absent
    # third key independently, including through a transparent sort.
    for sort, ty in [("nat", "nat"), ("int", "number")]:
        unbounded = (("number : type = int\n" if ty == "number" else "") +
                     f"one : {ty} = 1\nother : {ty} = 2\n"
                     f"%synth pick : {ty}\np : {sort} -> type\nvia : p pick\n"
                     "fixed : p 1\nbad : lt 1 0 -> p 3\n%query p _")
        sample.write_text(unbounded)
        proof.write_text("pick = 37\n%check via : p 37\n")
        proof.write_text(run("--compile-proof", proof, sample))
        assert run("--verify-proof", proof, sample) == "verified 2 LF obligations\n"
        for mode in [(), ("--proof",), ("--proof-graph",)]:
            assert "unresolved" in run(*draw, *mode, sample, reject=True)
        for mode in [(), ("--draw",)]:
            proof.write_text(run(*mode, "--proof-graph", sample))
            assert run("--verify-proof", proof, sample) == "verified 2 LF obligations\n"

        sample.write_text(unbounded.replace("%query p _", "%query all p _"))
        for mode in [(), ("--draw",), ("--bit-depth", "8")]:
            answers = run(*mode, sample).splitlines()
            end = "depth_exhausted" if "--bit-depth" in mode else "unresolved"
            assert answers[-1] == end and "p 1" in answers[:-1]

    # The uncovered values do not change a decision on a fixed input.
    values = "one : nat = 1\nother : nat = 2\n%synth pick : nat\n"
    sample.write_text(values + "%check decide : lt pick 2")
    rows = run("--bit-depth", "4", sample).splitlines()
    assert rows[-1] == "depth_exhausted"
    picked = next(line.split()[0] for line in rows if line.endswith(") pick = one"))
    sample.write_text(values + "%check decide : lt 1 pick")
    assert "wrong polarity" in run("--bits", picked, sample, reject=True)

    # An omitted numeral leaves aggregate coverage open. It does
    # not excuse a failed conversion at a known address.
    for sig, ty, rhs, depths in [
        ("pick : (0 n : nat) -> t", "t", "pick {}", ("0", "1")),
        ("pick : {0 n : nat} -> t", "t", "pick {{{}}}", ("1",)),
        ("", "t -> nat", "x => {}", ("1",)),
    ]:
        prefix = f"one : nat = 1\nother : nat = 2\nt : type\n{sig}\n%synth test : {ty}\n"
        for depth in depths:
            mode = ("--synth-depth", depth)
            passing = prefix + f"req : ({ty}) -> type\nok : req ({rhs.format('one')})\n"
            sample.write_text(passing + "%check ok : req test")
            rows = run(*mode, "--bit-depth", "4", sample).splitlines()
            assert rows[-1] == "unresolved", (prefix, mode, rows)
            accepted, = [row for row in rows if ") test = " in row]
            sample.write_text(passing.replace(rhs.format("one"), rhs.format("other")) +
                              "%check ok : req test")
            error = run(*mode, "--bits", accepted.split()[0], sample, reject=True)
            assert "type mismatch" in error

    prefix = "%data choice : type where\n  one : choice\n  other : choice\n%synth pick : choice\n"
    problem = prefix + ("digit : nat = choice_case {nat} pick <1, 2>\np : nat -> type\n"
                        "via : p digit\nfixed : p 1\nbad : lt 1 0 -> p 3\n")
    sample.write_text(problem + "%query all p _")
    classes = subprocess.run([no, *draw, "--trace-draws", sample], cwd=root,
                             text=True, capture_output=True, check=True, timeout=10)
    assert "support=2 failed=2 failed_mass=0b0.01" in classes.stderr
    assert "class paths=3 mass=0b0.1 p 1" in classes.stderr
    assert "class paths=1 mass=0b0.01 p 2" in classes.stderr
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

    # A definitive failed conversion of a written term closes only
    # the current interval. The last assignment passes both checks.
    choices = ("%use foundation\na : type\nx : a\ny : a\np : a -> type\n"
               "px : p x\nux : p x\npy : p y\nuy : p y\n"
               "%synth first : a\nalias : a = first\n%synth second : p alias\n")
    checks = ("%check refl a y : eq a alias y\n"
              "%check refl (p y) uy : eq (p y) second uy\n")
    query = "p0 : nat -> type\nyes : p0 2\n%query p0 _\n"
    sample.write_text(choices + checks + query)
    for address in ("00", "01", "10"):
        error = run("--bits", address, sample, reject=True)
        assert address + " [" in error and "type mismatch" in error
    assert run("--draw-answers", sample) == "p0 2\n"
    text = run("--draw-answers", "--proof", sample)
    assert text == run("--bits", "11", "--proof", sample)
    assert text.startswith("first = y\nsecond = uy\n")
    proof.write_text(text)
    assert run("--verify-proof", proof, sample) == "verified 3 LF obligations\n"
    assert "budget_exhausted" in run("--draw-answers", "--steps", "1", sample, reject=True)
    sample.write_text(choices + checks + query.replace("p0 _", "p0 3"))
    assert run("--draw-answers", sample) == "no_answer\n"
    for suffix, diagnostic in [
        ("z : a\n%check refl a z : eq a first z\n", "type mismatch"),
        ("bad : a = 3\n", "type mismatch"),
        (checks + "bad : unknown\n", "unknown LF name unknown"),
    ]:
        sample.write_text(choices + suffix + query)
        assert diagnostic in run("--draw-answers", sample, reject=True)

    # The same conversion decision can arise in a direct argument,
    # a suspended application, a lambda body or the annotation itself.
    operands = ("a : type\nx : a\ny : a\np : a -> type\npy : p y\n"
                "use : (0 v : a) -> p v -> nat\nlift : nat -> p y\n"
                "both : (0 v : a) -> (p v & p v) -> nat\n"
                "call : (0 v : a) -> (nat -> p v) -> nat\n"
                "mark : (0 v : a) -> p v -> type\nhere : mark y py\n"
                "%synth first : a\n")
    for body in [
        "term = use first py",
        "term : nat = use first (lift 1)",
        "term : nat = both first <py,py>",
        "term : nat = call first (n => lift n)",
        "term : mark first py -> nat = h => 1",
        "%check here : mark first py",
    ]:
        sample.write_text(operands + body + "\n" + query)
        assert "type mismatch" in run("--bits", "0", sample, reject=True)
        evidence = run("--draw-answers", "--proof", sample)
        assert evidence == run("--bits", "1", "--proof", sample)
        assert evidence.startswith("first = y\n")
        proof.write_text(evidence)
        assert run("--verify-proof", proof, sample) == "verified 2 LF obligations\n"

    # A closed false decision rejects one assignment. The sole
    # surviving address must supply the very proof the census retains.
    finite_choice = "%data choice : type where\n  left : choice\n  right : choice\n"
    natural = finite_choice + ("one : nat = 1\ntwo : nat = 2\n%synth chosen : choice\n"
                         "value : nat = choice_case {nat} chosen <one, two>\n"
                         "%check decide : lt 1 value\np : nat -> type\nfact : p value\n%query p _")
    signed = finite_choice + ("neg : int = -3\npos : int = 2\n%synth chosen : choice\n"
                        "value : int = choice_case {int} chosen <neg, pos>\n"
                        "guard : int_lt value (-1) & not (int_ne value (-3)) = decide\n"
                        "p : int -> type\nfact : p value\n%query p _")
    for problem, answer in [(natural, "p 2\n"), (signed, "p (-3)\n")]:
        sample.write_text(problem)
        row, _ = run("--bit-depth", "1", sample).splitlines()
        good = row.split()[0]
        bad, = {"0", "1"} - {good}
        assert "wrong polarity" in run("--bits", bad, sample, reject=True)
        assert run("--draw-answers", sample) == answer
        evidence = run("--draw-answers", "--proof", sample)
        assert evidence == run("--bits", good, "--proof", sample)
        proof.write_text(evidence)
        assert run("--verify-proof", proof, sample) == "verified 2 LF obligations\n"

    # An opaque natural makes the decision inconclusive even if another
    # assignment works or a separate conjunct is already false.
    stuck = natural.replace("one : nat = 1", "one : nat")
    sample.write_text(stuck)
    assert run("--proof", sample).startswith("chosen = right\n")
    for condition in ("lt 1 value", "lt 1 0 & ne value 0"):
        sample.write_text(stuck.replace("lt 1 value", condition))
        assert "decide requires a closed" in run("--draw-answers", "--proof", sample, reject=True)

    # Active open results can be ruled out for this demand only when
    # every remaining producer key actually has a checked witness.
    laws = ("needs : eq a alias y = refl a y\n"
            "seen : eq (p y) second uy = refl (p y) uy\n")
    sample.write_text(choices + laws + query)
    evidence = run("--draw-answers", "--proof", sample)
    assert evidence == run("--proof", sample)
    proof.write_text(evidence)
    assert run("--verify-proof", proof, sample) == "verified 3 LF obligations\n"

    owner = "t : type\nv : t\n%synth pick : t\n"
    carrier = "%class hold a where\n  start : a\n%instance hold t where\n  start = v\n"
    terminal = "wrap : (0 a : type) -> a -> a -> a = a x y => y\n"
    facts = "p : nat -> type\nok : p 1\n"
    for heads in (terminal, carrier, terminal + carrier):
        sample.write_text(owner + heads + facts + "via : t -> p 2\n%query all p _")
        result = subprocess.run([no, "--draw-answers", "--trace-draws", sample],
                                check=True, text=True, capture_output=True, cwd=root, timeout=10)
        assert sorted(result.stdout.splitlines()) == ["p 1", "p 2"]
        assert "support=2 scope=distinct-keys" in result.stderr
        assert "class paths=" not in result.stderr and "failed_mass=" not in result.stderr

    # The same output type alone cannot justify discarding a proof.
    # Also reject a dictionary guarding a different binder, an open
    # projection, and a declared key with no reachable witness.
    for extra in (
        terminal.replace("=> y", "=> x"),
        "opaque : (0 a : type) -> a -o a\n",
        "take : (0 a : type) -> a -o a -> a = a x y => x\n",
        "other : {0 a b : type}, [hold a]. b\n",
        "both : p 1 & p 2\n",
        "other : (0 x : nat) -> not (lt x 3)\n",
        "missing : lt 1 0 -> p 2\n",
    ):
        sample.write_text(owner + carrier + facts + extra + "%query p _")
        assert run("--proof", sample).startswith("pick = v\n")
        error = run("--draw-answers", "--proof", "--trace-draws", sample, reject=True)
        assert "incomplete query coverage" in error
        assert "probability=" not in error and "%check" not in error

print("CLI: one operation, one certificate and valid modifiers in either order")
