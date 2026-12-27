"""Compiled LF evidence must check against the independently supplied source."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Usage: python3 tests/explicit.py NO NO_CHECK (without -O)")
no, checker = (Path(arg).resolve() for arg in sys.argv[1:])
examples = Path(__file__).resolve().parents[1] / "examples"


def invoke(tool, *args):
    return subprocess.run([tool, *args], cwd=root, text=True, capture_output=True,
                          timeout=15, env={"HOME": str(root), "PATH": "/nonexistent"})


def run(tool, *args, reject=False):
    p = invoke(tool, *args)
    assert p.returncode == (2 if reject else 0), (tool, args, p.stdout[:120], p.stderr[:300])
    if reject:
        assert not p.stdout and p.stderr, (tool, args, p.stdout)
    return p.stdout


def verify(source, data, *, reject=False):
    cert.write_text(data)
    args = ("--verify-proof", cert, source)
    answer = run(checker, *args, reject=reject)
    assert run(no, *args, reject=reject) == answer
    if not reject:
        assert answer.startswith("verified "), answer
    return answer


def compile_proof(source, text):
    expected = verify(source, text)
    graph = run(checker, "--compile-proof", cert, source)
    assert graph.startswith("NO-LF-1\n")
    assert run(no, "--compile-proof", cert, source) == graph
    assert verify(source, graph) == expected
    assert run(checker, "--compile-proof", cert, source) == graph
    return graph


def replace(graph, before, after):
    assert before in graph, (before, graph[:200])
    return graph.replace(before, after, 1)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, cert = root / "problem.no", root / "evidence"
    def graph_error(*args, tool=no):
        result = invoke(tool, *args, source)
        assert result.returncode == 2 and not result.stdout and result.stderr
        return result.stderr

    # LF accepts both assignments. One graph must include a definition
    # deeper than the reusable syntax limit. Keep its sibling available.
    body = "f (" * 255 + "x" + ")" * 255
    (root / "limits.no").write_text(
        "a : type\nb : type\nx : b\nf : b -> b = t => t\nlift : b -> a\n"
        f"deep : a = lift ({body})\n")
    header = "%import limits\na : type = limits::a\ndeep : a = limits::deep\n"
    select = "%synth pick : a\n"
    source.write_text(header + select)
    assert run(no, "--proof", source) == "pick = deep\n"
    assert "LF graph too deep" in graph_error("--proof-graph")
    both = header + "tiny : a\n" + select
    source.write_text(both)
    assert run(no, "--proof", source) == "pick = deep\n"
    verify(source, "pick = deep\n")
    assert "LF graph too deep" in graph_error("--compile-proof", cert, tool=checker)
    expected = compile_proof(source, "pick = tiny\n")
    assert run(no, "--proof-graph", source) == expected
    for mode in [("--draw",), ("--bit-depth", "1"), ("--bits", "1")]:
        assert run(no, *mode, "--proof-graph", source) == expected
    error = graph_error("--bits", "0", "--proof-graph")
    assert "0 [" in error and "LF graph too deep" in error

    # Keep the prefix, the dependent suffix and the checked query in the
    # same graph. Once a draw selects a key, never replace its witness.
    earlier = "tag : type\nv : tag\n%synth early : tag\n"
    later = "seen : a -> type\nfact : seen pick\n%synth late : seen pick\n"
    goal = "p : nat -> type\nok : p 1\n%query p _\n"
    source.write_text(both.replace(select, earlier + select) + later + goal)
    chosen = "early = v\npick = tiny\nlate = fact\n%check ok : (p 1)\n"
    expected = compile_proof(source, chosen)
    assert run(no, "--proof-graph", source) == expected
    assert "budget" in graph_error("--steps", "1", "--proof-graph")

    source.write_text(both + goal)
    selected = set()
    for weight in ("deep=999", "tiny=999"):
        flags = ("--draw-answers", "--weight", weight)
        text = run(no, *flags, "--proof", source)
        selected.add(text.splitlines()[0])
        if text.startswith("pick = deep\n"):
            assert "LF graph too deep" in graph_error(*flags, "--proof-graph")
        else:
            assert run(no, *flags, "--proof-graph", source) == compile_proof(source, text)
    assert selected == {"pick = deep", "pick = tiny"}

    # Find enough work for the first search and for the standalone
    # alternative. Refusing the first graph must leave a real retry cost.
    steps = 1
    while (invoke(no, "--steps", str(steps), "--proof", source).returncode or
           invoke(no, "--steps", str(steps), "--bits", "1", "--proof-graph", source).returncode):
        steps *= 2
        assert steps <= 1_000_000
    assert "budget" in graph_error("--steps", str(steps), "--proof-graph")
    assert run(no, "--proof-graph", source) == compile_proof(source, "pick = tiny\n%check ok : (p 1)\n")

    # Graph rejection also resumes an ordinary query's own alternatives.
    # A failed append in the middle cannot change prior node numbers.
    (root / "facts.no").write_text(
        "b : type\nx : b\nf : b -> b = t => t\np : nat -> type\nlift : b -> p 1\n"
        f"deep : p 1 = lift ({body})\n")
    header = "%import facts\np : nat -> type = facts::p\ndeep : p 1 = facts::deep\n"
    siblings = header + "tiny : p 2\n"
    query = "%query p _\n"
    source.write_text(siblings + query)
    expected = compile_proof(source, "%check tiny : p 2\n")
    assert "deep" in run(no, "--proof", source)
    assert run(no, "--proof-graph", source) == expected
    # The two unweighted declarations split the address in half.
    by_text = {run(no, "--proof", "--bits", bit, source): bit for bit in ("0", "1")}
    assert len(by_text) == 2
    good, = (bit for text, bit in by_text.items() if "tiny" in text)
    bad, = (bit for text, bit in by_text.items() if "deep" in text)
    assert "LF graph too deep" in graph_error("--proof-graph", "--bits", bad)
    assert run(no, "--bits", good, "--proof-graph", source) == expected

    # Find an allowance that reaches the first proof and suffices for
    # the other graph in isolation. A failed append has a retry cost.
    steps = 1
    while (invoke(no, "--steps", str(steps), "--proof", source).returncode or
           invoke(no, "--steps", str(steps), "--bits", good, "--proof-graph", source).returncode):
        steps *= 2
        assert steps <= 1_000_000
    assert "budget" in graph_error("--steps", str(steps), "--proof-graph")

    for mode in [("--draw",), ("--luby", "1"), ("--bit-depth", "1"), ("--draw-answers",)]:
        seen = set()
        for seed in range(32):
            flags = (*mode, "--seed", str(seed), "--trace-draws")
            first = run(no, "--proof", *flags, source)
            assert first in by_text
            seen.add(first)
            if by_text[first] == good:
                graph = run(no, "--proof-graph", *flags, source)
                assert graph == compile_proof(source, first) == expected
            elif mode == ("--draw-answers",):
                # The selected key owns its first witness, even on refusal.
                assert "LF graph too deep" in graph_error(*flags, "--proof-graph")
            else:
                assert run(no, "--proof-graph", *flags, source) == expected
            if seen == by_text.keys():
                break
        assert seen == by_text.keys()
    source.write_text(header + query)
    for mode in [(), ("--draw",)]:
        assert "LF graph too deep" in graph_error(*mode, "--proof-graph")
    source.write_text(siblings + "%query p 2\n%query p (X+1)\n%query p 2\n")
    claims = "%check tiny : p 2\n" * 2 + "%inputs 1\n%check tiny : p 2\n"
    assert run(no, "--proof-graph", source) == compile_proof(source, claims)
    source.write_text(header + "token : type\ntiny : (token -o token) -> p 2\n" + query)
    assert "deep" in run(no, "--proof", source)
    expected = compile_proof(source, "%check tiny (x => x) : p 2\n")
    assert run(no, "--proof-graph", source) == expected
    # A checked text answer is provisional until its graph is accepted.
    # The same draw must continue past the rejected graph to the LF arm.
    for seed in range(32):
        flags = ("--draw", "--seed", str(seed))
        if "deep" in run(no, "--proof", *flags, source):
            assert run(no, "--proof-graph", *flags, source) == expected
            break
    else:
        raise AssertionError("no draw reached the oversized alternative")

    # Each claim needs its own check, including the last one. Closed
    # applications can coincide structurally across independent parses.
    chain = "f (" * 100 + "x" + ")" * 100
    common = "b : type\nx : b\ny : b\nf : b -> b\n"
    for indexed in [False, True]:
        if indexed:
            decl = f"p : nat -> b -> type\ndeep : (0 i : nat) -> p i ({chain})\n"
            queries = "".join(f"%query p {i} _\n" for i in range(900))
        else:
            decl = f"p : b -> type\ndeep : p ({chain})\n"
            queries = "%query p _\n" * 900
        source.write_text(common + decl + queries)
        text = run(no, "--proof", source)
        assert len(text.splitlines()) == 900
        assert len(set(text.splitlines())) == (900 if indexed else 1)
        assert run(no, "--proof-graph", source) == compile_proof(source, text)
        prefix, leaf, suffix = text.rpartition("x")
        assert leaf
        verify(source, prefix + "y" + suffix, reject=True)

    # Extend an independently compiled application by its own constructor.
    # Only graph replay sees the deep syntax, so no textual parse limit can
    # account for a refusal.
    signature = ("o : type\nyes : o\nstep : o -> o\nfork : o -> o -> o\n"
                 "wrap : (o -> o) -> o -> o\nalias : o = yes\n")
    source.write_text(signature + "%query o")

    def nested(head, count, leaf="yes"):
        seed = {"wrap": f"wrap (x => {leaf}) yes",
                "fork": "fork yes yes", "step": f"step {leaf}"}[head]
        header, *rows, query, check = compile_proof(source, f"%check {seed} : o").splitlines()
        _, goal, term = check.split()
        refs = {r.split()[1]: i for i, r in enumerate(rows) if r.startswith("const ")}

        def emit(row):
            rows.append(row)
            return len(rows) - 1

        for _ in range(1, count):
            if head == "wrap":
                term = emit(f"lam {term}")
                term = emit(f"app {refs['wrap']} {term}")
                term = emit(f"app {term} {refs['yes']}")
            elif head == "fork":
                left = emit(f"app {refs['fork']} {term}")
                term = emit(f"app {left} {term}")
            else:
                term = emit(f"app {refs['step']} {term}")
        return "\n".join([header, *rows, query, f"check {goal} {term}", ""])

    def too_deep(data):
        cert.write_text(data)
        p = invoke(checker, "--verify-proof", cert, source)
        assert p.returncode == 2 and not p.stdout and "too deep" in p.stderr, p.stderr

    # Operand checks suspend their parent. Repeated applications and
    # lambda arguments both cross the former cumulative depth limits.
    verify(source, nested("step", 255))
    verify(source, nested("step", 1024))
    deep = nested("wrap", 512)
    verify(source, deep)
    too_deep(nested("wrap", 127, "alias"))

    # A shared diamond has exponential tree size. Every incoming edge
    # still pays, including the second lookup of a checked argument.
    verify(source, nested("fork", 1024))
    short = invoke(checker, "--verify-proof", cert, "--steps", "4096", source)
    assert short.returncode == 2 and not short.stdout and "budget" in short.stderr

    # A long prefix without an operand suspension stays bounded.
    body, check = deep.split("query (o)\n")
    _, goal, term = check.split()
    start = int(term) + 1
    prefix = "".join(f"lam {j}\n" for j in range(start - 1, start + 255))
    too_deep(body + prefix + f"query (o)\ncheck {goal} {start + 255}\n")

    # A variable or a lambda cannot head a deep application.
    for head in ("var 0", f"lam {term}"):
        too_deep(body + f"{head}\napp {start} {term}\nquery (o)\ncheck {goal} {start + 1}\n")

    # The same deep term cannot become a goal or an installed binding.
    too_deep(body + f"query (o)\ncheck {term} {term}\n")
    source.write_text(signature + "%synth term : o")
    too_deep(body + f"bind term {goal} {term}\n")

    for name in ("apply", "swap", "tensor", "transpose", "pythagoras", "imports", "contra", "integers",
                 "vector-sudoku", "fold-package", "fold-algebra", "layout", "machine", "grids"):
        path = examples / (name + ".no")
        compile_proof(path, run(no, "--proof", path))

    (root / "grid_layout.no").write_bytes((examples / "grid_layout.no").read_bytes())
    # Named certificates follow the same offside rule as source
    # declarations. A deeper line can continue the previous proof.
    source.write_text("x : nat\ny : nat\n%synth a : nat\n%synth b : nat\n")
    named = compile_proof(source, "a = x\nb = y\n")
    assert compile_proof(source, "a =\n  x\nb =\n  y\n") == named
    for malformed in ("a = x.\nb = y.", "a = x b = y", "a = x\n  b = y"):
        verify(source, malformed, reject=True)

    # Each row and box is a permutation, but the columns repeat.
    # An extra proof of allDifferent can explicitly allow this pattern.
    boards = (examples / "grids.no").read_text().partition("%query")[0]
    repeated = "%query sudoku [[1,2,3,4],[3,4,1,2],[1,2,3,4],[3,4,1,2]] 2"
    source.write_text(boards + "allow : allDifferent [A,B,A,B]\n" + repeated)
    graph = run(no, "--proof-graph", source)
    verify(source, graph)
    verify(source, run(no, "--no-jit", "--proof-graph", source))
    source.write_text(boards + repeated)
    assert run(no, source).strip() == "no_answer"
    verify(source, graph, reject=True)

    # Replay a single answer to each structured query, including the
    # positions and permutations that the example normally enumerates.
    structured = (examples / "structured.no").read_text()
    source.write_text(structured.replace("%query all ", "%query "))
    compile_proof(source, run(no, "--proof", source))
    verify(source, run(no, "--proof-graph", source))
    signature = structured.split("%query", 1)[0]
    # Compare the checked squared difference with numeric reification.
    source.write_text(signature + """
%query residual (-2) (2*reify ((-2)=3))
%query residual 3 (2*reify (3=3))
%query red (ap (ap k k) (ap s k)) k
%query rev {sk} [s,k,k] [k,k,s]
%query chunks {nat} 0 [] []
""")
    graph = compile_proof(source, run(no, "--proof", source))
    source.write_text(source.read_text().replace("residual (-2)", "residual 8"))
    verify(source, graph, reject=True)
    source.write_text(signature + "%query all residual _ 50\n%query all residual _ 0")
    assert sorted(run(no, source).splitlines()) == ["residual (-2) 50", "residual 3 0", "residual 8 50"]
    source.write_text(signature + "%query all chunks {nat} 0 [1] _\n%query chunks {nat} 2 [1,2,3] _")
    assert run(no, source).splitlines() == ["no_answer", "no_answer"]

    # Generate the three LF derivations independently. Two private coin
    # proofs have the same visible key. Work on both sides of a nested
    # split can exhaust one slice before reaching its next choice.
    family = "u0 : type\nh0 : u0\n"
    holds = ["h0"]
    for i in range(1, 8):
        family += f"u{i} : type\nh{i} : u{i-1} -> u{i-1} -> u{i}\n"
        holds.append(f"(h{i} {holds[-1]} {holds[-1]})")
    family += ("p : nat -> type\nbranch : nat -> type\ncoin : nat -> type\n"
               "one : u7 -> u5 -> coin 1\ntwo : u7 -> u5 -> coin 2\n"
               "quick : branch 7\nslow : (0 i : nat) -> u4 -> coin i -> branch 1\n"
               "choose : u3 -> u4 -> u5 -> u6 -> branch I -> p I\n")
    source.write_text(family + "%query p _")
    private = [(7, "quick")]
    for i, label in enumerate(("one", "two"), 1):
        coin = f"({label} {holds[7]} {holds[5]})"
        private.append((1, f"(slow {i} {holds[4]} {coin})"))
    claims = []
    for key, evidence in private:
        term = f"(choose {{{key}}} {' '.join(holds[3:7])} {evidence})"
        claims.append(f"%check {term} : (p {key})")
        verify(source, claims[-1])
    verify(source, claims[-1].replace("(p 1)", "(p 7)"), reject=True)
    walk = family + "%query all p _"
    source.write_text(walk)
    full = run(no, "--draw", source).splitlines()
    assert sorted(row.split(" ", 3)[3] for row in full) == sorted(f"p {i}" for i, _ in private)
    source.write_text(family + "%query p _")
    found = [run(no, "--proof", "--range", "--bits", row.split()[0], source).strip() for row in full]
    assert sorted(found) == sorted(claims)
    source.write_text(walk)
    for cold in ((), ("--cold",)):
        for mode in (("--draw",), ("--bit-depth", "2"), ("--draw-answers",)):
            census = mode == ("--draw-answers",)
            ref = run(no, *mode, *cold, source).splitlines()
            if census:
                assert sorted(ref) == sorted({f"p {i}" for i, _ in private})
            else:
                assert ref == full
            complete = False
            for fuel in (256, 512, 1024, 1152, 2048, 4096):
                result = invoke(no, *mode, *cold, "--steps", str(fuel), source)
                rows = result.stdout.splitlines()
                if result.returncode:
                    assert census and not complete and result.returncode == 2 and not rows
                    assert "budget_exhausted" in result.stderr
                elif rows and rows[-1] == "budget_exhausted":
                    assert not census and not complete and rows[:-1] == ref[:len(rows)-1]
                else:
                    assert rows == ref, (fuel, rows, ref)
                    complete = True
            assert complete

    # An erased argument is still part of the checked evidence. Two
    # parameters unified by a premise must use the same selected fact.
    tokens = ("token : type\ntick : token\ntock : token\nmark : type = token\n"
              "same : token -> token -> type\nrefl : same X X\np : nat -> type\n")
    for decl, body in [("(0 x : mark) ->", "{v}"), ("{0 x : token} ->", "{{{v}}}"),
                       ("(0 x y : token) -> same x y ->", "{v} {v} (refl {{{v}}})")]:
        source.write_text(tokens + f"hidden : {decl} p 1\n%query p _")
        for bits, name in (("0", "tick"), ("1", "tock")):
            text = f"%check (hidden {body.format(v=name)}) : (p 1)\n"
            graph = compile_proof(source, text)
            assert run(no, "--proof", "--bits", bits, source) == text
            assert run(no, "--proof-graph", "--bits", bits, source) == graph

    # An erased argument can contain a tree of ordinary premises.
    # Its proof choices and labels must agree with a direct arrow.
    stamps = ("ink : type\nlight : ink\ndark : ink\npigment : type = ink\n"
              "stamp : type\nseal : pigment -> stamp\nticket : type\n"
              "both : stamp -> stamp -> ticket\np : nat -> type\nhidden : ")
    proofs = [f"(both (seal {x}) (seal {y}))" for x in ("light", "dark")
              for y in ("light", "dark")]
    weighted = ("--draw", "--weight", "light=3")
    source.write_text(stamps + "ticket -> p 2\n%query all p _")
    reference = run(no, *weighted, source)
    program = stamps + "(0 t : ticket) -> p 2\n"
    source.write_text(program + "%query all p _")
    assert run(no, *weighted, source) == run(no, *weighted, "--cold", source) == reference
    assert run(no, "--draw-answers", source).splitlines() == ["p 2"]
    source.write_text(program + "%query p _")
    for n, proof in enumerate(proofs):
        text = f"%check (hidden {proof}) : (p 2)"
        graph = compile_proof(source, text)
        assert run(no, "--bits", f"{n:02b}", "--proof-graph", source) == graph
    # A repeated wire chooses one ticket. Different tickets can be
    # constructed independently when the premise is absent.
    for premise, expected in [("same x y ->", len(proofs)), ("", len(proofs)**2)]:
        src = stamps.split("hidden :")[0] + "same : ticket -> ticket -> type\neqT : same X X\n"
        source.write_text(src + f"r : (0 x y : ticket) -> {premise} p 2\n%query all p _")
        draws = run(no, *weighted, source)
        assert draws == run(no, *weighted, "--cold", source) and len(draws.splitlines()) == expected

    # The recursive interval may itself contain valid proofs. Search
    # cannot close it, and must still find the direct proof on either side.
    for bit, arms in [("0", "tick : token\nstep : token -> token"),
                      ("1", "step : token -> token\ntick : token")]:
        source.write_text("token : type\n" + arms +
                          "\np : nat -> type\nhidden : (0 x : token) -> p 2\n%query p _")
        branch = str(1-int(bit))
        for depth in (0, 1, 5):
            value = "(step " * depth + "tick" + ")" * depth
            graph = compile_proof(source, f"%check (hidden {value}) : (p 2)")
            assert run(no, "--proof-graph", "--bits", branch*depth+bit, source) == graph
        assert run(no, "--bits", branch, source).endswith(" need_bit 2\n")
        source.write_text(source.read_text().replace("p 2", "p 3"))
        verify(source, graph, reject=True)

    # A suspended rule still owns its interval. Forwarding an alias
    # must retain a separate address for each proof of the same answer.
    facts = "token : type\ntick : token\nhigher : (token -o token) -> token\n"
    ask = "p : nat -> type\nhidden : (0 x : token) -> p 2\n%query p _"
    for extra in ("", "alias : type = token\nother : (token -o token) -> alias\n"):
        source.write_text(facts + extra + ask)
        opts = ("--weight", "tick=2") if extra else ()
        branches = {"0": "tick", "10" if extra else "1": "(higher (x => x))"}
        if extra:
            branches["11"] = "(other (x => x))"
        suspended = False
        for bits, term in branches.items():
            graph = compile_proof(source, f"%check (hidden {term}) : (p 2)")
            flags = (*opts, "--bits", bits)
            row = run(no, *flags, source)
            assert row.startswith(bits + " ")
            if row.endswith(" unresolved\n"):
                assert term != "tick"
                suspended = True
            else:
                assert run(no, *flags, "--proof-graph", source) == graph
        run(no, "--draw-answers", source, reject=suspended)

    # Projections on the owner and inside a proof value use the same
    # source convention, including arguments before and after a selector.
    source.write_text("token : type\ntick : token\nticket : type\nwrap : token -> ticket\n"
                      "p : nat -> type\nh : (0 x : ticket) -> p 1 & p 2\n%query p _")
    graph = compile_proof(source, "%check (snd (h (wrap tick))) : (p 2)")
    assert run(no, "--bits", "1", "--proof-graph", source) == graph
    for offer, values in [
        ("both : token & token", ["(fst both)", "(snd both)"]),
        ("ink : type\nmark : ink\nboth : ink -> ((ink -> token) & token)",
         ["((fst (both mark)) mark)", "(snd (both mark))"]),
        ("both : token & (token & token)",
         ["(fst both)", "(fst (snd both))", "(snd (snd both))"]),
    ]:
        family = ("token : type\ntick : token\n" + offer +
                  "\nticket : type\nwrap : token -> ticket\np : nat -> type\n"
                  "h : (0 x : ticket) -> p 2\n")
        source.write_text(family + "%query all p _")
        opts = ("--weight", "both=3")
        rows = run(no, "--draw", *opts, source)
        assert rows == run(no, "--draw", "--cold", *opts, source)
        assert run(no, "--draw-answers", source).strip() == "p 2"
        source.write_text(family + "%query p _")
        expected = [compile_proof(source, f"%check (h (wrap {term})) : (p 2)")
                    for term in ["tick", *values]]
        actual = [run(no, "--proof-graph", "--bits", line.split()[0], *opts, source)
                  for line in rows.splitlines()]
        assert sorted(actual) == sorted(expected)

    # Each scalar tag has exactly one possible derivation. Use the checker
    # to decide which facts match, independently of either search path.
    terms = ("red", "blue", "alias", "(f red)", "(f blue)")
    facts = "".join(f"fact{i} : gate (wrap {term}) {i}\n" for i, term in enumerate(terms))
    claims = [f"%check (select {{{i}}} fact{i}) : tag {i}" for i in range(len(terms))]
    for body in ("red", "x"):
        program = ("color : type\nred : color\nblue : color\nalias : color = red\n"
                   f"wrap : color -> color\nf : color -> color = x => {body}\n"
                   "gate : color -> nat -> type\ntag : nat -> type\n" + facts +
                   "select : gate (wrap (f red)) K -> tag K\n")
        source.write_text(program + "%query tag _")
        expected = []
        for i, claim in enumerate(claims):
            cert.write_text(claim)
            verdict = invoke(checker, "--verify-proof", cert, source)
            if verdict.returncode == 0:
                expected.append(f"tag {i}")
            else:
                assert verdict.returncode == 2 and "type mismatch" in verdict.stderr, verdict
        assert expected and len(expected) < len(terms)
        if body == "red":
            # Changing the constant function to identity separates the two calls.
            proof = claims[terms.index("(f blue)")]
            graph = compile_proof(source, proof)
            source.write_text(replace(source.read_text(), "x => red", "x => x"))
            verify(source, proof, reject=True)
            verify(source, graph, reject=True)
        source.write_text(program + "%query all tag _")
        for flags in ((), ("--draw-answers",)):
            actual = run(no, *flags, source).splitlines()
            assert sorted(actual) == sorted(expected), (body, flags, expected, actual)

    # Direct aliases can use the named proof. A compound decision
    # includes a second obligation and cannot use the proof alone.
    small = "small : nat -> type = x => lt x 2\nanother : small 0\n"
    for body in ("small", "x => small x", "x => lt x 2"):
        source.write_text(small + f"p : nat -> type = {body}\n%query p _")
        claim = "%check another : (p 0)"
        verify(source, claim)
        assert run(no, "--bits", "0", "--proof", source).strip() == claim
        source.write_text(small + "p : nat -> type = x => small x & lt 0 1\n%query p _")
        verify(source, claim, reject=True)
    # A callback supplies the caller's actual input even when its
    # reduced type is independent of that input.
    hidden = ("%use relations\na : nat -> type = x => lt (mul 0 x) 0\n"
              "b : nat -> type = a\nfact : a 5\n")
    source.write_text(hidden + "%query each {nat} [6] b")
    verify(source, "%check (eachCons {nat} {b} {6} {[]} fact (eachNil {nat} {b})) "
                   ": (each {nat} [6] b)")
    assert run(no, source).strip() == "each {nat} [6] b"
    compile_proof(source, run(no, "--proof", source))
    verify(source, run(no, "--proof-graph", source))
    source.write_text(hidden + "%query each {nat} [] b")
    assert run(no, source).strip() == "each {nat} [] b"
    # Match operands at the same primitive, including a raw conclusion,
    # a changed coordinate, a different arity and an arithmetic preimage.
    for declaration, proof in [
        ("fact : lt 5 3", "fact"),
        ("a : nat -> type = x => lt 5 x\nfact : a 3", "fact"),
        ("a : nat -> nat -> type = x y => lt y x\nfact : a 3 5", "fact"),
        ("a : nat -> type = x => lt (add x 1) 3\nfact : a 4", "fact"),
        ("data : type = lt 5 3\nfact : data", "fact"),
    ]:
        task = "b : nat -> type = x => lt x 3\n" + declaration + "\n%query b 5"
        source.write_text(task)
        claim = run(no, "--proof", source)
        assert claim.strip() == f"%check {proof} : (b 5)"
        graph = compile_proof(source, claim)
        verify(source, run(no, "--proof-graph", source))
        source.write_text(task.replace("query b 5", "query b 6"))
        verify(source, graph, reject=True)
        assert run(no, source).strip() == "no_answer"
    source.write_text("a : nat -> type = x => lt x 3 & ne 2 x\n"
                      "extra : lt 5 3 & ne 2 5\n%query a 5")
    compile_proof(source, run(no, "--proof", source))
    source.write_text("opaque : nat\na : nat -> type = x => lt opaque x\n"
                      "b : nat -> type = a\nf : a 5\n%query b _")
    verify(source, run(no, "--proof-graph", source))
    # Derive multiplicities from independent checks of every proof
    # and public coordinate, including a fact with a shifted operand.
    finite = """a : nat -> type = x => lt x 3
b : nat -> type = y => lt 5 y
shift : nat -> type = z => lt 5 (add z 1)
raw : lt 5 3
first : a 5
moved : shift 2
other : lt 4 3
p : nat -> type
use : lt X 8 -o b X -o p X
"""
    source.write_text(finite + "%query p _")
    expected = []
    for proof in ("decide", "raw", "first", "moved", "other"):
        for x in range(8):
            cert.write_text(f"%check (use {{{x}}} decide {proof}) : p {x}")
            verdict = invoke(checker, "--verify-proof", cert, source)
            if not verdict.returncode:
                expected.append(f"p {x}")
            else:
                assert verdict.returncode == 2 and (
                    "type mismatch" in verdict.stderr or "wrong polarity" in verdict.stderr), verdict
    source.write_text(finite + "%query all p _")
    assert sorted(run(no, source).splitlines()) == sorted(expected)
    assert sorted(run(no, "--draw-answers", source).splitlines()) == sorted(set(expected))

    # A direct conjunction can use a proof of the entire judgment, even
    # if its declaration follows the use. Child proofs remain independent.
    premise = ("p : nat -> nat -> type\nhit : (lt X 2 & ne X 4) -> p X X\n")
    pair = "left : lt 3 2\nright : ne 3 4\n"
    whole = "pass : lt 3 2 & ne 3 4\n"
    source.write_text(premise + pair + "%query p X X")
    verify(source, "%check (hit {3} <left,right>) : p 3 3")
    verify(source, "%check (hit {3} left) : p 3 3", reject=True)
    source.write_text(premise + pair + "%query all p X X")
    assert run(no, source).splitlines() == ["p 0 0", "p 1 1", "p 3 3", "p 3 3"]
    assert sorted(run(no, "--draw-answers", source).splitlines()) == ["p 0 0", "p 1 1", "p 3 3"]
    # Each declared projection is a distinct path. Compare whole proof
    # graphs to the checked products instead of fixing a decoder prefix.
    def conjunction_paths(decls, children):
        source.write_text(decls + "%query p X X")
        private = ["pass", *(f"<{l},{r}>" for l in children[0] for r in children[1])]
        expected = [compile_proof(source,f"%check (hit {{3}} {pf}) : p 3 3") for pf in private]
        source.write_text(decls + "%query all p X X")
        rows = run(no,"--bit-depth","24",source).splitlines()
        source.write_text(decls + "%query p X X")
        found = [run(no,"--range","--bits",row.split()[0],"--proof-graph",source)
                 for row in rows if row.endswith(" p 3 3")]
        assert sorted(found) == sorted(expected)
    conjunction_paths(premise + pair + "pass : lt 3 2 & ne 3 4 = <left,right>\n",
                      (["left","fst pass"], ["decide","right","snd pass"]))
    conjunction_paths(premise + whole, (["fst pass"], ["decide","snd pass"]))
    source.write_text(premise + whole + "%query p X X")
    graph = compile_proof(source, "%check (hit {3} pass) : p 3 3")
    source.write_text(premise + whole + "%query all p X X")
    for flags in ((), ("--no-jit",), ("--draw-answers",),
                  ("--draw-answers", "--trace-draws"),
                  ("--draw-answers", "--trace-draws", "--cold")):
        count = 1 if "--draw-answers" in flags else 3
        assert sorted(run(no, *flags, source).splitlines()) == ["p 0 0", "p 1 1"] + ["p 3 3"] * count
    changed = premise + whole.replace("ne 3 4", "ne 3 5")
    source.write_text(changed + "%query p X X")
    verify(source, graph, reject=True)
    verify(source, "%check (hit {3} <fst pass,decide>) : p 3 3")
    source.write_text(changed + "%query all p X X")
    assert run(no, source).splitlines() == ["p 0 0", "p 1 1", "p 3 3"]

    # Project a checked offer, including mixed and nested results.
    # The extra proof is outside the arithmetic decision's range.
    small = "p : nat -> type = x => lt x 2\n"
    offer = small + "both : lt 3 2 & ne 3 4\n"
    source.write_text(offer + "%query p _")
    graph = compile_proof(source, "%check (fst both) : p 3")
    assert run(no, "--bits", "1", "--proof-graph", source) == graph
    verify(source, "%check (snd both) : p 3", reject=True)
    for flags in (("--air", "16"), ("--air-witness", "16"), ("--separator", "16", "auto")):
        run(no, *flags, source, reject=True)
    source.write_text(offer + "%query all p _")
    for flags in ((), ("--no-jit",), ("--draw-answers",)):
        assert sorted(run(no, *flags, source).splitlines()) == ["p 0", "p 1", "p 3"]
    # A projected function can have arguments on either side of the
    # projection. The shorthand elaborates to exactly the same graph.
    source.write_text(small + "gate : type\nkey : gate\n"
                      "offer : type = (gate -o p 3) & ne 4 5\n%apply offer = fst\n"
                      "both : offer\n%query p _")
    graph = compile_proof(source, "%check (both key) : p 3")
    assert graph == compile_proof(source, "%check ((fst both) key) : p 3")
    assert run(no, "--bits", "1", "--proof-graph", source) == graph
    source.write_text(small + "gate : type\nkey : gate\n"
                      "both : (1 x : nat) -> gate & (p x & gate)\n"
                      "q : nat -> type\nvia : lt X 2 -> q X\n%query q 3")
    graph = compile_proof(source, "%check (via {3} (fst (snd (both 3)))) : q 3")
    assert run(no, "--proof-graph", source) == graph
    # A transparent arrow exposes the original application itself.
    source.write_text("token : type\ntick : token\npkg : type = token -o lt 3 2\n"
                      "both : pkg\n" + small + "%query p 3")
    assert run(no, "--proof-graph", source) == compile_proof(source, "%check (both tick) : p 3")
    run(no, "--air", "16", source, reject=True)
    # Reduced whole conclusions have a single path even when an
    # argument arrives after the declaration and is selected by a pin.
    rigid = "p : nat -> type\nok : p 0\ngate : type\nkey : gate\n"
    for decl, proof in [
        ("hit : not (not (p 3))", "hit"),
        ("t : nat -> type = n => p n\nhit : not (not (t 3))", "hit"),
        ("t : nat -> type = n => not (not (p n))\nhit : t 3", "hit"),
        ("t : type = not (p 3)\nhit : not t", "hit"),
        ("t : type = gate -o not (not (p 3))\nhit : t", "(hit key)"),
        ("hit : not (not (gate -o p 3))", "(hit key)"),
        ("t : type = (gate -o not (not (p 3))) & lt 0 1\n%apply t = fst\nhit : t",
         "(hit key)"),
        ("pin : nat -> type\nthree : pin 3\n"
         "hit : (0 n : nat) -> pin n -o not (not (p n))", "(hit 3 three)"),
    ]:
        source.write_text(rigid + decl + "\n%query p _")
        graph = compile_proof(source, f"%check {proof} : p 3")
        assert run(no, "--bits", "1", "--proof-graph", source) == graph
        source.write_text(rigid + decl + "\n%query all p _")
        for flags in ((), ("--no-jit",), ("--draw-answers", "--weight", "hit=3")):
            assert sorted(run(no, *flags, source).splitlines()) == ["p 0", "p 3"]
    source.write_text(rigid + "hit : not (p 3)\n%query all p _")
    assert run(no, source).splitlines() == ["p 0"]

    # A higher-order alias can reveal its family only when applied.
    target = "target : type -> type = x => x\n"
    source.write_text(target + "allow : target (lt 3 2)\n" + small + "%query p _")
    verify(source, run(no, "--bits", "0", "--proof-graph", source))
    run(no, "--air", "16", source, reject=True)
    run(no, "--separator", "16", "auto", source, reject=True)
    for decl in ("allow : target (apart 1 [1])", "allow : not (not (apart 1 [1]))"):
        source.write_text("%use constraints\n" + target + decl + "\ngoal : nat -> type\n"
                          "accept : allDifferent [1,1] -o goal 0\n%query goal 0")
        verify(source, run(no, "--proof-graph", source))
        assert run(no, source) == run(no, "--no-jit", source) == "goal 0\n"

    # A neutral function does not determine the matching tuple, but
    # its concrete application can expose a first-order result.
    for field in ("apart (f 1) [1]", "apart 1 [f 1]"):
        source.write_text("%use constraints\n"
                          f"special : (nat -o nat) -> type = f => {field}\n"
                          "allow : special (x => x)\ngoal : nat -> type\n"
                          "accept : allDifferent [1,1] -o goal 0\n%query goal 0")
        assert run(no, source) == run(no, "--no-jit", source) == "goal 0\n"
        verify(source, run(no, "--proof-graph", source))
    for result in ("p 3", "p (add x 1)"):
        source.write_text(rigid + f"view : nat -> type = x => {result}\nhit : view 2\n%query all p _")
        assert run(no, source).splitlines() == ["p 0", "p 3"]
        assert sorted(run(no, "--draw-answers", source).splitlines()) == ["p 0", "p 3"]

    # A projected closed higher-order field can reduce to a scalar.
    source.write_text(small + "f : (nat -o nat) -> type = g => lt (g 3) 2\n"
                      "both : f (x => x) & ne 0 1\n%query p 3")
    assert run(no, "--proof-graph", source) == compile_proof(source, "%check (fst both) : p 3")
    run(no, "--separator", "16", "auto", source, reject=True)
    # List signs use the selected telescope, including its own binders.
    source.write_text("%use lists\np : list int -> type\ngate : type\n"
                      "both : gate & ((0 xs : list int) -> p xs)\n%query p [-0]")
    verify(source, run(no, "--proof-graph", source))
    # The fast permutation plan would lose the two diagonal answers.
    source.write_text("both : ne 1 1 & ne 2 2\npick : nat -> nat -> type = x y => "
                      "lt 0 x & (lt x 3 & (lt 0 y & (lt y 3 & ne x y)))\n"
                      "%query all pick _ _")
    for flags in ((), ("--no-jit",), ("--draw-answers",)):
        assert sorted(run(no, *flags, source).splitlines()) == [
            "pick 1 1", "pick 1 2", "pick 2 1", "pick 2 2"]

    # An arbitrary result family can supply keys outside the apparent
    # interval. A checked witness excludes any closed census of just 0,1.
    for family, result, actual in [
        ("type", "a", "(p 3)"),
        ("nat -> type", "a 3", "p"),
        ("type", "not a", "(not (p 3))"),
    ]:
        for extra in ("", " & gate"):
            decls = small + f"gate : type\nany : (0 a : {family}) -> {result}{extra}\n"
            supplied = f"(any {actual})"
            if extra:
                supplied = f"(fst {supplied})"
            source.write_text(decls + "%query p _")
            compile_proof(source, f"%check {supplied} : p 3")
            for flags in (("--air", "16"), ("--air-witness", "16"), ("--separator", "16", "auto")):
                run(no, *flags, source, reject=True)
            source.write_text(decls + "%query all p _")
            for flags in ((), ("--no-jit",)):
                assert run(no, *flags, source).splitlines() == ["p 0", "p 1", "unresolved"]
            run(no, "--draw-answers", source, reject=True)
            run(no, "--bit-depth", "16", source, reject=True)
    # A type index cannot replace the checked result family itself.
    index = "%use relations\ntag : (0 a : type) -> type\nboth : (0 a : type) -> tag a & tag a\n"
    (root / "any.no").write_text("gate : type\nany : (0 a : type) -> a & gate")
    for prefix in ("", index, "%import any\n"):
        source.write_text(prefix + small + "%query p _")
        assert run(no, "--air", "16", source).startswith("NO-NAT-1 ")
        assert run(no, "--separator", "16", "auto", source).splitlines() == ["$values 0", "$values 1"]
        source.write_text(prefix + small + "%query all p _")
        assert sorted(run(no, "--draw-answers", source).splitlines()) == ["p 0", "p 1"]
    source.write_text("%import any\n%open any\n" + small + "%query p _")
    run(no, "--air", "16", source, reject=True)

    # Both comparisons are false at 3. Only the pair of visible
    # assumptions proves it. No scalar export may claim the smaller set.
    (root / "left.no").write_text("lo : lt 3 2")
    (root / "right.no").write_text("hi : ne 3 3")
    header = "%import left\n%import right\n%open left\n"
    family = "p : nat -> type = x => lt x 2 & ne x 3\n"
    source.write_text(header + "%open right\n" + family + "%query p _")
    graph = compile_proof(source, "%check <left::lo,right::hi> : p 3")
    assert run(no, "--bits", "10100", "--proof-graph", source) == graph
    for proof in ("decide", "<left::lo,decide>", "<decide,right::hi>"):
        verify(source, f"%check {proof} : p 3", reject=True)
    for flags in (("--air", "16"), ("--air-witness", "16"), ("--separator", "16", "auto")):
        run(no, *flags, source, reject=True)
    source.write_text("%import left\n%open left\n" + family + "%query p _")
    verify(source, graph, reject=True)
    source.write_text(header + "%open right\n" + family + "%query all p _")
    for flags in ((), ("--no-jit",), ("--draw-answers",), ("--draw-answers", "--cold")):
        assert sorted(run(no, *flags, source).splitlines()) == ["p 0", "p 1", "p 3"]
    # Every producer clashes with a literal of its own component.
    source.write_text("lo : lt 3 7\nhi : ne 3 4\n" + family + "%query p _")
    assert run(no, "--air", "16", source).startswith("NO-NAT-1 ")
    source.write_text("%use constraints\nlow : not (lt 2 1)\nhigh : not (lt 1 2)\n"
                      "%query permutation 1 [2]")
    for flags in ((), ("--no-jit",)):
        proof = run(no, *flags, "--proof", source)
        assert "<low, high>" in proof
        verify(source, proof)

    nested = ("p : nat -> type = x => lt x 2 & (ne x 3 & ne x 4)\n"
              "left : lt 3 2\nright : ne 3 3\nthird : ne 3 4\n")
    source.write_text(nested + "%query p _")
    for bits, last in (("011110", "decide"), ("10000", "third")):
        graph = compile_proof(source, f"%check <left, <right, {last}>> : p 3")
        assert run(no, "--bits", bits, "--proof-graph", source) == graph
    source.write_text(nested + "%query all p _")
    assert run(no, source).splitlines() == ["p 0", "p 1", "p 3", "p 3"]

    # A pair is never a call to an LF object named pair. A later
    # component may supply the argument needed to compare a neutral.
    rigid = ("f : nat -> nat\np : nat -> type = x => lt (f x) 1 & ne x 1\n"
             "left : lt (f 1) 1\nright : ne 1 1\n%query p _")
    for prefix in ("", "pair : type\n"):
        source.write_text(prefix + rigid)
        graph = compile_proof(source, "%check <left, right> : p 1")
        assert run(no, "--bits", "10100", "--proof-graph", source) == graph
        source.write_text(prefix + rigid.replace("left : lt (f 1)", "left : lt (f 2)"))
        verify(source, graph, reject=True)
        assert run(no, "--bits", "10100", "--proof-graph", source) == compile_proof(
                source, "%check <left, decide> : p 2")
    alias = rigid.replace("left : lt (f 1) 1", "a : nat -> type = n => lt (f n) 1\nleft : a 1")
    source.write_text(alias)
    graph = compile_proof(source, "%check <left, right> : p 1")
    assert run(no, "--bits", "10100", "--proof-graph", source) == graph
    source.write_text(alias.replace("left : a 1", "left : a 2"))
    verify(source, graph, reject=True)
    assert run(no, "--bits", "10100", "--proof-graph", source) == compile_proof(
                source, "%check <left, decide> : p 2")
    source.write_text("u : nat\nidentity : nat -> nat = n => n\n"
                      "p : nat -> type = x => lt (identity u) 1 & ne x 1\n"
                      "left : lt u 1\nright : ne 1 1\n%query p 1")
    verify(source, run(no, "--proof-graph", source))
    # A closed opaque value is available to both private children even
    # if neither child can compute that value from arithmetic.
    for first in ("lt u 1", "not (ne u 1)"):
        source.write_text(f"u : nat\np : nat -> type = x => {first} & ne x 1\n"
                          f"a : type = {first}\nleft : a\nright : ne 1 1\n%query p 1")
        graph = compile_proof(source, "%check <left, right> : p 1")
        assert run(no, "--proof-graph", source) == graph

    # A recovered neutral and a primitive head share the original
    # natural wire even when the comparison widens it to int.
    for left in ("left : int_lt (of_nat u) 1", "a : type = int_lt (of_nat u) 1\nleft : a"):
        source.write_text("u : nat\np : nat -> type = x => int_lt (of_nat u) 1 & ne x 1\n"
                          + left + "\nright : ne 1 1\n%query p 1")
        graph = compile_proof(source, "%check <left,right> : p 1")
        assert run(no, "--proof-graph", source) == graph

    # A refutation of a conjunction can be introduced by either
    # component. The projection belongs to the positive source only.
    family = ("either : nat -> type = x => not (lt 0 x & ne x 0)\n"
              "p : nat -> type = x => lt x 5 & either x\n")
    offered = "offer : not (lt 0 3) & not (ne 3 0)\n"
    source.write_text(family + offered + "%query p _")
    for bits, side, pick in (("10", "inl", "fst"), ("11", "inr", "snd")):
        claim = f"%check <decide, ({side} ({pick} offer))> : p 3"
        graph = compile_proof(source, claim)
        assert run(no, "--bits", bits, "--proof-graph", source) == graph
        verify(source, claim.replace(side, "inr" if side == "inl" else "inl"), reject=True)
    for flags in (("--air", "16"), ("--air-witness", "16"), ("--separator", "16", "auto")):
        run(no, *flags, source, reject=True)
    source.write_text(family + offered + "%query all p _")
    for flags in ((), ("--no-jit",)):
        assert run(no, *flags, source).splitlines() == ["p 0", "p 3", "p 3"]
    assert sorted(run(no, "--draw-answers", source).splitlines()) == ["p 0", "p 3"]
    source.write_text("refute : nat -> type = x => not (lt 0 x)\n"
                      "whole : not (lt 0 3 & ne 3 0)\n%query refute 3")
    verify(source, "%check (fst whole) : refute 3", reject=True)
    assert run(no, source).strip() == "no_answer"

    # Direct premises retain the caller's repeated slots and grade.
    for arrow in ("->", "-o"):
        source.write_text("p : nat -> nat -> type\n"
                          f"hit : lt X 5 {arrow} not (lt 0 X & ne X 0) {arrow} p X X\n"
                          "right : not (ne 3 0)\n%query p X X")
        graph = compile_proof(source, "%check (hit {3} decide (inr right)) : p 3 3")
        assert run(no, "--bits", "1", "--proof-graph", source) == graph
        source.write_text(source.read_text().replace("ne 3 0", "ne 4 0"))
        verify(source, graph, reject=True)

    # Nested duals can expose a pair or another injection.
    for decl, proof in [
        ("not (not (lt x 2 & ne x 3) & lt 0 1)", "(inl <left, right>)"),
        ("not ((not (lt x 2) & not (ne x 3)) & lt 0 1)", "(inl (inl left))"),
        ("lt x 2 + ne x 3", "(inl left)"),
    ]:
        source.write_text(f"p : nat -> type = x => {decl}\n"
                          "left : lt 3 2\nright : ne 3 3\n%query p 3")
        graph = compile_proof(source, f"%check {proof} : p 3")
        assert run(no, "--proof-graph", source) == graph

    # An injection needs only its selected evidence. The whole decision
    # still waits for the opaque value and prevents a closed census.
    source.write_text("u : nat\np : nat -> type = x => not (lt 0 x & ne u 0)\n"
                      "left : not (lt 0 3)\n%query p 3")
    graph = compile_proof(source, "%check (inl left) : p 3")
    assert run(no, "--bits", "1", "--proof-graph", source) == graph
    assert run(no, "--bits", "0", source).endswith(" unresolved\n")
    run(no, "--draw-answers", source, reject=True)

    # A nested injection needs just its own side. The outer pair
    # still checks its other premise, and a different branch must
    # compare the rigid operand against the exact caller again.
    tree = ("f : nat -> nat\n"
            "p : nat -> type = x => lt x 5 & not (lt 0 x & ne (f (add x 1)) 0)\n"
            "left : not (lt 0 3)\n"
            "r : nat -> type = x => not (ne (f x) 0)\nright : r 4\n%query p 3")
    source.write_text(tree)
    for bits, term in (("10", "inl left"), ("11", "inr right")):
        graph = compile_proof(source, f"%check <decide, ({term})> : p 3")
        assert run(no, "--proof-graph", "--bits", bits, source) == graph
    source.write_text(tree.replace("query p", "query all p"))
    assert run(no, "--draw", source) == run(no, "--draw", "--cold", source)
    run(no, "--draw-answers", source, reject=True)
    source.write_text(tree.replace("right : r 4", "right : r 5"))
    verify(source, graph, reject=True)
    assert run(no, "--bits", "11", source).endswith(" no_answer\n")
    assert run(no, "--bits", "10", source).endswith(" p 3\n")
    source.write_text(tree.replace("lt x 5", "lt x 3"))
    assert run(no, "--bits", "10", source).endswith(" no_answer\n")

    # The nested right injection starts four fields into the caller.
    # The projected proofs share a label and can resume independently.
    (root / "offers.no").write_text("both : not (ne 3 0) & not (ne 3 0)")
    suffix = ("%import offers\n%open offers\nf : nat -> nat\n"
              "h : nat -> type = x => not (lt 0 x & (lt 0 (f (add x 1)) & ne x 0))\n"
              "p : nat -> type = h\n%query p 3")
    source.write_text(suffix)
    for bits, side in (("10", "fst"), ("11", "snd")):
        claim = f"%check (inr (inr ({side} offers::both))) : p 3"
        graph = compile_proof(source, claim)
        assert run(no, "--bits", bits, "--proof-graph", source) == graph
    source.write_text(suffix.replace("query p", "query all p"))
    assert run(no, "--draw", source) == run(no, "--draw", "--cold", source)
    source.write_text(suffix.replace("ne x 0", "ne (add x 1) 0"))
    verify(source, graph, reject=True)
    assert run(no, "--bits", "1", source).endswith(" no_answer\n")

    # Only a complete conversion cancels both negations. One negation
    # changes the proof obligation even when the inner operand matches.
    double = ("p : nat -> type\nhit : not (not (lt 2 1)) -> p 9\n"
              "bad : lt 2 1\n%query p _")
    source.write_text(double)
    graph = compile_proof(source, "%check (hit bad) : p 9")
    assert run(no, "--proof-graph", "--bits", "1", source) == graph
    source.write_text(double.replace("not (not (lt 2 1))", "not (lt 2 1)"))
    verify(source, graph, reject=True)
    assert run(no, "--proof", source).strip() == "%check (hit decide) : (p 9)"

    # Keep the outer negation and exact tree. The pin can arrive later.
    source.write_text("p : nat -> type\npin : nat -> type\ntwo : pin 2\n"
                      "hit : not (lt (mul 0 X) 1 & ne 0 1) -> pin X -> p X\n"
                      "pass : not (lt 0 1 & ne 0 1)\n%query p _")
    graph = compile_proof(source, "%check (hit {2} pass two) : p 2")
    assert run(no, "--proof-graph", source) == graph
    source.write_text("p : nat -> type\nhit : not (ne X 3) -> p X\n"
                      "pass : not (ne 4 3)\n%query all p _")
    assert run(no, source).splitlines() == ["p 3", "p 4"]

    # The caller's scope determines which complete proofs are active.
    (root / "complete.no").write_text(whole)
    (root / "wrapped.no").write_text("%import complete\n" + premise)
    header = "%import wrapped\n%import complete\n%open wrapped\n"
    source.write_text(header + "%query all p X X")
    assert run(no, source).splitlines() == ["wrapped::p 0 0", "wrapped::p 1 1"]
    source.write_text(header + "%open complete\n%query p X X")
    graph = compile_proof(source, "%check (wrapped::hit {3} complete::pass) : wrapped::p 3 3")
    assert run(no, "--bits", "01", "--proof-graph", source) == graph

    # The private decision must prevent a closed permutation shortcut.
    source.write_text("%use constraints\n"
                      "band : nat -> type = x => not (lt x 1) & not (lt 1 x)\n"
                      "pass : band 2\n%query permutation 1 [2]")
    proof = run(no, "--proof", source)
    assert " pass " in proof and run(no, "--no-jit", "--proof", source) == proof
    verify(source, proof)

    # The ANF writer of add X 1 is shared by a premise and a named head.
    shared = ("pin : nat -> type\ntwo : pin 2\n"
              "hit : pin X -> (lt (add X 1) 3 & ne X 8) -> lt (add X 1) 1\n"
              "pass : lt 3 3 & ne 2 8\na : nat -> type = x => lt x 1\n%query a 3")
    source.write_text(shared)
    verify(source, run(no, "--proof-graph", source))
    source.write_text(shared.replace("pass : lt 3", "pass : lt 4"))
    assert run(no, source).strip() == "no_answer"

    # A complete proof can mention a neutral field. Conversion uses
    # the selected branch and does not assume that field is a numeral.
    neutral_guard = ("%data color : type where\n  red : color\n  blue : color\n"
                     "cost : color -> nat = x => case x of\n  red => 2\n  blue => 3\n"
                     "u : color\npin : color -> type\nwarm : pin red\nother : pin u\n"
                     "pass : lt (add (cost u) 1) 1 & ne 1 1\np : nat -> type\n")
    test = "(lt (add (cost X) 1) 1 & ne 1 1)"
    for premises, proof in ((f"{test} -> pin X", "pass other"), (f"pin X -> {test}", "other pass")):
        task = neutral_guard + f"hit : {premises} -> p 3\n%query p _"
        source.write_text(task)
        graph = compile_proof(source, f"%check (hit {{u}} {proof}) : p 3")
        pair = proof.replace("pass", "<fst pass, snd pass>")
        paired = compile_proof(source, f"%check (hit {{u}} {pair}) : p 3")
        # Projecting the right component makes a new left-decision
        # branch possible. The opaque operand cannot discharge it.
        verify(source, f"%check (hit {{u}} {pair.replace('fst pass','decide')}) : p 3", reject=True)
        source.write_text(task.replace("query p", "query all p"))
        assert run(no, source).splitlines() == ["p 3","p 3","unresolved"]
        for flags in (("--draw-answers",), ("--draw-answers", "--cold")):
            run(no, *flags, source, reject=True)
        addresses = run(no, "--bit-depth", "20", source).splitlines()
        source.write_text(task)
        selected = [run(no, "--range", "--bits", row.split()[0], "--proof-graph", source)
                    for row in addresses if row.endswith(" p 3")]
        assert sorted(selected) == sorted([graph, paired])
        source.write_text(task.replace("(cost u) 1", "(cost u) 2"))
        verify(source, graph, reject=True)
        verify(source, paired, reject=True)
        assert run(no, source).strip() == "unresolved"
    # Numeric guards sharing the same calculation remain arithmetic.
    same = "not (ne (add (cost X) 1) (add (cost X) 1))"
    source.write_text(neutral_guard + f"hit : {test} -> {same} -> pin X -> p 3\n%query p _")
    assert run(no, source).strip() == "unresolved"
    source.write_text("u : nat\npass : not (ne u u)\np : nat -> type\n"
                      "hit : not (ne u u) -> p 1\n%query p _")
    assert run(no, "--bits", "0", source).endswith(" unresolved\n")
    verify(source, "%check (hit decide) : p 1", reject=True)
    graph = compile_proof(source, "%check (hit pass) : p 1")
    assert run(no, "--bits", "1", "--proof-graph", source) == graph
    run(no, "--draw-answers", source, reject=True)

    # A comparison can have an empty telescope or depend on data.
    source.write_text("b : type = lt 0 1\ndead : ne 0 0 -o b\n%query b")
    assert run(no, "--bits", "0", "--proof-graph", source) == compile_proof(
        source, "%check decide : b")
    source.write_text("b : type = lt 2 1\nraw : lt 2 1\nc : type = b\n%query c")
    verify(source, run(no, "--proof-graph", source))
    verify(source, "%check decide : c", reject=True)
    paint = ("%data color : type where\n  red : color\n  blue : color\n"
             "cost : color -> nat = x => case x of\n  red => 2\n  blue => 2\n"
             "p : color -> type = x => lt (cost x) 1\n")
    colors = paint + "hit : p red\n"
    task = colors + "q : color -> type = p\n%query q blue"
    source.write_text(task)
    graph = compile_proof(source, "%check hit : (q blue)")
    assert run(no, "--no-jit", "--proof-graph", source) == graph
    source.write_text(task.replace("blue => 2", "blue => 3"))
    verify(source, graph, reject=True)
    assert run(no, source).strip() == "no_answer"
    for guards in ("p X -o pin X", "pin X -o p X"):
        source.write_text(colors + "pin : color -> type\nwarm : pin red\ncold : pin blue\n"
                          f"out : color -> type\nr : {guards} -o out X\n%query all out _")
        assert sorted(run(no, source).splitlines()) == ["out blue", "out red"]

    # The inner function returns a color. Only the outer call needs
    # to produce a number, even when both use case analysis.
    nested = ("%data color : type where\n  red : color\n  blue : color\n"
              "flip : color -> color = x => case x of\n  red => blue\n  blue => red\n"
              "cost : color -> nat = x => case x of\n  red => 2\n  blue => 3\n"
              "p : color -> type = x => lt (cost (flip x)) 3\n")
    source.write_text(nested + "%query all p _")
    assert run(no, source).splitlines() == ["p blue"]
    source.write_text(nested + "%query p _")
    verify(source, run(no, "--bits", "1", "--proof-graph", source))

    # A neutral elimination still has a type. The same three proofs
    # match both spellings, even though arithmetic cannot decide either.
    stuck = (paint + "u : color\nq : color -> type = p\n"
             "direct : p u\nraw : lt (cost u) 1\nalso : q u\n")
    for goal in ("q u", "lt (cost u) 1"):
        source.write_text(stuck + f"%query {goal}")
        verify(source, f"%check decide : ({goal})", reject=True)
        assert run(no, "--bits", "00", source).endswith(" unresolved\n")
        for bits, proof in (("01", "direct"), ("10", "raw"), ("11", "also")):
            graph = compile_proof(source, f"%check {proof} : ({goal})")
            assert run(no, "--bits", bits, "--proof-graph", source) == graph
    source.write_text(stuck + "other : color -> nat = x => case x of\n"
                      "  red => 2\n  blue => 3\n%query lt (other u) 1")
    verify(source, "%check raw : (lt (other u) 1)", reject=True)
    assert run(no, "--bits", "10", source).endswith(" no_answer\n")

    # Inverting a named conclusion returns the numeral when available
    # and the checked application when its subject is opaque.
    invert = colors + "u : color\nraw : lt (cost u) 1\na : nat -> type = n => lt n 1\n"
    source.write_text(invert + "%query all a _")
    assert sorted(run(no, source).splitlines()) == ["a (cost u)", "a 0", "a 2"]
    source.write_text(paint + "hit : p X\n%query all p _")
    assert sorted(run(no, source).splitlines()) == ["p blue", "p blue", "p red", "p red"]

    # Opaque subjects and methods returning a neutral can both match.
    # An open family prevents a coverage claim for the neutral target
    # but does not obstruct inversion against a numeral.
    family = paint + "u : color\n"
    for goal in ("p _", "lt (cost _) 1"):
        source.write_text(family + f"hit : p u\n%query {goal}")
        claim = f"%check hit : ({goal.replace('_', 'u')})"
        assert run(no, "--proof-graph", source) == compile_proof(source, claim)
    source.write_text(family + "f : color -> nat = x => case x of\n"
                      "  red => cost u\n  blue => 3\nhit : p u\n"
                      "r : color -> type = x => lt (f x) 1\n%query r _")
    assert run(no, "--proof-graph", source) == compile_proof(source, "%check hit : (r red)")
    # Proof projections are not subject constructors for neutral operands.
    source.write_text(family + "pair : color & color\nhit : p u\n%query all p _")
    assert run(no, source).strip() == "unresolved"
    family += "opaque : color -> color\n"
    source.write_text(family + "hit : p u\n%query all p _")
    assert run(no, source).strip() == "unresolved"
    source.write_text(family + "hit : lt 2 1\n%query all p _")
    assert sorted(run(no, source).splitlines()) == ["p blue", "p red"]

    # A later pin can turn a compound field into a closed neutral.
    # Distinct proofs at the same answer retain their paid intervals.
    compound = ("%data color : type where\n  red : color\n  blue : color\n"
                "cost : color -> nat = x => case x of\n  red => 2\n  blue => 3\n"
                "u : color\np : color -> type = x => lt (add (cost x) 1) 4\nhit : p u\n")
    for premises, numerical, neutral in (("p X -> pin X", "decide warm", "hit other"),
                                         ("pin X -> p X", "warm decide", "other hit")):
        task = (compound + "pin : color -> type\nwarm : pin red\nother : pin u\n"
                f"q : nat -> type\nr : {premises} -> q 7\n")
        source.write_text(task + "%query all q _")
        assert run(no, source).splitlines().count("q 7") == 2
        source.write_text(task + "%query q _")
        for bits, x, args in (("00", "red", numerical), ("11", "u", neutral)):
            graph = compile_proof(source, f"%check (r {{{x}}} {args}) : (q 7)")
            assert run(no, "--bits", bits, "--proof-graph", source) == graph

    source.write_text(compound + "a : nat -> type = z => lt z 4\n%query a _")
    claim = "%check hit : (a (add (cost u) 1))"
    assert run(no, "--bits", "0", "--proof-graph", source) == compile_proof(source, claim)
    # An open arithmetic argument still admits ordinary inversion.
    source.write_text("inc : nat -> nat = n => add n 1\np : nat -> type = x => lt (add x 1) 4\n"
                      "hit : p 2\n%query all p (inc X)")
    assert sorted(run(no, source).splitlines()) == ["p (inc 0)", "p (inc 1)", "p (inc 1)"]

    # Raw comparisons have one decide arm and one arm for each active
    # constructor. A later import can supply an earlier premise.
    (root / "facts.no").write_text("bad : lt 2 1")
    (root / "calls.no").write_text("%import facts\np : nat -> type\nextra : lt 2 1 -> p 9")
    header = "%import calls\n%import facts\n%open calls\n"
    source.write_text(header + "%query p _")
    assert run(no, source).strip() == "no_answer"
    source.write_text(header + "%open facts\n%query p _")
    claim = "%check (calls::extra facts::bad) : (calls::p 9)"
    graph = compile_proof(source, claim)
    for flags in ((), ("--no-jit",), ("--bits", "1")):
        assert run(no, *flags, "--proof", source).strip() == claim
        assert run(no, *flags, "--proof-graph", source) == graph
    verify(source, claim.replace("facts::bad", "decide"), reject=True)
    # A closed child of an arithmetic result field can come from a
    # private definition. Only the named proof becomes available.
    (root / "prices.no").write_text("double : nat -> nat = n => add n n")
    (root / "bid.no").write_text("%import prices\nhit : lt (add (prices::double 2) 1) 4")
    ask = "a : nat -> type = n => lt n 4\n%query a 5"
    source.write_text("%import bid\n" + ask)
    assert run(no, source).strip() == "no_answer"
    source.write_text("%import bid\n%open bid\n" + ask)
    graph = compile_proof(source, "%check bid::hit : (a 5)")
    assert run(no, "--bits", "0", "--proof-graph", source) == graph
    verify(source, "%check decide : (a 5)", reject=True)

    # A raw comparison retains the unreduced term and the proof of
    # each premise. Requiring the same term as a number still suspends.
    neutral = ("%data color : type where\n  red : color\n  blue : color\n"
               "cost : color -> nat = x => case x of\n  red => 2\n  blue => 3\n"
               "u : color\npin : color -> type\nchosen : pin u\n")
    rule = "hit : pin X -> lt (add (cost X) 1) 4\n"
    goal = "p : color -> type = x => lt (add (cost x) 1) 4\n%query p u"
    source.write_text(neutral + rule + goal)
    graph = compile_proof(source, "%check (hit {u} chosen) : (p u)")
    assert run(no, "--no-jit", "--proof-graph", source) == graph
    check = "not (ne (add (cost X) 1) (add (cost X) 1)) -> "
    source.write_text(neutral + rule.replace("pin X -> ", "pin X -> " + check) + goal)
    assert run(no, source).strip() == "unresolved"

    # A finite decision trace is sufficient for one natural witness,
    # even when neither summand nor the comparison bound has a ceiling.
    below = """below : nat -> nat -> nat -> type
below x y bound = lt total bound
  where
    public total = add x y
%query below X Y public B
"""
    for text in (below, below.replace("public ", "")):
        source.write_text(text)
        for flags in [(), ("--no-jit",)]:
            assert run(no, *flags, source).strip() == "below 0 0 1"
            proof = run(no, *flags, "--proof", source)
            assert proof.strip() == "%check decide : (below 0 0 1)"
            assert compile_proof(source, proof) == run(no, *flags, "--proof-graph", source)
        verify(source, "%check decide : below 3 4 10")
        verify(source, "%check decide : below 3 4 7", reject=True)
        assert run(no, "--air-witness", "16", source).strip() == "$values 0 0 1 0"
        assert run(no, "--steps", "0", source).strip() == "budget_exhausted"
        run(no, "--separator", "16", "auto", source, reject=True)
        source.write_text(text.replace("%query ", "%query all "))
        assert run(no, source).strip() == "unresolved"
        assert run(no, "--bits", "-", source).strip().endswith(" unresolved")

    # A failed proposal must leave the next proof or the original
    # suspension intact. AIR also checks the result against its width.
    partial = "p : nat -> type\nbad : (0 x : nat) -> lt 100 (add x x) -> p x\n"
    source.write_text(partial + "%query p X")
    assert run(no, source).strip() == "unresolved"
    source.write_text(partial + "ok : p 7\n%query p X")
    proof = run(no, "--proof", source)
    assert proof.strip() == "%check ok : (p 7)"
    compile_proof(source, proof)
    source.write_text("%query lt 65535 X")
    run(no, "--air-witness", "16", source, reject=True)
    assert run(no, "--air-witness", "32", source).strip() == "$values 65536"

    # An opaque function still denotes a checked natural after a pin.
    source.write_text("f : nat -> nat\npin : nat -> type\ntwo : pin 2\n"
                      "hit : pin X -> lt (add (f X) 1) 4\n"
                      "a : nat -> type = x => lt x 4\n%query a _")
    graph = compile_proof(source, "%check (hit {2} two) : (a (add (f 2) 1))")
    assert run(no, "--bits", "0", "--proof-graph", source) == graph

    # ANF shares add X 1 between the premise and the conclusion.
    # The original bound remains necessary when selecting this proof.
    shared = ("pin : nat -> type\ntwo : pin 2\n"
              "hit : pin X -> lt (add X 1) 5 -> lt (add X 1) 1\n"
              "a : nat -> type = x => lt x 1\n%query a 3")
    source.write_text(shared)
    verify(source, run(no, "--proof-graph", source))
    source.write_text(shared.replace("1) 5", "1) 3"))
    assert run(no, source).strip() == "no_answer"

    # A partial callback is resolved only after entering the outer rule.
    callback = ("p : (0 f : (0 x : nat) -> type) -> type\n"
                "t : (0 f : (0 x : nat) -> type) -> f 1 -> p f\n")
    source.write_text(callback + "bad : lt 2 1\n%query p (lt 2)")
    verify(source, run(no, "--bits", "1", "--proof-graph", source))
    # An unrelated extension leaves a callback's arithmetic bound live.
    source.write_text(callback + "bad : ne 1 1\n%query all p (lt _)")
    assert run(no, source).splitlines() == ["p (lt 0)"]
    # The standard predicate's comparison premise is open to extensions.
    source.write_text("%use constraints\ndup : ne 1 1\n%query permutation 2 [1,1]")
    verify(source, run(no, "--proof-graph", source))
    assert run(no, source) == run(no, "--no-jit", source)
    # An unused color still cannot be exported as a scalar wire.
    source.write_text("color : type\np : color -> nat -> type = x n => lt n 3\n%query p _ _")
    run(no, "--air", "16", source, reject=True)
    run(no, "--separator", "16", "auto", source, reject=True)
    # Arithmetic exports cannot include extra proof arms.
    source.write_text("bad : lt 2 1\n%query lt _ 1")
    run(no, "--air", "16", source, reject=True)
    source.write_text("bad : lt 2 1\nlow : nat -> type = x => lt x 1\n%query low _")
    run(no, "--air", "16", source, reject=True)

    # Imported facts enter the shared decision only when opened. The
    # caller stays visible in both certificates, even for a paid branch.
    (root / "limits.no").write_text("low : nat -> type = x => lt x 2\nhigh : low 5")
    use = "b : nat -> type = limits::low\n%query b _"
    source.write_text("%import limits\n" + use.replace("%query", "%query all"))
    assert run(no, source).splitlines() == ["b 0", "b 1"]
    header = "%import limits\n%open limits\n"
    source.write_text(header + use)
    text = run(no, "--bits", "0", "--proof", source)
    assert text.strip() == "%check limits::high : (b 5)"
    graph = compile_proof(source, text)
    assert run(no, "--bits", "0", "--proof-graph", source) == graph
    source.write_text(header + use.replace("query b", "query low"))
    verify(source, graph, reject=True)
    # Keep the exact caller and actual constructor through alias dispatch.
    views = ("color : type\nred : color\ngate : color -> nat -> type\n"
             "take : nat -> type = gate red\none : gate red 1\ntwo : take 2\n")
    for query, branch, expected in (("take", "0", "one : (take 1)"),
                                    ("gate red", "1", "two : (gate red 2)")):
        source.write_text(views + f"%query {query} _")
        text = run(no, "--bits", branch, "--proof", source)
        assert text.strip() == f"%check {expected}"
        graph = compile_proof(source, text)
        assert graph == run(no, "--bits", branch, "--proof-graph", source)
        source.write_text(views + "%query " + ("gate red" if query == "take" else "take") + " _")
        verify(source, text, reject=True)
        verify(source, graph, reject=True)
    # A concrete operand determines the explicit index even when each
    # rule accepts every item at its own index. Keep the failed interval.
    items = """%data key : type where
  first : key
  last : key
%data item : key -> type where
  a : item first
  b : item last
"""
    for grade in ("0 ", "1 ", ""):
        direct = items + f"""pick : ({grade}k : key) -> item k -> type
left : (0 x : item first) -> pick first x
right : (0 x : item last) -> pick last x
"""
        source.write_text(direct + "%query pick _ b")
        assert run(no, source).strip() == "pick last b"
        assert run(no, "--bits", "0", source).strip() == "0 [0/2, 1/2) no_answer"
        graph = compile_proof(source, "%check (right b) : pick last b")
        assert run(no, "--bits", "1", "--proof-graph", source) == graph
        source.write_text(direct + "%query pick _ a")
        verify(source, graph, reject=True)
    agree = items + """agree : (0 k : key) -> item k -> item k -> type
intro : (0 k : key, 0 x y : item k) -> agree k x y
"""
    for inputs, answer in [("a b", "no_answer"), ("b b", "agree last b b"), ("_ b", "unresolved")]:
        source.write_text(agree + "%query agree K " + inputs)
        assert run(no, source).strip() == answer

    # Reading a public operand cannot disclose an unimported index.
    (root / "labels.no").write_text("%data label : type where\n  hidden : label\n  other : label\n")
    declarations = """%import labels
item : labels::label -> type
sample : item labels::hidden
pick : (0 k : labels::label) -> item k -> type
"""
    objects = root / "objects.no"
    objects.write_text(declarations + "intro : (0 k : labels::label, 0 x : item k) -> pick k x\n")
    private = "%import objects\n%open objects\n%query pick _ sample"
    source.write_text("%import labels\n" + private)
    graph = compile_proof(source, run(no, "--proof", source))
    source.write_text(private)
    assert run(no, source).strip() == "unresolved"
    verify(source, graph, reject=True)

    # A public spelling can be selected by the clause. Compare both
    # private indices by conversion without exporting either one.
    objects.write_text(declarations + """blocked : labels::label = labels::other
visible : labels::label = labels::hidden
wrong : {0 x : item blocked} -> pick blocked x
right : pick visible sample
""")
    assert run(no, "--bits", "0", source).strip().endswith(" no_answer")
    assert run(no, source).strip() == "objects::pick objects::visible objects::sample"
    compile_proof(source, run(no, "--proof", source))

    # Applying a function-valued case result does not move its subject.
    # No other case in the first query can register a subject for it.
    higher = """%data color : type where
  red : color
  blue : color
m : (0 x : color) -> type = x => color -> color
handlers : (color -> color) & (color -> color) = <x => blue, x => red>
test : color -> type
yes : test red
"""
    choose = "choose : color -> color -> color = x => color_case {color -> color} x handlers\n"
    delayed = "paint : color -> color -> color = x y => case x of\n  red => blue\n  blue => choose y red\n"
    indexed = """%data shade : nat -> type where
  low : shade 0
  high : shade 1
pick : (0 i : nat) -> shade i -> color -> color = i x => shade_case {color -> color} {i} x handlers
"""
    for defs, call, value in [
        ("", "color_ind m X handlers red", "blue"),
        (choose, "choose X red", "blue"),
        (choose + delayed, "paint blue X", "blue"),
        (indexed, "pick 1 X red", "high"),
    ]:
        source.write_text(higher + defs + f"%query test ({call})")
        goal = f"test ({call.replace('X', value)})"
        graph = compile_proof(source, f"%check yes : {goal}")
        assert run(no, source).strip() == run(no, "--no-jit", source).strip() == goal
        assert run(no, "--bits", "0", source).strip() == "0 [0/2, 1/2) no_answer"
        assert run(no, "--bits", "1", "--proof-graph", source) == graph
        assert run(no, "--draw", source) == run(no, "--draw", "--cold", source)

    # An opposing neutral can still be witnessed by an opaque value.
    blocked = higher.replace("yes : test red", "u : color\nyes : test (color_ind m u handlers red)")
    source.write_text(blocked + "%query test (color_ind m X handlers red)")
    assert run(no, source).strip() == "unresolved"

    # The result argument follows the checked instantiated type, even
    # when another field needs a delayed implicit alignment.
    types = higher + """fn : type = color -> color
alias : type = fn
pack : {0 i : nat} -> nat -> color
agree : (0 t : type) -> t -> color -> type
hit : agree color (pack {1} 3) red
"""
    for prefix, goal, name in [("test", "test", "yes"),
                               ("agree T (pack 3)", "agree color (pack {1} 3)", "hit")]:
        expr = "color_case {alias} X handlers red"
        source.write_text(types + f"%query {prefix} ({expr})")
        found = f"{goal} ({expr.replace('X', 'blue')})"
        graph = compile_proof(source, f"%check {name} : {found}")
        assert run(no, source).strip() == run(no, "--no-jit", source).strip() == found
        assert run(no, "--bits", "0", source).strip().endswith(" no_answer")
        assert run(no, "--bits", "1", "--proof-graph", source) == graph
        assert run(no, "--draw", source) == run(no, "--draw", "--cold", source)
        source.write_text(types + f"%query {prefix} ({expr.replace('{alias}', '{fn}')})")
        verify(source, graph, reject=True)

    # This is an application rule, independent of generated cases.
    poly = types + """keep : {0 a : type} -> a -> a = a x => x
id : fn = x => x
pairFn : type = color -> color -> color
left : pairFn = x y => x
"""
    for call in ["keep {fn} id red", "keep {alias} id red", "keep {pairFn} left red blue"]:
        source.write_text(poly + f"%query test ({call})")
        assert run(no, source).strip() == f"test ({call})"
        assert compile_proof(source, f"%check yes : test ({call})") == run(no, "--proof-graph", source)
    for bad in ["keep {color} red blue", "keep {fn} id {red}", "keep {fn} id red blue"]:
        source.write_text(poly + f"%query test ({bad})")
        run(no, source, reject=True)
        verify(source, "%check yes : test red", reject=True)

    # Returned binders belong to the particular checked application.
    # A positional query and an omitted index must both print the same
    # re-readable spine, preserving the caller's alias.
    indexed_type = """tag : nat -> nat -> type
item : tag 2 1
family : nat -> type = n => {0 i : nat}. tag n i -> color
hidden : type = family 2
pick : hidden = i x => red
"""
    returned = poly + indexed_type
    found = "test (keep {family 2} pick {1} item)"
    for call in ["keep (family 2) pick 1 item", "keep {family 2} pick {1} item",
                 "keep {family 2} pick item"]:
        source.write_text(returned + f"%query test ({call})")
        graph = compile_proof(source, f"%check yes : {found}")
        assert run(no, source).strip() == found
        assert compile_proof(source, run(no, "--proof", source)) == graph
        assert run(no, "--proof-graph", source) == graph
        source.write_text(returned + "%query " + found)
        assert run(no, source).strip() == found
        graph = compile_proof(source, f"%check yes : {found}")
        source.write_text(returned + "%query " + found.replace("{family 2}", "{hidden}"))
        verify(source, graph, reject=True)
    source.write_text(returned + "%query " + found.replace(" item)", " {item})"))
    run(no, source, reject=True)

    # The LF result matcher can supply the entire implicit tail.
    # Preserve earlier implicit slots and independently align the child.
    final = returned + """selected : type = {0 i : nat}. tag 2 i
pickIndex : selected
tail : tag 2 1 -> type
endProof : tail (pickIndex {1})
zero : tag 2 0
child : {0 i : nat}. tag 2 i -> tag 2 i = i x => x
keep2 : {0 a : type}, {0 i : nat}. tag 2 i -> a -> a = a i y x => x
unused : type = {0 i : nat}. color
constant : unused = i => red
"""
    for short, full in [
        ("keep {selected}", "keep {selected}"),
        ("keep2 {selected} zero", "keep2 {selected} {0} zero"),
        ("keep2 {selected} (child zero)", "keep2 {selected} {0} (child {0} zero)"),
    ]:
        for last in ("", " {1}"):
            query = f"tail ({short} pickIndex{last})"
            source.write_text(final + f"%query {query}")
            expected = f"tail ({full} pickIndex {{1}})"
            graph = compile_proof(source, f"%check endProof : {query}")
            assert run(no, source).strip() == expected
            assert compile_proof(source, f"%check endProof : {expected}") == graph
            assert run(no, "--proof-graph", source) == graph
            verify(source, f"%check endProof : tail ({full} pickIndex {{0}})", reject=True)
    source.write_text(final + "%query test (keep {unused} constant)")
    run(no, source, reject=True)
    verify(source, "%check yes : test (keep {unused} constant {1})", reject=True)

    # Distinct declarations can require the same written call to stop
    # at the function or consume its hidden tail. Keep both proofs.
    calls = final + """keep3 : {0 a : type}. tag 2 0 -> a -> a = a y x => x
joined : 0 t : type. t -> type
given : joined (tag 2 1) (pickIndex {1})
second : joined selected pickIndex
"""
    query = "joined T (keep3 {selected} (child zero) pickIndex)"
    applied = "joined (tag 2 1) (keep3 {selected} (child {0} zero) pickIndex {1})"
    partial = "joined selected (keep3 {selected} (child {0} zero) pickIndex)"
    source.write_text(calls + "%query " + query)
    first = compile_proof(source, f"%check given : {applied}")
    other = compile_proof(source, f"%check second : {partial}")
    assert first != other and run(no, "--proof-graph", source) == first
    source.write_text(calls + "%query all " + query)
    assert run(no, source).splitlines() == [applied, partial, "unresolved"]

    # Even a determined type may lack a first-order representation.
    # The proof cannot pick an alias to use in place of a function type.
    source.write_text(poly + """group : type -> type
box : type -> type
t : type = box (nat -> nat)
fnAlias : type = nat -> nat
selected : type = {0 a : type}. group (box a)
pickIndex : selected
tail : group t -> type
endProof : tail (pickIndex {fnAlias})
%query tail (keep {selected} pickIndex)""")
    run(no, source, reject=True)
    verify(source, "%check endProof : tail (keep {selected} pickIndex {fnAlias})", reject=True)

    # Match a complete returned telescope over closed rigid domains,
    # including an indexed sort. The clause cannot supply a missing
    # index when only the other one occurs in the result type.
    rigid = higher + """swatch : nat -> type
hex : swatch 2
indexed : color -> swatch 2 -> type
chosen : type = {0 c : color}, {0 i : swatch 2}. indexed c i
pickIndex : chosen
op : {0 a : type}. a -> a
tail : indexed red hex -> type
hit : tail (op {chosen} pickIndex {red} {hex})
%query tail (op {chosen} pickIndex)"""
    # The return type parameter can itself be explicit. Changing
    # its visibility changes the graph, even with the same hidden tail.
    previous = None
    explicit_type = rigid.replace("op : {0 a : type}.", "op : 0 a : type.").replace("op {chosen}", "op chosen")
    for original, call in [(rigid, "op {chosen}"), (explicit_type, "op chosen")]:
        source.write_text(original)
        expected = f"tail ({call} pickIndex {{red}} {{hex}})"
        graph = compile_proof(source, f"%check hit : {expected}")
        assert compile_proof(source, f"%check hit : tail ({call} pickIndex)") == graph
        assert run(no, source).strip() == expected
        assert run(no, "--proof-graph", source) == graph
        if previous is not None:
            verify(source, previous, reject=True)
        previous = graph
        verify(source, f"%check hit : {expected.replace('{red}', '{blue}')}", reject=True)
        source.write_text(original.replace("indexed c i", "indexed red i"))
        run(no, source, reject=True)
        verify(source, f"%check hit : {expected}", reject=True)

    # Both calls share the case subject. Only one returned function
    # takes a hidden index. The first paid choice fails, the next must
    # retain its own alignment, including the earlier delayed field.
    mixed = types + indexed_type + """plain : type = nat -> tag 2 1 -> color
hiddenArms : hidden & hidden = <i x => blue, i x => red>
plainArms : plain & plain = <i x => blue, i x => red>
pair : color -> color -> type
both : pair red red
joined : 0 t : type. t -> color -> color -> type
joinedYes : joined color (pack {1} 3) red red
"""
    a = "(color_case {hidden} X hiddenArms item)"
    b = "(color_case {plain} X plainArms 1 item)"
    for goal, checked, witness in [("pair", "pair", "both"),
                                   ("joined T (pack 3)", "joined color (pack {1} 3)", "joinedYes")]:
        source.write_text(mixed + f"%query {goal} {a} {b}")
        expected = f"{checked} {a} {b}".replace(" X ", " blue ").replace("hiddenArms item", "hiddenArms {1} item")
        graph = compile_proof(source, f"%check {witness} : {expected}")
        assert run(no, source).strip() == expected
        assert run(no, "--bits", "0", source).strip().endswith(" no_answer")
        assert run(no, "--bits", "1", "--proof-graph", source) == graph
        assert run(no, "--draw", source) == run(no, "--draw", "--cold", source)

    # Clause-supplied calls have the same requirement. On backtracking
    # the next clause can reuse the very same heap addresses.
    facts = mixed + """opaque : {0 a : type}. a -> a
single : plain = i x => red
fact : color -> type
"""
    a = "opaque {hidden} pick {1} item"
    b = "opaque {plain} single 1 item"
    for failed, value in [(a, b), (b, a)]:
        source.write_text(facts + f"bad : lt 3 0 -> fact ({failed})\ngood : fact ({value})\n%query fact _")
        expected = f"fact ({value})"
        graph = compile_proof(source, f"%check good : {expected}")
        assert run(no, source).strip() == expected
        assert run(no, "--proof-graph", source) == graph
        assert compile_proof(source, run(no, "--proof", source)) == graph

    # Substitute into the whole predicate tuple while retaining the
    # caller's spelling and the constructor's declaration identity.
    colors = """%data color : type where
  red : color
  blue : color
swap : color -> color = x => case x of
  red => blue
  blue => red
test : color -> type
yes : test red
alias : color -> type = x => test (swap x)
"""
    for flags in [(), ("--no-jit",)]:
        source.write_text(colors + "%query alias blue")
        text = run(no, *flags, "--proof", source)
        assert text.strip() == "%check yes : (alias blue)"
        graph = compile_proof(source, text)
        assert graph == run(no, *flags, "--proof-graph", source)
        source.write_text(colors + "%query test (swap blue)")
        verify(source, text, reject=True)
        verify(source, graph, reject=True)
        source.write_text(colors + "%query all alias _")
        assert run(no, *flags, source).splitlines() == ["alias blue"]
        source.write_text(colors + "via : alias red\n%query test blue")
        text = run(no, *flags, "--proof", source)
        assert text.strip() == "%check via : (test blue)"
        compile_proof(source, text)

    # Both spellings use the checked dependent telescope. Match the
    # hidden field and the item at its index through the reordered call.
    indexed = items + """flip : key -> key = k => case k of
  first => last
  last => first
assess : (0 k : key) -> item k -> key -> type
choice : key -> {0 k : key} -> item k -> type = v k x => assess k x (flip v)
one : assess first a last
two : choice last {last} b
"""
    for flags in [(), ("--no-jit",)]:
        source.write_text(indexed + "%query all choice _ _")
        assert run(no, *flags, source).splitlines() == ["choice first {first} a", "choice last {last} b"]
        source.write_text(indexed + "%query choice _ _")
        assert run(no, *flags, "--draw", source) == run(no, *flags, "--draw", "--cold", source)
        for bits in ("01", "10"):
            assert run(no, *flags, "--bits", bits, source).strip().endswith(" no_answer")
        for bits, proof in [("00", "one : choice first {first} a"), ("11", "two : choice last {last} b")]:
            graph = compile_proof(source, "%check " + proof)
            assert run(no, *flags, "--bits", bits, "--proof-graph", source) == graph
        source.write_text(indexed + "%query assess _ _ _")
        verify(source, graph, reject=True)
        graph = compile_proof(source, "%check two : assess last b (flip last)")
        assert run(no, *flags, "--bits", "1", "--proof-graph", source) == graph

    # A dependent input may disappear even if it occurs in a nested call.
    # Keep both cases incomplete until the caller's domain can be checked.
    prefix = items + """mark : key -> type
yes : mark last
forget : (0 k : key) -> item k -> key = k x => last
"""
    for body in ("mark k", "mark (forget k x)"):
        source.write_text(prefix + f"via : (0 k : key) -> item k -> type = k x => {body}\n%query via _ b")
        assert run(no, source).strip() == "unresolved"
        compile_proof(source, "%check yes : via last b")

    # The first clause binds Y through wrap and then contradicts the
    # repeated occurrence. The next clause needs a different binding.
    nested = colors + """wrap : color -> color
path : color -> color -> color -> type
rev : color -> color -> type = x y => path (wrap y) (swap x) y
miss : path (wrap blue) red red
hit : path (wrap red) red red
%query rev _ _
"""
    source.write_text(nested)
    for flags in [(), ("--no-jit",)]:
        assert run(no, *flags, source).strip() == "rev blue red"
        assert run(no, *flags, "--bits", "0", source).strip().endswith(" no_answer")
        text = run(no, *flags, "--proof", source)
        assert text.strip() == "%check hit : (rev blue red)"
        assert run(no, *flags, "--proof-graph", source) == compile_proof(source, text)
    # Imported names remain visible even when their clauses are inactive.
    (root / "colors.no").write_text(colors)
    query = "%query colors::alias colors::blue"
    source.write_text("%import colors\n" + query)
    assert run(no, source).strip() == "unresolved"
    source.write_text("%import colors\n%open colors\n" + query)
    assert run(no, "--proof", source).strip() == "%check colors::yes : (colors::alias colors::blue)"
    compile_proof(source, run(no, "--proof", source))

    # Matching forgets the second field, but source replay never does.
    # Both labels occur once when the field is supplied. An open query
    # can still use the written fact without claiming complete coverage.
    erased = colors + "keep : color -> color -> type = x y => test x\nvia : keep red blue\n"
    for flags in [(), ("--no-jit",)]:
        source.write_text(erased + "%query keep _ red")
        for bit, name in [("0", "yes"), ("1", "via")]:
            proof = run(no, *flags, "--bits", bit, "--proof", source)
            assert proof.strip() == f"%check {name} : (keep red red)"
            graph = compile_proof(source, proof)
            assert run(no, *flags, "--bits", bit, "--proof-graph", source) == graph
            verify(source, replace(proof, "keep red red", "keep red blue"), reject=True)
        source.write_text(erased + "%query all keep red _")
        assert run(no, *flags, source).splitlines() == ["keep red blue", "unresolved"]
        run(no, *flags, "--bits", "-", source, reject=True)
        source.write_text(erased + "wrap : color -> color\n%query all keep X (wrap X)")
        assert run(no, *flags, source).splitlines() == ["keep red (wrap red)"] * 2

    # A pin can arrive before or after the erased premise. Resolve
    # against the same projected family after the pin in either order.
    pins = "pin : color -> type\nr : pin red\nb : pin blue\nask : color -> type\n"
    pins += "copy : color -> color -> type = x y => keep x y\n"
    for calls, width in [("keep red x", 1), ("copy red x -> keep red x", 2)]:
        for flags in [(), ("--no-jit",)]:
            paths = []
            for premises in [f"pin x -> {calls}", f"{calls} -> pin x"]:
                rule = f"get : {{0 x : color}} -> {premises} -> ask x\n"
                source.write_text(erased + pins + rule + "%query all ask _")
                want = [f"ask {c}" for c in ("red", "blue") for _ in range(2**width)]
                assert run(no, *flags, source).splitlines() == want
                walk = run(no, *flags, "--draw", source)
                assert run(no, *flags, "--draw", "--cold", source) == walk
                paths.append(walk)
                source.write_text(erased + pins + rule + "%query ask _")
                for bit, answer in [("0", "red"), ("1", "blue")]:
                    opts = (*flags, "--bits", bit + "1"*width)
                    proof = run(no, *opts, "--proof", source)
                    assert proof.strip().endswith(f": (ask {answer})")
                    assert compile_proof(source, proof) == run(no, *opts, "--proof-graph", source)
            assert paths[0] == paths[1]

    # No later pin. The original written proof remains available, but
    # the decoder cannot silently ignore the still-open preimage.
    unpinned = "get : {0 x : color} -> keep red x -> ask x\n"
    source.write_text(erased + pins + unpinned + "%query all ask _")
    assert run(no, source).splitlines() == ["ask blue", "unresolved"]
    run(no, "--bits", "-", source, reject=True)

    # A legacy rule cannot erase a missing LF domain check, even if
    # an intervening LF constructor makes the erased call.
    for call in ["keep red 7", "ask 7", "copy red 7"]:
        source.write_text(erased + pins + unpinned + f"%rule untyped : {call} -> out 1\n%query out _")
        assert run(no, source).strip() == "unresolved"

    # Sealed constraints reject closed contradictions before spending bits.
    source.write_text("%use constraints\nclean : list nat -> type = allDifferent\n"
                      "%query clean [1,1]")
    assert run(no, "--bits", "-", source).strip() == "- [0/1, 1/1) no_answer"
    # Extending an auxiliary through a view disables the derived permutation fast path.
    source.write_text("%use constraints\nallow : list nat -> type = xs => allDifferent xs\n"
                      "extra : allow [1,1]\n%query permutation 2 [1,1]")
    for flags in [(), ("--no-jit",)]:
        assert run(no, *flags, source).strip() == "permutation 2 [1, 1]"
        compile_proof(source, run(no, *flags, "--proof", source))

    # Different roots reuse arena slots when each answer trial rewinds.
    # Structural sharing must be global to the file, never to an old slot.
    module = root / "base.no"
    module.write_text("p : nat -> type\none : p 1\ntwo : p 2")
    imports = "%import base\n%open base\n"
    goals = "%query p 1\n%query base::p 2\n%query p 1"
    source.write_text(imports + goals)
    direct = run(no, "--proof-graph", source)
    assert direct == compile_proof(source, run(no, "--proof", source))
    assert direct.count("\ncheck ") == 3
    run(no, "--draw-answers", "--proof-graph", source, reject=True)
    verify(source, replace(direct, "query ", "query forged "), reject=True)
    source.write_text(imports + goals + "\n%query p 3")
    run(no, "--proof-graph", source, reject=True)
    for bad in ("%query all p _", "%rule qI : q 3\n%query q 3"):
        source.write_text(imports + bad)
        run(no, "--proof-graph", source, reject=True)
        run(no, "--bits", "-", "--proof-graph", source, reject=True)

    # A decoder returns one selected claim. Preserve earlier bindings
    # and never release their prefix if the query does not complete.
    bound = imports + "%synth ident : nat -o nat\n"
    source.write_text(bound + "%query p _")
    # The opened facts supply literal operands as well as query
    # answers. Discover addresses for both identity proofs and for
    # an arithmetic sibling from the same bounded walk.
    required = {compile_proof(source, f"ident = i => {body}\n%check base::{fact} : (base::p {n})\n")
                for body, fact, n in (("i", "one", 1), ("i", "two", 2), ("add i 1", "one", 1))}
    for row in run(no, "--bit-depth", "8", source).splitlines():
        if ") ident = " not in row:
            continue
        flags = ("--range", "--bits", row.split()[0])
        graph = run(no, *flags, "--proof-graph", source)
        if graph in required:
            assert graph == compile_proof(source, run(no, *flags, "--proof", source))
            required.remove(graph)
            if not required:
                break
    assert not required
    flags = ("--draw", "--seed", "7")
    assert run(no, *flags, "--proof-graph", source) == compile_proof(
        source, run(no, *flags, "--proof", source))
    run(no, "--proof-graph", "--bits", "-", source, reject=True)
    run(no, "--steps", "1", "--draw-answers", "--proof-graph", source, reject=True)
    source.write_text(bound + "%query p 3")
    run(no, "--draw-answers", "--proof-graph", source, reject=True)

    # A direct ranked witness fixes the original computed argument.
    source.write_text("p : int -> type = x => lt -9 x & lt x 20\n%query p (sub 1 X)")
    flags = ("--draw-answers", "--seed", "13")
    assert run(no, *flags, "--proof-graph", source) == compile_proof(
        source, run(no, "--proof", *flags, source))

    # Text can infer a row alias where the directly proposed type uses
    # the unfolded list family. Each checked graph must round-trip itself.
    for name in ("list-sudoku", "layout"):
        path = examples / (name + ".no")
        graph = run(no, "--proof-graph", path)
        assert compile_proof(path, graph) == graph
    for name in ("imports", "apply", "integers"):
        path = examples / (name + ".no")
        assert run(no, "--proof-graph", path) == compile_proof(path, run(no, "--proof", path))

    # The exact witness map appears both in the challenge's source
    # fiber and under the cut. A duplicate is legal at grade zero.
    tensor = (examples / "tensor.no").read_text()
    earlier = run(no, "--proof", examples / "tensor.no")

    def transport(q, expr):
        source.write_text(tensor + f"""
at : nat -> type
%synth move : not (({q} i : nat) -> at {expr}) -o not (({q} i : nat) -> at i)
%synth law : (0 t : ({q} i : nat) -> at i, 0 i : nat, 0 n : not (at {expr})) ->
  eq void (cut t (move (counter i n))) (cut (t {expr}) n)
""")
        grade = "One" if q == 1 else "Zero"
        return earlier + f"move = reindex{grade} at (i => {expr})\nlaw = cut{grade} at (i => {expr})"

    for q, expr in [(1, "(add i 1)"), (0, "(add i i)")]:
        term = transport(q, expr)
        graph = compile_proof(source, term)
        verify(source, replace(term, expr, "i"), reject=True)
        transport(q, "(mul i 2)")
        verify(source, graph, reject=True)
    verify(source, transport(1, "(add i i)"), reject=True)

    # Both additive branches spend the same two variables. The raw
    # negative evidence checks after the product is specialized at 21.
    converted = """
%use foundation
at : nat -> type
table : type = (1 i : nat) -> at i
repack : not table -o not table = p => unpack p (x n => counter x n)
%synth folded : table -o not (at (add 20 1)) -o void & void
%synth same : (0 t : table, 0 n : not (at (add 20 1))) ->
  eq void (cut t (repack (counter (add 20 1) n))) (cut (t 21) n)
%synth openCut : table -o (1 i : nat) -> not (at (add i 1)) -o void
%synth preserve : not table -o not ((1 i : nat) -> at i)
"""
    source.write_text(converted)
    term = """
folded = t n => <cut t (counter (add 20 1) n), cut (t 21) n>
same = t n => refl void (cut (t 21) n)
openCut = t i n => cut (t (add i 1)) n
preserve = p => p
"""
    graph = compile_proof(source, term)
    verify(source, replace(term, "(t 21)", "(t 22)"), reject=True)
    verify(source, replace(term, "add i 1", "add 1 i"), reject=True)
    source.write_text(replace(converted, "not ((1 i", "not ((0 i"))
    for evidence in (term, graph):
        verify(source, evidence, reject=True)
    # Repacking reduces on a constructor. An arbitrary neutral challenge
    # still needs its own view.
    source.write_text(converted + "%synth eta : (0 p : not table) -> eq (not table) (repack p) p")
    verify(source, term + "eta = p => refl (not table) p", reject=True)

    # A decoded choice may supply a different proof of the observations.
    # Check that the selected handlers themselves run on the source digits.
    fold = (examples / "fold-algebra.no").read_text()
    source.write_text(fold.split("\nread :")[0])
    # Arithmetic siblings divide the handlers' intervals further,
    # so a complete choice can need a longer address.
    decoded = run(no, "--proof", "--bit-depth", "16", source)
    source.write_text(fold)
    compile_proof(source, decoded)
    verify(source, "install = result use => use <zero, append> decide", reject=True)
    source.write_text((examples / "fold-package.no").read_text())
    compile_proof(source, run(no, "--proof", "--bit-depth", "8", source))
    verify(source, "suspend = family index value step result run => run family value step", reject=True)
    # Carry the lambda's free variable under a later binder, with two
    # other linear variables still live when the witness is selected.
    source.write_text("a : type\nb : type\nencode : b -o a -o b\n"
                      "pred : b -> (a -o b) -> type\ndone : type\n"
                      "go : (1 f : a -o b) -> ((0 y : b) -> pred y f) -o b -o done\n"
                      "%synth capture : (1 x z : b) -> ((0 y : b) -> pred y (w => encode x w)) -o done")
    compile_proof(source, run(no, "--proof", source))
    verify(source, "capture = x z h => go (w => encode z w) h x", reject=True)

    # The checked constructor spines include the shape of each child.
    # Source positions may supply those indices or leave them to search.
    signature = (examples / "tree-zip.no").read_text().split("%synth")[0]
    left = "(branch (leaf red) (leaf blue))"
    right = "(branch (leaf blue) (leaf red))"
    pair = "(join (cell red blue) (cell blue red))"
    short = f"%query zip {left} {right} _"
    positional = short.replace("zip ", "zip (fork tip tip) ")
    full = positional.replace("branch ", "branch tip tip ")
    braced = short.replace("zip ", "zip {fork tip tip} ").replace("branch ", "branch {tip} {tip} ")
    for goal in [short, positional, full, braced, short.replace("_", pair)]:
        source.write_text(signature + goal)
        claim = run(no, "--proof", source)
        assert "zipBranch" in claim and "zipLeaf" in claim
        assert "(cell red blue)" in run(no, source)
        compile_proof(source, claim)
    source.write_text(signature + short)
    proof = run(no, "--proof", source)
    graph = compile_proof(source, proof)
    compile_proof(source, run(no, "--proof", "--bit-depth", "6", source))
    for wrong in [positional.replace("(fork tip tip)", "tip"),
                  braced.replace("{tip}", "{fork tip tip}", 1),
                  short.replace("red", "blue", 1).replace("_", pair)]:
        source.write_text(signature + wrong)
        assert run(no, source).strip() == "no_answer"
        verify(source, proof, reject=True)
        verify(source, graph, reject=True)
    source.write_text(signature + short.replace("zip ", "zip {_} "))
    verify(source, proof)
    verify(source, graph, reject=True)
    source.write_text(signature + short.replace("leaf red", "leaf {red}"))
    run(no, source, reject=True)
    # A generic rule accepts the whole path, so matching its head
    # cannot reveal the omitted indices of the nested steps.
    path = """length : type
zero : length
more : length -> length
path : length -> type
stop : path zero
step : {0 n : length} -> path n -> path (more n)
p : {0 n : length} -> path n -> type
"""
    any_path = path + "intro : {0 n : length} -> {0 x : path n} -> p x\n"
    short_path = "%query p (more zero) (step stop)"
    source.write_text(any_path + short_path)
    proof = run(no, "--proof", source)
    assert "step {zero} stop" in proof
    graph = compile_proof(source, proof)
    source.write_text(any_path + short_path.replace("(more zero)", "zero"))
    run(no, "--proof", source, reject=True)
    verify(source, proof, reject=True)
    verify(source, graph, reject=True)
    source.write_text(any_path + "%query p _ (step (step stop))")
    compile_proof(source, run(no, "--proof", source))
    # A written prior argument can also determine the hidden field
    # under a constructor, with no child argument to inspect.
    source.write_text(any_path + "here : {0 n : length} -> path (more n)\n%query p (more zero) here")
    compile_proof(source, run(no, "--proof", source))
    # A chosen clause's spelling is preserved through LF conversion.
    source.write_text(path + "alias : length = zero\nfixed : p {more zero} (step {alias} stop)\n"
                      + short_path)
    named = run(no, "--proof", source)
    assert "step {alias} stop" in named
    compile_proof(source, named)
    verify(source, replace(named, "{alias}", "{more zero}"), reject=True)
    # The inverse of a constant function is ambiguous. Two different
    # supplied solutions verify but search must choose neither one.
    source.write_text(any_path + "drop : length -> length = n => zero\n"
                      "pick : {0 n : length} -> path (drop n)\n%query p zero pick")
    assert run(no, source).strip() == "unresolved"
    run(no, "--proof", source, reject=True)
    for index in ["zero", "more zero"]:
        value = f"(pick {{{index}}})"
        verify(source, f"%check (intro {{zero}} {{{value}}}) : (p {{zero}} {value})")
    source.write_text(any_path + "live : {1 n : length} -> path n\n%query p zero live")
    assert run(no, source).strip() == "unresolved"
    source.write_text("f : {0 n : nat} -> nat -> nat\n%rule a : opaque (f 3)\n%query opaque (f 3)")
    assert run(no, source).strip() == "opaque (f 3)"
    # Here f 3 is the complete positional prefix of a function value.
    # Expanding it to f _ 3 would change the expected LF type.
    partial = "f : {0 n : nat} -> nat -> nat\np : (nat -> nat) -> type\na : p (f {3})\n"
    for arg in ("3", "{3}"):
        source.write_text(partial + f"%query p (f {arg})")
        compile_proof(source, run(no, "--proof", source))
    # A transparent name on either side of the application preserves
    # binder visibility and the first-order result expected here.
    source.write_text("box : type\nalias : type = box\n"
                      "maker : type = {0 i : nat} -> nat -> box\npack : maker\n"
                      "p : alias -> type\na : p (pack {1} 3)\n%query p (pack 3)")
    compile_proof(source, run(no, "--proof", source))
    # The very same prefix can be a value with an omitted index, or a
    # partially applied function. Propagate that distinction at each use.
    boxes = ("%use lists\nbox : type\npack : {0 i : nat} -> nat -> box\n"
             "maker : type = nat -> box\nitems : type = list box\n"
             "put : (0 a : type) -> a -> box\n")
    for domain, fact, pattern in [
        ("list box", "[pack {1} 3]", "[pack 3]"),
        ("items", "[pack {1} 3,pack {2} 4]", "[_|[pack 4]]"),
        ("list (list box)", "[[pack {1} 3]]", "[[pack 3]]"),
        ("list maker", "[pack {1}]", "[pack 1]"),
        ("box", "(put box (pack {1} 3))", "(put box (pack 3))"),
        ("(0 a : type) -> list a", "box [pack {1} 3]", "box [pack 3]"),
        ("(0 a : type) -> a", "(list box) [pack {1} 3]", "(list box) [pack 3]"),
        ("(0 a : type) -> a", "(list maker) [pack {1}]", "(list maker) [pack 1]"),
        ("{0 a : type} -> a", "{box} (pack {1} 3)", "{box} (pack 3)"),
        ("(0 a b : type) -> a -> b", "maker box (pack {1}) (pack {2} 1)", "maker box (pack 1) (pack 1)"),
    ]:
        signature = boxes + f"p : {domain} -> type\na : p {fact}\n"
        source.write_text(signature + f"%query p {pattern}")
        compile_proof(source, run(no, "--proof", source))
    # The element types of a relational map need not agree. Replay
    # with just the library's LF declarations as well as the bundle.
    relations = (examples.parent / "src/core/relations.no").read_text()
    calls = """%use relations
colour : type
red : colour
blue : colour
paint : nat -> colour -> type
first : paint 1 red
second : paint 2 blue
%query map {nat} {colour} _ paint [red,blue]
%query append {colour} [red] [blue] _
%query concat {nat} [[1],[],[2]] _"""
    source.write_text(calls)
    assert run(no, source).splitlines() == [
        "map {nat} {colour} [1, 2] paint [red, blue]",
        "append {colour} [red] [blue] [red, blue]",
        "concat {nat} [[1], [], [2]] [1, 2]"]
    claims = run(no, "--proof", source)
    graph = compile_proof(source, claims)
    source.write_text(calls.replace("%use relations", relations))
    verify(source, graph)
    source.write_text(calls.replace("[red,blue]", "[blue,red]"))
    verify(source, graph, reject=True)

    # Distinct positions can yield identical values. A proof naming
    # the third position cannot be replayed for the first position.
    palette = "%use relations\ncolour : type\nred : colour\nblue : colour\n"
    source.write_text(palette + "%query all element {colour} _ [red,blue,red] red")
    assert run(no, source).splitlines() == [
        f"element {{colour}} {i} [red, blue, red] red" for i in (1, 3)]
    source.write_text(palette + "%query element {colour} 3 [red,blue,red] _")
    graph = compile_proof(source, run(no, "--proof", source))
    source.write_text(palette + "%query element {colour} 1 [red,blue,red] _")
    verify(source, graph, reject=True)
    # A known index bounds recursion even if a later tail is open.
    source.write_text("%use relations\n%query all element {nat} 1 [5|Xs] 7\n"
                      "%query element {nat} 0 [5] _\n%query element {nat} 2 [5] _\n"
                      "%query element {nat} 1 [] _")
    assert run(no, "--steps", "256", source).splitlines() == ["no_answer"] * 4

    dispatch = (examples / "dispatch.no").read_text()
    source.write_text(dispatch)
    assert run(no, source).strip() == "dispatch 23 [3, 1, 2, 3, 1] 23"
    graph = run(no, "--proof-graph", source)
    verify(source, graph)
    source.write_text(dispatch.replace("dispatch 23", "dispatch 22"))
    assert run(no, source).strip() == "no_answer"
    verify(source, graph, reject=True)

    # The callback determines both erased types, even with no rows.
    # A supplied first argument retains its own name under conversion.
    typed = """%use relations
idx : type = nat
plus : nat -> nat -> nat -> type
plusI : (0 k x : nat) -> plus k x (add k x)
%query map [1,2,3] (plus 10) _
%query map {idx} [] (plus 10) _"""
    source.write_text(typed)
    assert run(no, source).splitlines() == [
        "map {nat} {nat} [1, 2, 3] (plus 10) [11, 12, 13]",
        "map {idx} {nat} [] (plus 10) []"]
    verify(source, run(no, "--proof-graph", source))
    source.write_text(typed.replace("{idx}", "{int}"))
    run(no, "--proof-graph", source, reject=True)
    source.write_text(calls.replace("map {nat} {colour}", "map"))
    compile_proof(source, claims)
    source.write_text("%use relations\n%query append [1] [2] _")
    assert run(no, source).strip() == "unresolved"

    # A nested function type can determine a repeated parameter only
    # when both occurrences and the intervening grade agree.
    nested = """higher : (nat -> nat) -> type
task : {0 a : type} -> (0 f : (a -> a) -> type) -> type
done : task {A} F
%query task higher"""
    source.write_text(nested)
    assert run(no, source).strip() == "task {nat} higher"
    compile_proof(source, run(no, "--proof", source))
    for wrong in ("nat -> int", "nat -o nat"):
        source.write_text(nested.replace("nat -> nat", wrong))
        run(no, "--proof-graph", source, reject=True)

    # A visible alias may name a private type. Inference cannot expose
    # the underlying name when only the private spelling is available.
    (root / "hidden.no").write_text("secret : type")
    (root / "calls.no").write_text("%import hidden\nkey : type = hidden::secret\n"
                                "named : key -> type\nraw : hidden::secret -> type")
    private = "%import calls\n%use relations\n%query each [] calls::"
    source.write_text(private + "named")
    assert run(no, source).strip() == "each {calls::key} [] calls::named"
    verify(source, run(no, "--proof-graph", source))
    source.write_text(private + "raw")
    assert run(no, source).strip() == "unresolved"
    run(no, "--proof-graph", source, reject=True)

    # Imported premises retain their declaration identities across
    # different library opening orders. No prelude rule can prove them.
    (root / "shifts.no").write_text("""%use relations
plus : nat -> nat -> nat -> type
addTo : (0 k x : nat) -> plus k x (add k x)
shift : list nat -> list nat -> type
go : map Xs (plus 2) Ys -o shift Xs Ys""")
    header = "%import shifts\n%open shifts\n"
    uses = "%use relations\n%use constraints\n"
    tasks = "%query shift [3,4] _\n%query each {list nat} [[1,_,3]] (permutation 3)"
    source.write_text(header + uses + "%query map [1,2,3] (plus 10) _")
    assert run(no, source).strip() == "map {nat} {nat} [1, 2, 3] (shifts::plus 10) [11, 12, 13]"
    imported = compile_proof(source, run(no, "--proof", source))
    source.write_text(header + "%use constraints\n%use relations\n%query map [1,2,3] (plus 10) _")
    verify(source, imported)
    source.write_text("%import shifts\n" + uses + "%query map [1,2,3] (plus 10) _")
    verify(source, imported, reject=True)
    source.write_text(header + uses + tasks.replace("each {list nat}", "each"))
    verify(source, run(no, "--proof-graph", source))
    source.write_text(header + uses + tasks)
    graph = run(no, "--proof-graph", source)
    verify(source, graph)
    source.write_text(header + "%use constraints\n%use relations\n%use relations\n" + tasks)
    verify(source, graph)
    source.write_text(header + "%use lists\nmap : type\nlocal : map\n%query map")
    assert run(no, "--proof", source).strip() == "%check local : map"

    # A rotating roster. The callback fixes the parameter of each
    # to a list type. Reconstruct its nested lists directly within
    # the LF budget, and verify independently against the public pins.
    shifts = list(range(1, 13))
    rota = [shifts[i:] + shifts[:i] for i in range(len(shifts))]
    pins = [row[:-1] + [None] for row in rota]
    task = """%use relations
%use constraints
row = list nat
roster : list row -> type
schedule : each Rows (permutation 12) -o roster Rows
%query roster """ + str(pins).replace("None", "_")
    source.write_text(task)
    assert run(no, source).strip() == f"roster {rota}"
    graph = run(no, "--proof-graph", source)
    verify(source, graph)
    source.write_text(task.replace("[1, 2,", "[2, 2,", 1))
    verify(source, graph, reject=True)

    # A case can expose a polynomial only after a later premise pins
    # its subject. The first branch has no natural preimage.
    branch = """%data side : type where
  left : side
  right : side
pin : side -> type
first : pin left
next : pin right
"""
    wide = 2**180 + 7
    calc = branch + f"""calc : side -> nat -> nat = s y => case s of
  left => add y (mul {wide} 2)
  right => mul y 2
test : nat -> type
yes : test 9
ask : nat -> type
"""
    for flags in [(), ("--no-jit",)]:
        for premise in ("test (add (calc S X) 1) -> pin S", "pin S -> test (add (calc S X) 1)",
                        "test (add (calc right X) 1)"):
            source.write_text(calc + f"join : {premise} -> ask X\n%query ask X")
            assert run(no, *flags, source).strip() == "ask 4"
            compile_proof(source, run(no, *flags, "--proof", source))
    source.write_text(calc.replace("test 9", f"test {2*wide+5}") +
                      "join : test (calc left X) -> ask X\n%query ask X")
    assert run(no, source).strip() == "ask 5"
    compile_proof(source, run(no, "--proof", source))
    verify(source, "%check (join {4} yes) : ask 4", reject=True)

    signed = branch + """calc : side -> int -> int = s y => case s of
  left => int_mul y y
  right => sub 2 y
test : int -> type
yes : test 9
ask : int -> type
"""
    for side, answers in (("left", {"ask (-3)", "ask 3"}), ("right", {"ask (-7)"})):
        goal = signed + f"join : test (calc {side} X) -> ask X\n"
        source.write_text(goal + "%query all ask X")
        assert set(run(no, source).splitlines()) == answers
        source.write_text(goal + "%query ask X")
        compile_proof(source, run(no, "--proof", source))

    # Ordinary equality still admits a checked neutral at numeric type.
    source.write_text(branch + """pick : side -> nat -> nat = s y => case s of
  left => y
  right => add y 2
unknown : nat
test : nat -> type
found : test unknown
%query test (pick left X)
""")
    assert run(no, source).strip() == "test (pick left unknown)"
    compile_proof(source, run(no, "--proof", source))

    # Import an argument computed in the search pool and return a new
    # wide field from the LF trial. Each sibling needs its own number.
    wide = 2**283 + 29
    scaling = f"""%data ticket : type where
  card : nat -> ticket
seed : nat = {wide}
scale : ticket -> ticket = x => case x of
  card n => card (mul n 3)
gate : ticket -> ticket -> nat -> type
left : gate (card (add seed 1)) (card Y) Y
right : gate (card (add seed 2)) (card Y) Y
"""
    pool_query = "gate X (scale X) _"
    source.write_text(scaling + "%query all " + pool_query)
    assert run(no, source).splitlines() == [
        f"gate (card {n}) (scale (card {n})) {3*n}" for n in (wide+1, wide+2)]
    source.write_text(scaling + "%query " + pool_query)
    for bit in ("0", "1"):
        claim = run(no, "--bits", bit, "--proof", source)
        compile_proof(source, claim)
        verify(source, run(no, "--bits", bit, "--proof-graph", source))
    source.write_text(scaling.replace("mul n 3", "mul n 4") + "%query " + pool_query)
    verify(source, claim, reject=True)

    # A shared numeric slot is widened only at its integer use.
    source.write_text("""%use relations
twice : list nat -> list int -> type
pair : (0 x : nat) ->
  append {nat} [] [x] [x] -o append {int} [] [of_nat x] [of_nat x] -o
  twice [x] [of_nat x]
%query twice [7] [7]""")
    verify(source, run(no, "--proof-graph", source))
    source.write_text("%use relations\ncolour : type\nred : colour\n"
                      "%query append {nat} [] [red] _")
    run(no, "--proof-graph", source, reject=True)

    # Checked global constraints replay as ordinary constructor proofs.
    # The same evidence works with the declarations written out directly.
    assignment = (examples / "assignment.no").read_text()
    source.write_text(assignment)
    proposed = run(no, "--proof", source)
    graph = compile_proof(source, proposed)
    library = (examples.parent / "src/core/constraints.no").read_text()
    source.write_text(assignment.replace("%use constraints", library))
    verify(source, graph)

    # Check both views of a capacity proof with a repeated date and a
    # large date outside the interval of the remaining choice.
    booking = f"""%use constraints
date : nat -> type
book : inDomain 0 1 [D] -o atMost 2 [0,D,0,{2**160}] -o date D
%query date _"""
    source.write_text(booking)
    assert run(no, source).strip() == "date 1"
    compile_proof(source, run(no, "--proof", source))
    graph = run(no, "--proof-graph", source)
    verify(source, graph)
    source.write_text(booking.replace("%use constraints", library))
    verify(source, graph)
    source.write_text(booking.replace("atMost 2", "atMost 1"))
    verify(source, graph, reject=True)

    # Three overlapping triples have more than one valid assignment.
    # Single-answer search and both evidence views must agree, even
    # though replay unfolds every premise of the checked permutation.
    source.write_text("""%use constraints
roster : list nat -> type
seats : permutation 3 [A,B,C] -o permutation 3 [B,C,D] -o
  permutation 3 [D,E,F] -o roster [A,B,C,D,E,F]
%query roster _""")
    board = run(no, source).strip()
    assert run(no, "--witness", source).splitlines()[0] == board
    proposed = run(no, "--proof", source)
    assert proposed.rstrip().endswith(f" : ({board})")
    compile_proof(source, proposed)

    # Reopening the library must not duplicate its clauses. A known
    # cardinality can also construct the rest of a partial list.
    source.write_text("%use lists\n%use constraints\n%use constraints\n"
                      "%query all permutation 3 [2|Xs]")
    assert sorted(run(no, source).splitlines()) == [
        "permutation 3 [2, 1, 3]", "permutation 3 [2, 3, 1]"]
    source.write_text("%use constraints\n%query permutation 3 [2|Xs]")
    compile_proof(source, run(no, "--proof", source))

    # Open both modules. The second adds a proof to a helper family.
    # Discarding its constructor would change the answer.
    (root / "tasks.no").write_text("""%use constraints
tasks : list nat -> type
place : permutation 2 Xs -o tasks Xs""")
    extra = root / "extra.no"
    extra.write_text("%use constraints\nallow : apart 2 [2]")
    source.write_text("%import tasks\n%import extra\n%open tasks\n%open extra\n"
                      "%use constraints\n%query tasks [2,2]")
    extended = compile_proof(source, run(no, "--proof", source))
    # A private import cannot extend an unrelated, same-named family.
    source.write_text("%import extra\n%open extra\n%use lists\n"
                      "apart : nat -> list nat -> type\nother : apart 1 [1]\n"
                      "%query all apart 2 [2]")
    assert run(no, source).strip() == "no_answer"
    source.write_text("%import tasks\n%import extra\n%open tasks\n%open extra\n"
                      "%use constraints\n%query tasks [2,2]")
    extra.write_text("%use constraints\nallow : apart 1 [1]")
    verify(source, extended, reject=True)

    # In a bracket literal each number must infer the element type.
    # The same natural can occur at both types in a single answer.
    signed = "%use lists\np : list int -> type\nz : p [-0]\n%query p _"
    source.write_text(signed)
    displayed = run(no, source).strip()
    compile_proof(source, f"%check z : {displayed}")
    compile_proof(source, run(no, "--proof", source))
    compile_proof(source, "%check z : p (cons {int} 0 (nil {int}))")
    verify(source, "%check z : p [0]", reject=True)
    source.write_text("%use lists\np : list int -> list nat -> type\n"
                      "use : (0 n : nat) -> p [(of_nat n)] [n]\n%query p _ [3]")
    displayed = run(no, source).strip()
    compile_proof(source, f"%check (use 3) : {displayed}")
    compile_proof(source, run(no, "--proof", source))
    # A rigid index can require a widening at an earlier argument.
    # Compare the entire elaborated term, including dictionary order.
    tags = ("tag : type -> type\nn : nat\ni : tag int\nj : tag nat\n"
            "give : nat -> tag int\n")
    take = "take : {0 a : type} -> a -o tag a -o nat\n"
    source.write_text(tags + take + "%synth result : nat")
    for arg in ("i", "(give 2)"):
        graph = compile_proof(source, f"result = take n {arg}")
        assert graph == compile_proof(source, f"result = take {{int}} (of_nat n) {arg}")
    verify(source, "result = take {nat} n i", reject=True)
    verify(source, "result = take (-0) j", reject=True)
    source.write_text(tags + take + "%synth result : nat -o tag int -o nat")
    assert compile_proof(source, "result = x y => take x y") == compile_proof(
        source, "result = x y => take {int} (of_nat x) y")
    source.write_text("%use lists\n" + tags + take.replace("-> a -o", "-> list a -o")
                      + "%synth result : nat")
    assert compile_proof(source, "result = take [n] i") == compile_proof(
        source, "result = take {int} [(of_nat n)] i")

    # One signed index reaches every element, including a tail read
    # after earlier elements have solved the shared list type.
    nested = take.replace("-> a -o", "-> list (list a) -o")
    source.write_text("%use lists\n" + tags + nested + "%synth result : nat")
    assert compile_proof(source, "result = let y = i in take [[],[n,n],[n]] y") == compile_proof(
        source, "result = take {int} [[],[(of_nat n),(of_nat n)],[(of_nat n)]] i")
    assert compile_proof(source, "result = take {int} [[n],[n]] i") == compile_proof(
        source, "result = take {int} [[(of_nat n)],[(of_nat n)]] i")
    verify(source, "result = take [[(-0)]] j", reject=True)
    verify(source, "result = take {nat} [[n]] i", reject=True)

    box = ("box : type -> type\nput : {0 a : type} -> a -o box a\n"
           "id : {0 a : type} -> a -o a\n")
    producers = ("mark : (0 a : type) -> tag a\n"
                 "stamp : {0 a : type} -> a -o tag int\n")
    boxed = take.replace("-> a -o", "-> box (box a) -o")
    source.write_text(tags + box + producers + boxed + "%synth result : nat")
    for tag in ("(mark int)", "(stamp n)", "(stamp {nat} n)"):
        assert compile_proof(source, f"result = take (put (put (id n))) {tag}") == compile_proof(
            source, "result = take {int} (put {box int} (put {int} (of_nat (id {nat} n)))) " + tag)
    # Writing the carrier explicitly retains its occurrences. Only
    # the result of the opaque id is widened, even beneath two boxes.
    source.write_text(tags + box + boxed + "s : type = int\nbs : type = box s\n"
                      "fixed : {0 a : type} -> box int -o tag a -o nat\n%synth result : nat")
    for prefix in ("take {s} (put", "take (put {box s}", "take (put {bs}"):
        ty = "bs" if prefix.endswith("{bs}") else "box s"
        assert compile_proof(source, f"result = {prefix} (put (id n))) i") == compile_proof(
            source, f"result = take {{s}} (put {{{ty}}} (put {{s}} (of_nat (id {{nat}} n)))) i")
    verify(source, "result = fixed {int} (put n) i", reject=True)
    verify(source, "result = take {int} (put (put {nat} n)) i", reject=True)

    # An inner synonym can expose a whole rigid subtree. Keep the
    # original carrier, and preserve a name returned by computation.
    source.write_text(tags + box + "s : type = int\nbs : type = box s\n"
                      "same : type -> type = a => a\nduo : type -> type -> type\n"
                      "dup : {0 a : type} -> a -o duo a a\n"
                      "twice : {0 a : type} -> a -o box (box a)\n"
                      "take : {0 a : type} -> a -o nat\n%synth result : nat")
    for carrier in ("box bs", "box (box (same s))"):
        call = f"result = take {{{carrier}}}"
        assert compile_proof(source, call + " (put (put n))") == compile_proof(
            source, call + " (put {box s} (put {s} (of_nat n)))")
    assert compile_proof(source, "result = take {box bs} (twice n)") == compile_proof(
        source, "result = take {box bs} (twice {s} (of_nat n))")
    verify(source, "result = take {box bs} (put (put {nat} n))", reject=True)
    # A recovered path cannot displace the previous spelling at
    # another occurrence of the same index.
    for indices in ("bs (box int)", "(box int) bs"):
        call = f"result = take {{duo {indices}}}"
        assert compile_proof(source, call + " (dup (put n))") == compile_proof(
            source, call + " (dup {box int} (put {int} (of_nat n)))")

    assert compile_proof(source, "result = let f = take {duo bs (box int)} in f (dup (put n))") == (
        compile_proof(source, "result = take {duo bs (box int)} (dup (put n))"))

    # A stored partial retains the supplied carrier. The same annotation
    # on an unrelated function gives no hint.
    source.write_text(tags + box + "s : type = int\nbs : type = box s\ndeep : type = box bs\n"
                      "take : {0 a : type} -> a -o nat\nfixed : deep -o nat\n"
                      "make : {0 a : type} -> a -o tag (box a) -o box a\nev : tag bs\n"
                      "%synth result : nat")
    for carrier in ("box (box s)", "deep"):
        call = f"take {{{carrier}}}"
        actual = f"result = let f : {carrier} -o nat = {call} in f (put (put n))"
        assert compile_proof(source, actual) == compile_proof(
            source, f"result = {call} (put {{box s}} (put {{s}} (of_nat n)))")
    verify(source, "result = let f : deep -o nat = fixed in f (put (put n))", reject=True)
    # A later sibling already supplies s through bs. Preserve that spelling.
    actual = "result = let f = take {box int} in f (make n ev)"
    assert compile_proof(source, actual) == compile_proof(
        source, "result = take {box int} (make {s} (of_nat n) ev)")

    source.write_text(tags + box + boxed.replace("tag a -o", "{0 w : tag a} ->")
                      + "%synth result : nat")
    assert compile_proof(source, "result = take (put (put n)) {i}") == compile_proof(
        source, "result = take {int} (put {box int} (put {int} (of_nat n))) {i}")
    verify(source, "result = take (put (put n))", reject=True)

    # Marked carriers straddle a non-type operand. A later family
    # exposes the fields in reverse order, reusing the first index.
    source.write_text(tags + box + "s : type = int\n"
                      "use : {0 a : type} -> (0 gap : nat) -> (0 b : type) -> "
                      "(0 f : type -> type) -> f b -o f a -o f b -o nat\n%synth result : nat")
    for b, leaf in (("nat", "n"), ("int", "(of_nat n)")):
        call = f"result = use {{s}} 0 {b} box"
        branch = f"(put {{{b}}} {leaf})"
        assert compile_proof(source, call + " (put n) (put (id n)) (put n)") == compile_proof(
            source, f"{call} {branch} (put {{s}} (of_nat (id {{nat}} n))) {branch}")
    verify(source, "result = use {s} 0 nat box (put n) (put n) (put (-0))", reject=True)

    # The preceding family argument can expose a rigid field head.
    source.write_text(tags + box +
                      "use : {0 a b : type} -> b -o (0 f : type -> type) -> f a -o tag a -o nat\n"
                      "%synth result : nat")
    assert compile_proof(source, "result = use n box (put n) i") == compile_proof(
        source, "result = use {int} {nat} n box (put {int} (of_nat n)) i")

    # A checked family prefix fixes positions, including inserted ones.
    # Only the remaining dependent argument inherits the signed name.
    source.write_text(tags + box + "s : type = int\nduo : type -> type -> type\n"
                      "join : {0 a b : type} -> a -o b -o duo a b\n"
                      "take : {0 a : type} -> (0 f : type -> type) -> f a -o nat\n"
                      "indexed : {0 u : type} -> tag u -> type -> type\n"
                      "pack : {0 t : type} -> t -o indexed {nat} j t\n"
                      "%synth result : nat")
    call = "take {s} (duo nat)"
    expected = compile_proof(source, f"result = {call} (join {{nat}} {{s}} n (of_nat (id {{nat}} n)))")
    for head in (call, f"let f = {call} in f"):
        assert compile_proof(source, f"result = {head} (join n (id n))") == expected
    verify(source, "result = take {s} (duo int) (join n n)", reject=True)
    assert compile_proof(source, "result = take {s} (indexed j) (pack n)") == compile_proof(
        source, "result = take {s} (indexed {nat} j) (pack {s} (of_nat n))")
    verify(source, "result = take {s} (indexed i) (pack n)", reject=True)

    # The first rigid occurrence still supplies the alias. Conversely,
    # an unconstrained first occurrence must not hide a later hint.
    duo = tags + box + "duo : type -> type -> type\n"
    source.write_text(duo + "s : type = int\nsi : tag s\n"
                      "dup : {0 a : type} -> a -o duo (box a) (box a)\n"
                      "use : {0 a b c : type} -> c -o (0 f : type -> type) -> "
                      "duo (f a) (box b) -o tag a -o tag b -o nat\n%synth result : nat")
    for order, t in (("si i", "s"), ("i si", "int")):
        assert compile_proof(source, f"result = use n box (dup n) {order}") == compile_proof(
            source, f"result = use {{{t}}} {{{t}}} {{nat}} n box (dup {{{t}}} (of_nat n)) {order}")
    source.write_text(duo + "dup : {0 a : type} -> a -o duo a a\n"
                      "use : {0 a b : type} -> duo (box a) (box b) -o tag b -o nat\n"
                      "%synth result : nat")
    assert compile_proof(source, "result = use (dup (put n)) i") == compile_proof(
        source, "result = use {int} {int} (dup {box int} (put {int} (of_nat n))) i")

    # Different occurrences of t can constrain different coordinates.
    for first, second in (("a", "d"), ("c", "b")):
        source.write_text(duo + "dup : {0 t : type} -> t -o duo t t\n"
                          "join : {0 p q : type} -> p -o q -o duo p q\n"
                          "use : {0 a b c d : type} -> duo (duo a b) (duo c d) -o "
                          f"tag {first} -o tag {second} -o nat\n%synth result : nat")
        for tag, ty, y in (("i", "int", "(of_nat n)"), ("j", "nat", "n")):
            assert compile_proof(source, f"result = use (dup (join n n)) i {tag}") == compile_proof(
                source, f"result = use {{int}} {{{ty}}} {{int}} {{{ty}}} "
                f"(dup {{duo int {ty}}} (join {{int}} {{{ty}}} (of_nat n) {y})) i {tag}")

    # The directly declared alias keeps its spelling even when a
    # computed index supplies an equivalent type earlier.
    source.write_text(tags + producers + "s : type = int\nsi : tag s\n"
                      "accept : {0 a : type} -> a -o tag a -o tag a -o nat\n%synth result : nat")
    for earlier in ("(mark int)", "(stamp n)"):
        assert compile_proof(source, f"result = accept n {earlier} si") == compile_proof(
            source, f"result = accept {{s}} (of_nat n) {earlier} si")

    required = take.replace("{0 a : type} ->", "{0 a : type}, [get a].")
    getter = "%class get a where\n  value : a -> nat\n"
    for instance in ("", "%instance get int where\n  value x = 0\n"):
        source.write_text(tags + getter + instance + required + "%synth result : nat")
        if instance:
            assert compile_proof(source, "result = take n i") == compile_proof(
                source, "result = take {int} (of_nat n) i")
        else:
            verify(source, "result = take n i", reject=True)

    # A result can widen independently. Moving this cast under an
    # opaque function would change the checked proposition.
    source.write_text("n : nat\nid : {0 a : type} -> a -> a\np : int -> type\n"
                      "ok : p (of_nat (id {nat} n))\n%synth result : p (id n)")
    compile_proof(source, "result = ok")

    # The checked int domain introduces one widening around a natural
    # application. Its declaration and its original argument still matter.
    ops = "small : type = nat\nalias : small -> small = x => 1\nother : small -> small = x => 1"
    for module in ("first", "second"):
        (root / (module + ".no")).write_text(ops)
    prefix = "%import first\n%import second\npair : nat -> int -> type\nyes : pair 2 1\n"
    supplied = prefix + "%query pair X (first::alias X)"
    source.write_text(supplied)
    claim = "%check yes : pair 2 (first::alias 2)"
    graph = compile_proof(source, claim)
    assert graph == compile_proof(source, "%check yes : pair 2 (of_nat (first::alias 2))")
    assert graph == run(no, "--proof-graph", source)
    assert graph == compile_proof(source, run(no, "--proof", source))
    query = next(line for line in graph.splitlines() if line.startswith("query "))
    for term in ("first::alias 3", "first::other 2", "second::alias 2", "int_add 0 1", "of_nat 1"):
        # Each control is a valid proof with a different source pattern.
        # Restore the requested query line to test the actual term match.
        bad = f"%check yes : pair 2 ({term})"
        source.write_text(prefix + "%query pair _ _")
        other = compile_proof(source, bad)
        source.write_text(supplied)
        verify(source, bad, reject=True)
        verify(source, replace(other, "query (pair %0 %1)", query), reject=True)
    source.write_text(prefix + "%query pair X (of_nat (first::alias X))")
    compile_proof(source, claim)
    verify(source, "%check yes : pair 2 (of_nat 1)", reject=True)
    source.write_text("pair : nat -> int -> type\nyes : pair 1 1\n%query pair X X")
    verify(source, "%check yes : pair 1 (of_nat 1)", reject=True)

    # The term alone need not determine the type of an LF variable.
    # Start with two independent arguments, then change only the query
    # in each graph to demand the same binding at both occurrences.
    for signature, fields, pattern in [
        ("p : (lt 0 1) -> (ne 0 1) -> type", "decide decide", "X X"),
        ("p : (lt 0 1) -> (ne 0 1) -> type\na : lt 0 1 = decide\nb : ne 0 1 = decide",
         "a b", "X X"),
        ("p : (nat -> nat) -> (nat -o nat) -> type", "(x => x) (x => x)", "X X"),
        ("p : {0 t : type} -> t -> (ne 0 1) -> type", "{lt 0 1} decide decide", "X X"),
        ("p : nat -> nat -> type\nf : (lt 0 1) -> nat\ng : (ne 0 1) -> nat",
         "(f decide) (g decide)", "(f X) (g X)"),
        ("%use lists\np : list (lt 0 1) -> list (ne 0 1) -> type",
         "[decide] [decide]", "[X] [X]"),
    ]:
        statement = f"{signature}\nfact : p {fields}\n%query p {pattern}"
        claim = f"%check fact : p {fields}"
        source.write_text(statement.replace("X", "_"))
        graph = compile_proof(source, claim)
        source.write_text(statement)
        verify(source, claim, reject=True)
        verify(source, replace(graph, "%1", "%0"), reject=True)

    # Compare domains after substituting the earlier arguments. Both the
    # transparent type alias and the arithmetic index use LF conversion.
    indexed = ("below : nat -> type = x => lt x 3\n"
               "p : (0 x : nat, 0 y : nat) -> below x -> lt y 3 -> type\n")
    for second in ("1", "2"):
        goal = f"p (add 0 1) {second} decide decide"
        source.write_text(indexed + f"fact : {goal}\n%query p _ _ X X")
        if second == "1":
            compile_proof(source, f"%check fact : {goal}")
        else:
            verify(source, f"%check fact : {goal}", reject=True)

    # A cast of an opaque natural must retain the selected atom.
    source.write_text("%use lists\nn : nat\nm : nat\np : list int -> type\n"
                      "item : p [(of_nat n)]\n%query p _")
    atom = run(no, "--proof", source)
    compile_proof(source, atom)
    verify(source, "%check item : p [(of_nat m)]", reject=True)
    # Empty rows inherit their type from the surrounding application.
    # Check both the returned list and the earlier type argument.
    many = "%use lists\nmany : type -> type = a => list a\n"
    source.write_text(many + "p : (0 a : type) -> a -> type\n"
                      f"item : p (many (many int)) [[],[(int_add {2**270} 0)],[]]\n%query p _ _")
    assert str(2**270) in run(no, source)
    compile_proof(source, run(no, "--proof", source))
    source.write_text(many + "n : type = nat\ni : type = int\n"
                      "p : {0 a : type} -> many (many a) -> type\n"
                      "zero : p {n} [[0]]\ngood : p {i} [[-0]]\n%query p [[(X+1)]]")
    computed = run(no, "--proof", source)
    assert "good" in computed
    compile_proof(source, computed)
    verify(source, replace(computed, "%inputs -1", "%inputs 0"), reject=True)
    # A written constructor selects its own element type even when the
    # surrounding family leaves that type open. Brackets can infer either.
    signatures = many + ("p : {0 a : type} -> many a -> type\n"
                         "signed : p {int} [-0]\nnatural : p {nat} [0]\n"
                         "other : {0 a : type} -> a -o list a -o list a\n")
    direct = "%query p (cons {nat} 0 nil)"
    source.write_text(signatures + direct)
    chosen = run(no, "--proof", source)
    compile_proof(source, chosen)
    verify(source, "%check signed : p {int} [-0]", reject=True)
    source.write_text(signatures + "%query p (cons {nat} 0 (nil {int}))")
    run(no, source, reject=True)
    source.write_text(signatures + "%query p (other {nat} 0 nil)")
    assert run(no, source).strip() == "no_answer"
    # No constructor in the clause head can fill either omitted type.
    # The application's expected result determines both of them.
    any_list = many + "p : many int -> type\naccept : (0 xs : many int) -> p xs\n"
    source.write_text(any_list + "%query p (cons 0 nil)")
    term = run(no, "--proof", source)
    graph = compile_proof(source, term)
    source.write_text(any_list + "%query p (cons {nat} 0 (nil {nat}))")
    run(no, source, reject=True)
    verify(source, term, reject=True)
    verify(source, graph, reject=True)
    # A prior parameter also fixes the domain of a nested application.
    source.write_text("box : type -> type\npack : {0 t : type} -> t -> box t\n"
                      "p : (0 t : type) -> box t -> type\n"
                      "accept : (0 t : type, 0 x : box t) -> p t x\n"
                      "%query p (box int) (pack (pack 0))")
    compile_proof(source, run(no, "--proof", source))
    # Either sort gives an independent LF proof. Do not guess a sort,
    # including when another clause has a fully determined answer.
    open_list = many + ("p : {0 t : type} -> many t -> type\n"
                        "accept : (0 t : type, 0 xs : many t) -> p {t} xs\n")
    source.write_text(open_list + "%query p (cons 0 nil)")
    assert run(no, source).strip() == "unresolved"
    for ty in ("nat", "int"):
        xs = f"(cons {{{ty}}} 0 (nil {{{ty}}}))"
        compile_proof(source, f"%check (accept {ty} {xs}) : p {{{ty}}} {xs}")
    source.write_text(open_list + "known : p {int} [-0]\n%query all p (cons 0 nil)")
    answers = run(no, source).splitlines()
    assert len(answers) == 2 and answers.count("unresolved") == 1
    # Multi-query projection cannot change either result or count.
    bracket = "%query all p [0]"
    source.write_text(signatures + bracket)
    both = run(no, source)
    assert len(both.splitlines()) == 2
    source.write_text(signatures + direct)
    single = run(no, source)
    for queries, expected in [(bracket + "\n" + direct, both + single), (direct + "\n" + bracket, single + both)]:
        source.write_text(signatures + queries)
        assert run(no, source) == expected
    for ty in ("int", "nat"):
        source.write_text(signatures + f"%query p {{{ty}}} [0]")
        compile_proof(source, run(no, "--proof", source))
    # An inferred parameter can stand for the whole list. The natural
    # branch must not capture a signed zero or a negative hidden input.
    whole = many + ("p : {0 a : type} -> a -> type\nnatural : p {many nat} [0]\n"
                    "signed : p {many int} [-0]\n")
    for value in ("-0", "(X+1)"):
        source.write_text(whole + f"%query p [{value}]")
        compile_proof(source, run(no, "--proof", source))
        verify(source, "%check natural : p {many nat} [0]", reject=True)
    # Nested names use the same one-way widening rule as direct indices.
    source.write_text(whole + "item : int = sub 5 5\n%query p [item]")
    compile_proof(source, run(no, "--proof", source))
    verify(source, "%check natural : p {many nat} [0]", reject=True)
    source.write_text(whole + "item : nat = 0\n%query all p [item]")
    assert len(run(no, source).splitlines()) == 2
    # The type aliases convert for matching. Flattening this tail would
    # lose the explicit caller argument when the proof is read back.
    source.write_text(many + "n : type = nat\np : many (many nat) -> type\nz : p [[0], [1]]\n"
                      "%query p [[0] | cons {many n} [1] (nil {list nat})]")
    compile_proof(source, run(no, "--proof", source))
    verify(source, "%check z : p [[0], [1]]", reject=True)
    source.write_text(many + "p : many (many int) -> type\nz : p [[-0]]\n"
                      "%query p (cons (cons (X+1) nil) nil)")
    computed = run(no, "--proof", source)
    compile_proof(source, computed)
    verify(source, replace(computed, "%inputs -1", "%inputs 0"), reject=True)
    # The list occurs in the proof spine as well as in the result.
    source.write_text("%use lists\nrow : list int -> type\nrows : list (list int) -> type\n"
                      "lift : (0 xs : list int) -> row xs -> rows [xs]\n"
                      "r : row [-0]\n%query rows _")
    compile_proof(source, run(no, "--proof", source))
    # A family argument's own domain can depend on an earlier argument.
    source.write_text(boxes + "f : nat -> type = n => box\n"
                      "p : (0 a : type, 0 g : a -> type, 0 x : a) -> g x -> type\n"
                      "ok : p nat f 0 (pack {1} 3)\n%query p nat f 0 (pack 3)")
    compile_proof(source, run(no, "--proof", source))
    # A rigid result family never needs its index elaborated to decide
    # whether pack is saturated. Keep long list indices off the LF stack.
    long_list = ",".join(["0"] * 8192)
    source.write_text("%use lists\nq : list nat -> type\npack : {0 i : nat} -> nat -> q []\n"
                      "p : (0 xs : list nat) -> q xs -> type\nok : p [] (pack {1} 3)\n"
                      f"%query p [{long_list}] (pack 3)")
    assert run(no, source).strip() == "no_answer"
    # Without a type argument the positional function value stays viable.
    generic = boxes + "p : (0 a : type) -> a -> type\na : p maker (pack {1})\n"
    source.write_text(generic + "%query p _ (pack 1)")
    compile_proof(source, run(no, "--proof", source))
    checked = boxes + "p : (0 a : type) -> a -> type\na : p box (pack {1} 3)\n"
    source.write_text(checked + "%query p box (pack 3)")
    evidence = run(no, "--proof", source)
    source.write_text(checked + "%query p _ (pack 3)")
    compile_proof(source, run(no, "--proof", source))
    verify(source, evidence)
    for prior in ("maker", "unknown", "(box 4)", "(pack 1 3)"):
        source.write_text(checked + f"%query p {prior} (pack 3)")
        assert run(no, source).strip() == "no_answer"
        verify(source, evidence, reject=True)
    # With a neutral domain the selected clause determines whether the
    # same written argument is a function prefix or the explicit item.
    mixed = boxes + ("p : {0 a : type} -> a -> type\nleft : p {maker} (pack {3})\n"
                     "right : p {box} (pack {1} 3)\nwrong : p {maker} (pack {4})\n")
    source.write_text(mixed + "%query all p (pack 3)")
    assert len(run(no, source).splitlines()) == 2
    assert run(no, "--draw", source) == run(no, "--draw", "--cold", source)
    source.write_text(mixed + "%query p (pack 3)")
    partial = "%check left : p {maker} (pack {3})"
    full = "%check right : p {box} (pack {1} 3)"
    compile_proof(source, partial)
    full_graph = compile_proof(source, full)
    verify(source, "%check wrong : p {maker} (pack {4})", reject=True)
    source.write_text(mixed + "%query p (pack {3})")
    compile_proof(source, run(no, "--proof", source))
    verify(source, full_graph, reject=True)
    source.write_text(mixed + "%query p (pack {2} 3)")
    assert run(no, source).strip() == "no_answer"
    verify(source, full, reject=True)
    source.write_text(mixed + "%query p pack")
    verify(source, partial, reject=True)
    # The same external shape can contain independent hidden prefixes.
    source.write_text(boxes + "wrap : {0 a : type} -> a -> box\np : box -> type\n"
                      "one : p (wrap {maker} (pack {3}))\ntwo : p (wrap {box} (pack {1} 3))\n"
                      "%query all p (wrap (pack 3))")
    assert len(run(no, source).splitlines()) == 2
    # A quantified object gives no list skeleton. The closed earlier
    # argument still fixes the omitted parameters of both cons and nil.
    source.write_text(many + "p : {0 a : type} -> a -> type\n"
                      "z : (0 xs : many int) -> p {many int} xs\n%query p (cons 0 nil)")
    compile_proof(source, run(no, "--proof", source))
    # Inferring a type argument must keep the public alias. Its body
    # remains part of the dependency graph, never a new source name.
    (root / "cell.no").write_text("box : type\nother : type")
    (root / "wrap.no").write_text(
        "%import cell\nvalue : type = cell::box\nput : {0 i : nat} -> nat -> value")
    source.write_text("%import wrap\n%use lists\np : (0 a : type) -> list a -> type\n"
                      "ok : p wrap::value [wrap::put {1} 2]\n%query p wrap::value [wrap::put 2]")
    scoped = run(no, "--proof", source)
    assert "cell::" not in scoped
    linked = compile_proof(source, scoped)
    verify(source, replace(scoped, "wrap::value", "cell::box"), reject=True)
    public = source.read_text()
    source.write_text(public.replace("%query p wrap::value", "%query p cell::box"))
    run(no, source, reject=True)
    verify(source, linked, reject=True)
    source.write_text(public)
    wrapper = root / "wrap.no"
    wrapper.write_text(wrapper.read_text().replace("cell::box", "cell::other"))
    verify(source, scoped)
    verify(source, linked, reject=True)
    source.write_text("%import wrap\nget : {0 a : type} -> a\n"
                      "choose : {0 a : type} -> a -> a -> a\n%synth goal : wrap::value")
    inferred = "goal = choose (wrap::put {1} 2) get"
    written = "goal = choose {wrap::value} (wrap::put {1} 2) (get {wrap::value})"
    assert compile_proof(source, inferred) == compile_proof(source, written)
    verify(source, written.replace("wrap::value", "cell::other"), reject=True)
    # Conversely, given a private alias of a public type, the inferred
    # list must use the public type.
    (root / "cell.no").write_text("secret : type = nat")
    wrapper.write_text("%import cell\nmake : nat -> cell::secret")
    source.write_text("%import wrap\n%use lists\np : list nat -> type\n"
                      "ok : p [wrap::make 2]\n%query p _")
    compile_proof(source, run(no, "--proof", source))
    # Inserting a later implicit does not renumber X or forget it in
    # the earlier implicit field, which is part of the source query.
    indices = ("p : {0 i : nat} -> int -> {0 j : nat} -> int -> type\n"
               "a : p {2} 3 {4} 4\n%query p {X} (X+1) (X*X)")
    source.write_text(indices)
    arithmetic = run(no, "--proof", source)
    compile_proof(source, arithmetic)
    verify(source, replace(arithmetic, "%inputs 2", "%inputs 3"), reject=True)
    source.write_text(indices.replace("(X*X)", "{X} (X*X)"))
    verify(source, arithmetic, reject=True)
    source.write_text("p : {0 i : nat} -> nat -> type\na : p {1} 2\nb : p {3} 2\n%query all p 2")
    for args in [(), ("--draw-answers",)]:
        assert sorted(run(no, *args, source).splitlines()) == ["p {1} 2", "p {3} 2"]
    # The index is determined by the public item but has no public name.
    # Search must never print the private spelling, even inside a result.
    (root / "keys.no").write_text("secret : nat")
    (root / "packs.no").write_text(
        "%import keys\nt : nat -> type\nitem : t keys::secret\nbox : type\n"
        "pack : {0 n : nat} -> t n -> box\nq : box -> type\na : q (pack item)")
    for arg in ("_", "(pack item)"):
        source.write_text(f"%import packs\n%open packs\n%query q {arg}")
        assert "keys::" not in run(no, source)
        compile_proof(source, "%check packs::a : packs::q (packs::pack packs::item)")
        verify(source, "%check packs::a : packs::q (packs::pack {keys::secret} packs::item)", reject=True)

    # Higher-order resolution must respect the very same source scope.
    # A public item forces an omitted erased index, while an explicit
    # private output must leave the next public constructor reachable.
    packs = root / "packs.no"
    premise = "((0 i : nat) -> nat -o nat) -> "
    packs.write_text(packs.read_text().replace("a : q", "a : " + premise + "q"))
    for arg in ("_", "(pack item)"):
        source.write_text(f"%import packs\n%open packs\n%query q {arg}")
        assert "keys::" not in run(no, source)
        inferred = run(no, "--proof", source)
        assert "keys::" not in inferred
        compile_proof(source, inferred)
    # The public item determines the original index, but cannot grant
    # permission to mention a private alias with the very same value.
    (root / "keys.no").write_text("secret : nat\nalias : nat = secret\nother : nat")
    unopened = source.read_text()
    source.write_text("%import keys\n" + unopened)
    public = run(no, "--proof", source)
    alias = replace(public, "{keys::secret}", "{keys::alias}")
    graph = compile_proof(source, alias)
    verify(source, replace(public, "{keys::secret}", "{keys::other}"), reject=True)
    source.write_text(unopened)
    verify(source, alias, reject=True)
    verify(source, graph, reject=True)
    packs.write_text(packs.read_text().replace("q : box", "q : {0 i : nat} -> box")
                     .replace("q (pack item)", "q {17} (pack item)"))
    inferred = run(no, "--proof", source)
    assert "{17}" in inferred and "keys::" not in inferred
    compile_proof(source, inferred)
    packs.write_text(f"%import keys\np : nat -> type\nfirst : {premise}p keys::secret")
    source.write_text("%import packs\n%open packs\n%query p _")
    assert run(no, source).strip() == "unresolved"
    run(no, "--proof", source, reject=True)
    private = packs.read_text()
    packs.write_text(private + "\nthird : (0 i : nat) -> lt i 1 -> p i")
    assert run(no, source).strip() == "packs::p 0"
    compile_proof(source, run(no, "--proof", source))
    packs.write_text(private + f"\nsecond : {premise}p 17")
    assert run(no, source).strip() == "packs::p 17"
    compile_proof(source, run(no, "--proof", source))
    source.write_text("%import keys\n%import packs\n%open packs\n%query p _")
    assert run(no, source).strip() == "packs::p keys::secret"
    compile_proof(source, run(no, "--proof", source))

    source.write_text("%import keys\n%use lists\nvalues : list nat -> type\n"
                      "ok : values [keys::secret,keys::other]\n%query values [keys::secret,_]")
    answer = run(no, "--proof", source)
    assert "keys::other" in run(no, source)
    compile_proof(source, answer)
    verify(source, replace(answer, "keys::other", "keys::secret"), reject=True)
    numerics = (examples / "numerics.no").read_text()
    # Exhausting the recursive relation also checks that the induction
    # stops at its upper bound, even when the requested result is wrong.
    source.write_text(numerics + "%query all fact 0 _\n%query all fact 5 _\n%query fact 5 119")
    assert run(no, source).splitlines() == ["fact 0 1", "fact 5 120", "no_answer"]
    source.write_text(numerics + "%query triples 4 3 5\n%query triples 5 12 13")
    assert run(no, source).splitlines() == ["no_answer", "no_answer"]
    tasks = "%query fact 10 _\n%query triples _ _ 10"
    source.write_text(numerics + tasks)
    assert run(no, source).splitlines() == ["fact 10 3628800", "triples 6 8 10"]
    graph = compile_proof(source, run(no, "--proof", source))
    verify(source, run(no, "--proof-graph", source))
    source.write_text(numerics + "%query fact 9 _\n%query triples _ _ 10")
    verify(source, graph, reject=True)

    # The equation alone would accept shifting a full divisor into
    # the remainder. Both the bound and the natural type are required.
    signature = (examples / "inverse.no").read_text().partition("%query")[0]
    source.write_text(signature + "%query affine _ (-2)\n%query divide (-7) 3 _ _")
    claims = run(no, "--proof", source)
    compile_proof(source, claims)
    for other in ("divide -7 3 -4 5", "divide -7 3 -2 -1"):
        verify(source, replace(claims, "divide -7 3 -3 2", other), reject=True)

    # Both predicates hold at 2. The predicate and signed input are
    # part of the claim, even when two squares have the same value.
    inline = (examples / "inline.no").read_text().partition("%query")[0]
    goals = """%query shifted _
%query square_after_shift (-4)
%query square_after_shift 2
%query two_roots 2
%query two_roots 8"""
    source.write_text(inline + goals)
    claims = run(no, "--proof", source)
    graph = compile_proof(source, claims)
    verify(source, run(no, "--proof-graph", source))
    source.write_text(inline + goals.replace("square_after_shift 2", "two_roots 2"))
    verify(source, claims, reject=True)
    source.write_text(inline + goals.replace("two_roots 8", "two_roots 2"))
    verify(source, graph, reject=True)

    # The recursive signed sum also solves for a missing negative input.
    source.write_text(numerics + "%query total [4,_] 1")
    assert run(no, source).strip() == "total [(of_nat 4), -3] 1"
    claim = run(no, "--proof", source)
    compile_proof(source, claim)
    verify(source, replace(claim, "-3", "-2"), reject=True)
    # Use both pools, including a negative computed by search, a signed
    # zero and values immediately on either side of the one-limb boundary.
    source.write_text(numerics + "%query total [4,_] 1\n%query total [-0,0] _\n"
                      + f"%query total [{-(2**64-1)}, {2**64}, -1] _\n"
                      + f"%query total {list(range(1, 33))} _")
    graph = compile_proof(source, run(no, "--proof", source))
    assert run(no, "--proof-graph", source) == graph
    # Repeated literals can also come from different heap slots. Their
    # natural and widened forms must remain distinct through graph replay.
    source.write_text("""%use lists
p : list nat -> list int -> list int -> type
a : p [0,1,1] [-0,of_nat 1,of_nat 1] [-1,-1,-1]
%query p _ _ _
%query p [0,1,1] [-0,1,1] _""")
    graph = run(no, "--proof-graph", source)
    assert graph == compile_proof(source, run(no, "--proof", source))
    verify(source, replace(graph, "int -1\n", "int -2\n"), reject=True)
    # The same search variable needs different casts at its two occurrences.
    source.write_text("%use lists\np : list nat -> list int -> type\n"
                      "a : (0 n : nat) -> p [n] [(of_nat n)]\n%query p [2] _")
    assert run(no, source).strip() == "p [2] [(of_nat 2)]"
    assert run(no, "--proof-graph", source) == compile_proof(source, run(no, "--proof", source))

    choices = (examples / "choices.no").read_text().split("%query", 1)[0]
    source.write_text(choices + "%query r _ _ _ _")
    for flags in [(), ("--no-jit",)]:
        compile_proof(source, run(no, *flags, "--proof", source))

    # The generated optimization law uses the same direct import even
    # when no query follows the declaration.
    (root / "perm.no").write_text(choices)
    header = "%import perm\n%open perm\n"
    source.write_text(header)
    law = run(no, "--jit-proof", source)
    assert "perm::arrange" in law
    source.write_text(header + law)
    run(no, source)

    # All generated claims must hold under one set of recipient bindings.
    # The first query can choose x or y, the second forces y.
    def recipient_bindings():
        signature = root / "receiver.no"
        expected = root / "statement.no"
        producer = root / "propose.no"
        emit = ("--certify", signature, producer)
        library = "a : type\nx : a\ny : a\np : a -> type\npx : p x\npy : p y\n"
        bind = "%synth pick : a\n"
        query = "%query p pick\n"
        first = "%rule left : first (p pick) px\n%rule right : first (p pick) py\n"
        last = "%rule require : last (p pick) py\n"
        calls = "%query first _ _\n%query last _ _\n"
        request = first + last + calls
        signature.write_text(library + bind)
        expected.write_text(library + bind + query * 2)
        producer.write_text(request)
        text = run(no, *emit)
        graph = compile_proof(expected, text)
        assert graph == compile_proof(expected, "pick = y\n%check py : p pick\n%check py : p pick\n")
        verify(expected, replace(text, "pick = y", "pick = x"), reject=True)

        # Supplied receiver queries constrain the ordered proof as well.
        signature.write_text(expected.read_text())
        assert compile_proof(signature, run(no, *emit)) == graph
        run(no, *emit, "--steps", "1", reject=True)
        producer.write_text(first.splitlines()[0] + "\n" + last + calls)
        run(no, *emit, reject=True)
        producer.write_text(last + "%query last _ _\n")
        run(no, *emit, reject=True)
        signature.write_text(library + bind + "%query p x\n")
        run(no, *emit, reject=True)
        signature.write_text(library + bind + "%query all p pick\n")
        run(no, *emit, reject=True)
        signature.write_text(library + bind + "%synth later : p pick\n" + query)
        compile_proof(signature, run(no, *emit))

        # Even a fixed recipient can require a particular query.
        signature.write_text(library + "%query p y\n")
        producer.write_text("%rule x : result (p x) px\n%rule y : result (p y) py\n%query result _ _\n")
        compile_proof(signature, run(no, *emit))
        producer.write_text("%rule x : result (p x) px\n%query result _ _\n")
        run(no, *emit, reject=True)

        # A typed producer can use different declarations of the same
        # names. Only the emitted applications cross into the receiver.
        signature.write_text(library + bind + query)
        producer.write_text("symbol : type\npick : symbol\np : symbol -> type\npy : p pick\n"
                            "send : (0 t : type) -> (0 v : t) -> type\n"
                            "ok : send (p pick) py\n%query send _ _\n")
        compile_proof(signature, run(no, *emit))
        producer.write_text("private : nat\n%rule bad : test (p pick) private\n%query test _ _\n")
        run(no, *emit, reject=True)

        # A reached family exposes a later fact in the receiver's own
        # declarations. A fixed assertion can also work without a query.
        opaque = "%synth n : nat\nmark : nat -> type\nlater : mark 37\n"
        producer.write_text("%rule offer : send (mark n) later\n%query send _ _\n")
        expected.write_text(opaque + "%query mark n\n")
        manual = "n = 37\n%check later : mark n"
        exact = compile_proof(expected, manual)
        signature.write_text(expected.read_text())
        assert run(no, "--proof-graph", signature) == exact
        assert compile_proof(signature, run(no, *emit)) == exact
        # A proof request at that same goal works without any query.
        signature.write_text(opaque + "%synth evidence : mark n\n")
        assert run(no, "--proof-graph", signature) == compile_proof(
            signature, "n = 37\nevidence = later")
        signature.write_text(opaque + "%check later : mark n\n")
        expected.write_text(signature.read_text() + "%query mark n\n")
        assert compile_proof(expected, run(no, *emit)) == compile_proof(expected, manual)

        # The apparent two-value window is not exclusive. A named
        # proof from an unopened import permits another assignment.
        (root/"offgrid.no").write_text("contrary : lt 37 2\n")
        imports = "%import offgrid\n"
        signature.write_text(imports + opaque + "%query lt n 2\n%query mark n\n")
        producer.write_text(imports + "%rule bound : guard (lt n 2) offgrid::contrary\n"
                            "%rule offer : send (mark n) later\n%query guard _ _\n%query send _ _\n")
        wanted = "n = 37\n%check offgrid::contrary : lt n 2\n%check later : mark n"
        assert compile_proof(signature, run(no, *emit)) == compile_proof(signature, wanted)

        # The receiver supplies its own scalar bounds. The first
        # assignment passes both comparisons, but not the final claim.
        signature.write_text("%synth n : nat\np : nat -> type\nkey : p 38\n"
                             "%query lt 36 n\n%query lt n 40\n%query p n\n")
        producer.write_text("%rule lower : small (lt 36 n) decide\n"
                            "%rule upper : high (lt n 40) decide\n"
                            "%rule named : exact (p n) key\n"
                            "%query small _ _\n%query high _ _\n%query exact _ _\n")
        wanted = "n = 38\n%check decide : lt 36 n\n%check decide : lt n 40\n%check key : p n"
        assert compile_proof(signature, run(no, *emit)) == compile_proof(signature, wanted)

        # Retry both sides. The first fixed check pins n, then a
        # fresh trial sees the signed check on m. The producer's own
        # n has a different type and cannot enter either trial.
        signature.write_text("%synth n : nat\n%synth m : int\n"
                             "mark : nat -> type\nstamp : mark 37\n%check stamp : mark n\n"
                             "%check decide : int_lt m (-2)\nr : nat -> int -> type\n"
                             "wrong : r 37 1\nright : r 37 (-3)\n%query r n m\n")
        private = ("kind : type\nblue : kind\n%synth n : kind\n"
                   "%rule bad : send (r n m) wrong\n")
        call = "%query send _ _\n"
        producer.write_text(private + call)
        run(no, *emit, reject=True)
        producer.write_text(private + "%rule good : send (r n m) right\n" + call)
        run(no, "--steps", "1", *emit, reject=True)
        wanted = "n = 37\nm = -3\n%check right : r n m"
        assert compile_proof(signature, run(no, *emit)) == compile_proof(signature, wanted)

        # A comparison can also have named evidence. Preserve that
        # receiver choice even when arithmetic suggests another value.
        signature.write_text("three : int = 3\n%synth n : int\nonly : int_lt 3 (-2)\n"
                             "%query int_lt n (-2)\n")
        producer.write_text("%rule witness : send (int_lt n (-2)) only\n" + call)
        wanted = "n = three\n%check only : int_lt n (-2)"
        assert compile_proof(signature, run(no, *emit)) == compile_proof(signature, wanted)

        # A producer binding of the same name has its own constraints.
        # Neither it nor its declarations can enter the recipient proof.
        (root / "offered.no").write_text(library)
        signature.write_text("%import offered\n%open offered\n" + bind + query * 2)
        producer.write_text("tag : type\nred : tag\nblue : tag\nseen : tag -> type\n"
                            "only : seen blue\n%synth pick : tag\nok : seen pick = only\n" + request)
        compile_proof(signature, run(no, *emit))

        # Rejected readback and recursive branches leave their siblings live.
        signature.write_text(library + bind + query)
        producer.write_text("%rule loop : spin A B -> spin A B\n"
                            "%rule stuck : spin A B -> last A B\n"
                            "%rule unreadable : last nat [1]\n" + last + "%query last _ _\n")
        compile_proof(signature, run(no, *emit))

    recipient_bindings()

    # A local derivation can justify a reversed read history under its
    # own clauses. The independent compiler theorem must reject it.
    compiler = examples / "compiler.no"
    producer = examples / "certify.no"
    source.write_text(replace(producer.read_text(), "(sequence T U)", "(sequence U T)"))
    compile_proof(source, run(no, "--proof", source))
    run(no, "--certify", compiler, source, reject=True)

    # Pin the inputs independently of the relational proof producer.
    # Swapping the pushes leaves 42 on the stack but changes the emitted code.
    (root / "caller.no").write_text((examples / "caller.no").read_text())
    source.write_text(compiler.read_text() + """
%query compiled (bin (num 20) (num 22)) C N
%query compiled (bin (bin (num 1) (num 2)) (num 3)) C N
%query certified (bin (var 1) (var 3)) C F H
""")
    claims = run(no, "--certify", compiler, producer)
    compile_proof(source, claims)
    compile_proof(source, run(no, "--certify", source, producer))
    verify(source, claims.replace("push_op 20 (push_op 22", "push_op 22 (push_op 20"), reject=True)
    verify(source, claims.replace("load_op 1", "load_op 3"), reject=True)
    verify(source, claims.replace("fetch 1", "fetch 3"), reject=True)
    verify(source, claims.replace("(record 1) (record 3)", "(record 3) (record 1)"), reject=True)

    # Replay a proof for every finite depth, then replace the caller by
    # one that stops. The starting stack and the queried names stay fixed.
    statement = compiler.read_text() + """
inputs : env = i => add 20 i
tree = bin (var 1) (num 7)
init = observe inputs halt empty start (jit (seal tree))
caller : nat -> command nat = repeatRead
%query diverges nat caller inputs 3 init
"""
    source.write_text(statement)
    infinite = """%check snd (divergenceOK tree nat caller inputs 3 halt empty start)
  (repeatDiverges inputs 3 (push 28 empty) (snoc start 1)) :
  diverges nat caller inputs 3 init"""
    graph = compile_proof(source, infinite)
    source.write_text(statement.replace("= repeatRead", "= i => stop"))
    verify(source, infinite, reject=True)
    verify(source, graph, reject=True)

    # The second read in one expression is never supplied. The altered
    # provider agrees initially, then responds at the next tick.
    load_setup = """
inputs : env = i => add 20 i
first : pulses = d h i => case h of
  start => supplied
  snoc t j => discardHistory t gate waiting
program = compile (twoReads 1 3) (load_op 5 halt)
initial = ready empty start
"""
    load = compiler.read_text() + load_setup + "%query stalls first inputs program initial"
    source.write_text(load)
    claim = """%check waitSecond first inputs 1 3 (load_op 5 halt) empty
  (d => refl gate supplied) (d => refl gate waiting) :
  stalls first inputs program initial"""
    graph = compile_proof(source, claim)
    source.write_text(replace(load, "discardHistory t gate waiting",
        "discardHistory t gate (case d of\n  zero => waiting\n  tick n => supplied\n )"))
    verify(source, claim, reject=True)
    verify(source, graph, reject=True)

    # Inserting a push and an addition of zero preserves the pending
    # view and the final state, but changes the saved continuation.
    checkpoint = (examples / "resumption.no").read_text() + load_setup + """
one = tick zero
two = tick one
client : generator nat = r i => stop
both : pulses = d => case d of
  zero => first zero
  tick t => available
saved : checkpoint nat =
  atLoad one 0 3 (add_op (load_op 5 halt)) (push 21 empty) (snoc start 1)
resumedState = ready (push 25 (push 44 empty)) (snoc (snoc (snoc start 1) 3) 5)
capture : checkpoint nat -> type = point =>
  eq (checkpoint nat) (beginAt nat client both inputs one one one 0 program initial) point
completed : checkpoint nat -> type = point =>
  eq view (checkpointView nat (resumeAt nat client both inputs one two zero point))
  (settled resumedState)
%query capture saved
%query completed saved
"""
    source.write_text(checkpoint)
    claim = """%check refl (checkpoint nat) saved : capture saved
%check resumeCompiled (twoReads 1 3) nat client both inputs one one one two one one
  (sameBudget one) (nextBudget one) (sameBudget one) 0 (load_op 5 halt) initial :
  completed saved"""
    graph = compile_proof(source, claim)
    longer = replace(checkpoint, "add_op (load_op 5 halt)", "add_op (push_op 0 (add_op (load_op 5 halt)))")
    for changed in [longer, replace(checkpoint, "(push 21 empty) (snoc start 1)",
                                    "(push 21 empty) (snoc start 3)")]:
        source.write_text(changed)
        verify(source, claim, reject=True)
        verify(source, graph, reject=True)
    source.write_text(replace(longer, "%query capture saved", ""))
    verify(source, "%check refl view (settled resumedState) : completed saved")

    # The same interruption inside a caller segment must block its
    # continuation at every command budget.
    stream = compiler.read_text() + load_setup + """
client : depth -> command depth = d => case d of
  zero => stop
  tick rest => segment program rest
%query unsettled depth client first inputs (tick zero) halt initial
"""
    source.write_text(stream)
    claim = """%check waitingSegment depth client first inputs (tick zero) zero program empty start
  (refl (command depth) (client (tick zero)))
  (waitSecond first inputs 1 3 (load_op 5 halt) empty
  (d => refl gate supplied) (d => refl gate waiting)) :
  unsettled depth client first inputs (tick zero) halt initial"""
    graph = compile_proof(source, claim)
    source.write_text(replace(stream, "segment program rest", "segment halt rest"))
    verify(source, claim, reject=True)
    verify(source, graph, reject=True)

    # Increasing the command budget cannot force a silent generator.
    # A caller that eventually stops still agrees on its first pulse.
    silent = compiler.read_text() + """
inputs : env = i => add 20 i
client : generator nat = t i => await
prefix = load_op 1 halt
initial = ready empty start
known = ready (push 21 empty) (snoc start 1)
frozenResult : generator nat -> type = gen =>
  (r d : depth) -> eq view
  (dispatch nat gen prompt inputs r (tick zero) d 0 prefix initial)
  (snapshot known)
%query frozenResult client
"""
    source.write_text(silent)
    claim = """%check (r d => waitingCaller nat client 0 (t => refl (command nat) await)
  prompt inputs r (tick zero) d prefix initial known (refl view (settled known))) :
  frozenResult client"""
    graph = compile_proof(source, claim)
    source.write_text(replace(silent, "t i => await",
        "t i => case t of\n  zero => await\n  tick rest => stop"))
    verify(source, claim, reject=True)
    verify(source, graph, reject=True)

    # Removing a pushed zero agrees at the final observation. It
    # changes the stack before address 3 has answered.
    paused = compiler.read_text() + """
inputs : env = i => add 20 i
program = plusZero 3
interrupted : view -> type = v =>
  eq view (inspectTarget nat stopNow prompt inputs zero (tick zero) 0 halt (ready empty start)
  (compileAt (classAt program))) v
%query interrupted (pending (push 0 empty) start)
"""
    source.write_text(paused)
    claim = """%check checkedAt program nat stopNow prompt inputs zero (tick zero) 0 halt (ready empty start) :
  interrupted (pending (push 0 empty) start)"""
    graph = compile_proof(source, claim)
    source.write_text(replace(paused, "program = plusZero 3", "program = var 3"))
    verify(source, claim, reject=True)
    verify(source, graph, reject=True)

    # Linear counting is valid only for fresh atoms. A qualified import
    # can supply a witness even when its clauses were never opened.
    sorts = root / "sorts.no"
    sorts.write_text("u : type")
    atom = "%import sorts\n%synth n : sorts::u"
    source.write_text(atom)
    empty = run(no, "--unique-term", source)
    cert.write_text(empty)
    assert run(no, "--verify-unique-term", cert, source) == "verified empty\n"
    source.write_text("u : type\n%synth n : u -o u")
    unique = run(no, "--unique-term", source)
    cert.write_text(unique)
    assert run(no, "--verify-unique-term", cert, source) == "verified unique\n"
    verify(source, "n = x => x")
    for declaration, goal, witness, wrong in [
        ("", "%synth n : int", "(-1)", empty),
        ("", "%synth n : ()", "unit", empty),
        ("", "%synth n : top", "toTop unit", empty),
        ("", "%synth n : int -o int", "x => int_add x 1", unique),
        ("u : type\nhere : u", atom, "sorts::here", empty),
        ("u : type = int", atom, "(-1)", empty),
    ]:
        sorts.write_text(declaration)
        source.write_text(goal)
        verify(source, f"n = {witness}")
        run(no, "--unique-term", source, reject=True)
        cert.write_text(wrong)
        run(no, "--verify-unique-term", cert, source, reject=True)

    # The two spellings preserve the order and visibility of each binder.
    source.write_text("%synth use : {0 a : type}, x y : a, {1 z : a}. a")
    mixed_graph = compile_proof(source, "use = a x y z => z")
    source.write_text("%synth use : {0 a : type} -> (x y : a) -> {1 z : a} -> a")
    assert mixed_graph == compile_proof(source, "use = a x y z => z")
    source.write_text("%synth use : {0 a : type}, x y : a, 1 z : a. a")
    verify(source, mixed_graph, reject=True)

    # Binder names and unrelated declarations have no semantic identity.
    identity = "%synth use : (1 x : nat) -> nat"
    source.write_text(identity)
    once = compile_proof(source, "use = x => x")
    source.write_text("unused : type\n%synth use : (1 v : nat) -> nat")
    assert once == compile_proof(source, "use = a => a")
    source.write_text("%synth use : nat -o nat")
    verify(source, once, reject=True)

    # The same term is well typed at both grades. A graph committed to the
    # linear type must not change the source goal to that type.
    source.write_text(identity.replace("(1 x", "(x"))
    verify(source, "use = x => x")
    verify(source, once, reject=True)
    twice = compile_proof(source, "use = n => add n n")
    source.write_text(identity)
    verify(source, "use = n => add n n", reject=True)
    verify(source, replace(twice, "\npi w ", "\npi 1 "), reject=True)

    # One closed callback at the same indexed type, first erased and
    # then live. Dropping its argument passes only the erased check.
    source.write_text("""ix : nat -> type
consume : (nat -o nat) -> ix 0
p : type
go : (0 n : nat, 0 a : ix n) -> ix n -o p
%query p""")
    graph = compile_proof(source, "%check go 0 (consume (x => x)) (consume (x => x)) : p")
    nodes = graph.splitlines()[1:]
    callback = next(line for line in nodes if line.startswith("lam "))
    verify(source, replace(graph, callback, f"lam {nodes.index('num 0')}"), reject=True)

    # A shared de Bruijn node must be checked at each occurrence. Both
    # alternatives may consume the same input, unlike the add above.
    source.write_text("%synth both : nat -o nat & nat")
    pair = compile_proof(source, "both = x => <x,x>")
    operands = next(line.split()[1:] for line in pair.splitlines() if line.startswith("pair "))
    assert len(operands) == 2 and operands[0] == operands[1], pair
    source.write_text("alpha : type\nbeta : type\n"
                      "%synth ids : (alpha -o alpha) & (beta -o beta)")
    compile_proof(source, "ids = <x => x, y => y>")

    # Imported signatures and bodies come from the verifier. Bind the
    # reachable transitive dependency, even if its type stays the same.
    base, lib = root / "base.no", root / "lib.no"
    base.write_text("arg : nat = 7")
    lib.write_text("%import base\nresult : nat = base::arg")
    source.write_text("%import lib\n%synth goal : nat")
    use = "goal = lib::result"
    linked = compile_proof(source, use)
    # base::arg is reachable inside lib::result but cannot be named by
    # the root proof unless the root module imports base itself.
    original = source.read_text()
    source.write_text("%import base\n" + original)
    direct = compile_proof(source, "goal = base::arg")
    source.write_text(original)
    verify(source, "goal = base::arg", reject=True)
    verify(source, direct, reject=True)
    base.write_text("other : nat = 8\narg : nat = 7")
    assert compile_proof(source, use) == linked
    base.write_text("arg : nat = 8")
    verify(source, use)
    verify(source, linked, reject=True)
    base.write_text("arg : nat = 7\nbad : void = 0")
    verify(source, linked, reject=True)

    index_source=root/"alias.no"
    # The indices of a public constructor may reduce through private
    # definitions. Only a visible name or its checked numeral can escape.
    base.write_text("hidden : nat = 7")
    lib.write_text("%import base\np : nat -> type\na : p base::hidden")
    query="%import lib\n%open lib\n%query p _"
    index_source.write_text(query)
    assert run(no,index_source).strip()=="lib::p 7"
    concrete=run(no,"--proof",index_source)
    assert "base::" not in concrete
    closed=compile_proof(index_source,concrete)
    assert "base::hidden" in closed
    verify(index_source,"%check lib::a : lib::p base::hidden",reject=True)
    index_source.write_text(query.replace("p _","p base::hidden"))
    verify(index_source,concrete,reject=True)
    index_source.write_text(query.replace("p _","p 7"))
    verify(index_source,run(no,"--proof",index_source))
    index_source.write_text(query)
    base.write_text("hidden : nat = add 3 4")
    verify(index_source,concrete)
    verify(index_source,closed,reject=True)
    base.write_text("hidden : nat")
    verify(index_source,concrete,reject=True)
    assert run(no,index_source).strip()=="unresolved"

    # The fixed operand uses its public name. Equal-valued private
    # operands cannot be recovered by following the output variable.
    base.write_text("hidden : nat = 2")
    lib.write_text("%import base\nexposed : nat = base::hidden\n"
                   "p : nat -> nat -> nat -> type\na : p base::hidden 3 2")
    index_source.write_text("%import lib\n%open lib\n%query p exposed (add 1 exposed) X")
    exact = compile_proof(index_source, "%check lib::a : lib::p lib::exposed 3 2")
    assert run(no, "--proof-graph", index_source) == exact
    verify(index_source, "%check lib::a : lib::p base::hidden 3 2", reject=True)

    # The checked comparison and the computed index depend on the same
    # private integer. Its numeral can occur in the proof, its name cannot.
    base.write_text("hidden : int = sub 0 1")
    lib.write_text("%import base\np : int -> type\nstep : (0 x : int) -> "
                   "not (ne x base::hidden) -> p (int_add x base::hidden)")
    index_source.write_text("%import lib\n%open lib\n%query p (-2)")
    assert run(no, index_source).strip() == "lib::p (-2)"
    answer = run(no, "--draw-answers", "--proof", index_source)
    assert "base::" not in answer
    graph = compile_proof(index_source, answer)
    verify(index_source, replace(answer, "-1", "base::hidden"), reject=True)
    base.write_text("hidden : int = 0")
    verify(index_source, graph, reject=True)
    assert run(no, index_source).strip() == "no_answer"

    # Numeric results and the original application can both witness the
    # same query. Keep the application and its dependencies in the graph.
    arithmetic = (examples / "arithmetic.no").read_text()
    query = "%query square (double 8)"
    index_source.write_text(arithmetic + query)
    original_call = compile_proof(index_source, "%check sixteen : (square (double 8))")
    verify(index_source, "%check sixteen : (square 16)")
    graph = run(no, "--proof-graph", index_source)
    assert graph == original_call == compile_proof(index_source, run(no, "--proof", index_source))
    index_source.write_text(arithmetic + "%query square (double 7)")
    verify(index_source, graph, reject=True)
    verify(index_source, "%check sixteen : (square 16)", reject=True)

    # Arithmetic inside an application remains part of the checked
    # source, including when that call feeds a second computation.
    nested = arithmetic + """
offset = sub 2
hit : int -> type
ok : hit (-6)
goal : nat -> type
guard : lt (double 1) 3 -o goal 11
%query square (double (4+4))
%query hit (offset (double (add 2 2)))
%query goal (X+(double (1+3)))
"""
    index_source.write_text(nested)
    claims = run(no, "--proof", index_source)
    graph = compile_proof(index_source, claims)
    verify(index_source, run(no, "--proof-graph", index_source))
    verify(index_source, replace(claims, "%inputs 3", "%inputs 4"), reject=True)
    index_source.write_text(nested.replace("(4+4)", "(4+3)"))
    verify(index_source, claims, reject=True)
    verify(index_source, graph, reject=True)

    # A numeric match can share a value with an output or another
    # name. Only the output takes its spelling from the selected fact.
    index_source.write_text("n : nat = 1\nm : nat = 1\np : {0 a : nat}. nat -> nat -> type\n"
                            "ok : p {1} 1 1\n%query p {n} X m\n")
    exact = compile_proof(index_source, "%check ok : p {n} 1 m\n")
    for mode in ((), ("--draw",)):
        assert compile_proof(index_source, run(no, *mode, "--proof", index_source)) == exact
        assert run(no, *mode, "--proof-graph", index_source) == exact

    # An earlier fill can constrain the query. Its checked goal and
    # its pattern must still name the same declaration in the graph.
    index_source.write_text("p : nat -> nat -> type\nok : p 1 2\n%synth n : nat\n%query p n X\n")
    exact = compile_proof(index_source, "n = 1\n%check ok : p n 2\n")
    assert compile_proof(index_source, run(no, "--proof", index_source)) == exact
    assert run(no, "--proof-graph", index_source) == exact
    cert.write_text(exact)
    assert run(checker, "--events", cert, index_source).startswith("NO-EVENTS-3\n")

    # A calculation replaces only its own argument. The untouched
    # occurrence still refers to the actual binding in the graph.
    fact = "p : nat -> nat -> type\na : p 2 3\n"
    request = "%synth n : nat\n"
    for declarations in (fact + request, request + fact):
        index_source.write_text(declarations + "%query p n (add 1 n)")
        exact = compile_proof(index_source, "n = 2\n%check a : p n 3")
        numeric = compile_proof(index_source, "n = 2\n%check a : p 2 3")
        assert exact != numeric
        assert run(no, "--proof-graph", index_source) == exact
        assert compile_proof(index_source, run(no, "--proof", index_source)) == exact
        rows = run(no, "--bit-depth", "8", index_source).splitlines()
        bits = next(row.split()[0] for row in rows if ") n = 2" in row)
        assert run(no, "--bits", bits, "--proof-graph", index_source) == exact
        index_source.write_text(declarations + "%query p n (add 2 n)")
        verify(index_source, exact, reject=True)

    # All four values coincide. Only the written names can occupy
    # the two fixed positions, including the hidden argument.
    index_source.write_text("n : nat = 2\nm : nat = 2\n"
                            "p : {0 i : nat}. nat -> nat -> nat -> type\na : p {2} 2 2 2\n"
                            "%query p {n} X (mul X 1) m")
    exact = compile_proof(index_source, "%check a : p {n} 2 2 m\n%inputs 2")
    assert run(no, "--draw", "--proof-graph", index_source) == exact

    # Even at equal values, an explicit application names its input.
    index_source.write_text("p : nat -> type\nok : p 16\nf : nat -> nat = x => 16\n%query p (f 8)")
    verify(index_source, "%check ok : p (f 8)")
    verify(index_source, "%check ok : p (f 9)", reject=True)

    # Both alignments must see the same closed and nested arguments.
    delayed = boxes + ("f = mul 2\ntwo = add 1 1\n"
                       "p : {0 a : type} -> a -> nat -> nat -> type\n"
                       "left : p {maker} (pack {3}) (f two) two\n"
                       "right : p {box} (pack {1} 3) 4 2\n")
    index_source.write_text(delayed + "%query all p (pack 3) (f two) two")
    assert len(run(no, index_source).splitlines()) == 2
    assert run(no, "--draw", index_source) == run(no, "--draw", "--cold", index_source)
    index_source.write_text(delayed + "%query p (pack 3) (f two) two")
    compile_proof(index_source, run(no, "--proof", index_source))

    base.write_text("scale = mul 2")
    lib.write_text("%import base\ntwice = base::scale\np : nat -> type\nok : p 16")
    index_source.write_text("%import lib\n%open lib\n%query p (twice 8)")
    graph = compile_proof(index_source, run(no, "--proof", index_source))
    verify(index_source, run(no, "--no-jit", "--proof-graph", index_source))
    verify(index_source, "%check lib::ok : lib::p (base::scale 8)", reject=True)
    base.write_text("scale = add 8")
    verify(index_source, graph, reject=True)
    verify(index_source, "%check lib::ok : lib::p 16")
    index_source.write_text("%import lib\n%open lib\n%query p (twice (twice 0))")
    nested = compile_proof(index_source, run(no, "--proof", index_source))
    base.write_text("scale = mul 2")
    verify(index_source, nested, reject=True)
    assert run(no, index_source).strip() == "no_answer"

    # Fix the candidate arguments independently of the solver.
    index_source.write_text("f : nat -> nat = x => mul 0 x\np : nat -> nat -> type\n"
                            "yes : lt X 5 -> p (f X) X\n%query p (f 3) _")
    for i in range(6):
        verify(index_source, f"%check (yes {{{i}}} decide) : p (f 3) {i}", reject=i == 5)

    # A private operation may justify the visible call. The input to
    # the caller's own calculation must survive both projections.
    base.write_text("square : int -> int = x => int_mul x x")
    lib.write_text("%import base\nf = base::square\np : int -> int -> type\nyes : p 4 (-3)")
    index_source.write_text("%import lib\n%open lib\n%query p (f (X+1)) X")
    claim = run(no, "--proof", index_source)
    graph = compile_proof(index_source, claim)
    verify(index_source, run(no, "--proof-graph", index_source))
    verify(index_source, replace(claim, "%inputs -3", "%inputs -2"), reject=True)
    base.write_text("square : int -> int = x => int_add x x")
    verify(index_source, graph, reject=True)
    assert run(no, index_source).strip() == "no_answer"

    # Follow the declaration's own predicate references. The user cannot
    # name the private predicate even though the graph binds its definition.
    n = 2**290
    private = (f"lo : int = sub 0 (add {n} 2)\nabove : int -> type = x => lt lo x\n"
               f"band : int -> type = x => above x & lt x (-{n})")
    base.write_text(private)
    lib.write_text("%import base\np : int -> type\nstep : (0 x : int) -> "
                   "(base::band x & not (ne x x)) -> p x")
    index_source.write_text("%import lib\n%open lib\n%query p _")
    assert run(no,index_source).strip()==f"lib::p (-{n+1})"
    answer=run(no,"--draw-answers","--proof",index_source)
    assert "base::" not in answer
    graph=compile_proof(index_source,answer)
    assert "base::above" in graph and "base::band" in graph
    verify(index_source,replace(answer,"lib::p","base::band"),reject=True)
    base.write_text(private.replace("above x &","lt lo x &"))
    verify(index_source,answer)
    verify(index_source,graph,reject=True)

    # A visible object's type can determine a private erased argument.
    # This never makes the private type or its inhabitants available by name.
    base.write_text("secret : type\nvalue : secret\nother : secret")
    lib.write_text("%import base\naccept : {0 a : type} -> a -o nat\n"
                   "foo : base::secret = base::value")
    verify(source, "goal = lib::accept {base::secret} lib::foo", reject=True)
    inferred = compile_proof(source, "goal = lib::accept lib::foo")
    source.write_text("%import base\n" + original)
    hidden = compile_proof(source, "goal = lib::accept base::value")
    source.write_text(original)
    verify(source, hidden, reject=True)
    lib.write_text(lib.read_text().replace("base::value", "base::other"))
    verify(source, "goal = lib::accept lib::foo")
    verify(source, inferred, reject=True)

    # Sharing a forced index with a live read must still reject that read.
    base.write_text("k : nat\nj : nat")
    signature = ("%import base\nsized : nat -> type\nentry : sized base::k\n"
                 "forget : {0 n : nat} -> sized n -o nat")
    lib.write_text(signature)
    forget = "goal = lib::forget lib::entry"
    indexed = compile_proof(source, forget)
    source.write_text("%import base\n" + original)
    reused = compile_proof(source, "goal = add (lib::forget lib::entry) base::k")
    source.write_text(original)
    verify(source, reused, reject=True)
    for changed in (signature.replace("base::k", "base::j"), signature.replace("-o", "->")):
        lib.write_text(changed)
        verify(source, forget)
        verify(source, indexed, reject=True)

    # A public argument domain can literally determine the hidden type of
    # a public method result. Only that occurrence may use the private name.
    (root / "colors.no").write_text(
        "hue : type\nshade : type\ntone : type = hue\nred : hue\nblue : hue\nsecret : nat")
    (root / "tints.no").write_text("""%class tint a where
  start : a
tag : type -> type
pack : {0 a : type} -> tag a
extra : {0 a b : type} -> tag a
palette : type -> type -> type
blend : {0 a b : type} -> palette b a
repeat : {0 a : type} -> palette a a
nested : {0 a : type} -> palette a (palette a a)
badge : nat -> type
stamp : {0 i : nat} -> badge i
""")
    (root / "paint.no").write_text("""%import colors
%import tints
%instance tints::tint colors::hue where
  start = colors::red
""")
    (root / "board.no").write_text("""%import colors
%import tints
%import paint
tone : type = colors::hue
result : type
take : colors::hue -> result
read : tints::tag colors::hue -> result
mix : tints::palette colors::hue colors::shade -> result
pl : tints::palette colors::tone tone -> result
lp : tints::palette tone colors::tone -> result
lh : tints::palette tone colors::hue -> result
hl : tints::palette colors::hue tone -> result
pp : tints::palette colors::tone colors::tone -> result
deep : tints::palette colors::tone (tints::palette colors::tone tone) -> result
token : tints::badge colors::secret -> result
both : colors::hue -> tone -> result
literal : colors::hue
same : {0 a : type} -> a -> a -> result
""")
    host = "%import board\n%import tints\n%import paint\n%synth goal : board::result"
    source.write_text(host)
    chosen = compile_proof(source, "goal = board::take tints::start")
    nested = compile_proof(source, "goal = board::read tints::pack")
    # The two hidden types are independently determined, in reverse order.
    mixed = compile_proof(source, "goal = board::mix tints::blend")
    correct = compile_proof(source, "goal = board::both tints::start tints::start")
    source.write_text(host.replace("%import paint\n", ""))
    verify(source, chosen, reject=True)
    source.write_text("%import colors\n" + host)
    start = "(tints::start {colors::hue})"
    assert compile_proof(source, f"goal = board::take {start}") == chosen
    assert compile_proof(source, "goal = board::read (tints::pack {colors::hue})") == nested
    assert compile_proof(source, "goal = board::mix (tints::blend {colors::shade} {colors::hue})") == mixed
    verify(source, "goal = board::mix (tints::blend {colors::hue} {colors::shade})", reject=True)
    # The second call shares the licensed node, but its domain is
    # the public alias. A convertible private definition cannot replace it.
    # A preceding field may justify its own index but cannot be
    # substituted into a later field's domain to lend it permission.
    for rhs in (f"board::both {start} {start}", "board::take colors::red",
                f"board::same {{colors::hue}} board::literal {start}",
                "board::read (tints::extra {colors::hue} {colors::hue})",
                "board::token (tints::stamp {colors::secret})"):
        source.write_text("%import colors\n" + host)
        text = "goal = " + rhs
        forged = compile_proof(source, text)
        source.write_text(host)
        verify(source, text, reject=True)
        verify(source, forged, reject=True)
    verify(source, correct)

    # A later occurrence of the same hole supplies a public spelling.
    # A different hole with a convertible type cannot supply it.
    for method, fn in (("pl", "repeat"), ("lp", "repeat"), ("lh", "repeat"), ("deep", "nested")):
        prefix = f"goal = board::{method} "
        inferred = compile_proof(source, prefix + f"tints::{fn}")
        assert compile_proof(source, prefix + f"(tints::{fn} {{board::tone}})") == inferred
    for term in ("board::pl tints::blend", "board::pp tints::repeat"):
        verify(source, "goal = " + term)
        run(checker, "--compile-proof", cert, source, reject=True)

    # Keep an already forced literal. A transparent private alias alone
    # still does not authorize that same literal in an explicit graph.
    literal = compile_proof(source, "goal = board::hl tints::repeat")
    source.write_text("%import colors\n" + host)
    rhs = "(tints::repeat {colors::hue})"
    assert compile_proof(source, "goal = board::hl " + rhs) == literal
    invisible = compile_proof(source, "goal = board::pl " + rhs)
    source.write_text(host)
    verify(source, invisible, reject=True)

    # A definition uses the same inference rule. Regenerate a graph
    # compiled with the old private spelling and bind its new closure.
    definition = host.replace("%synth", "helper : board::result = board::pl tints::repeat\n%synth")
    source.write_text("%import colors\n" + definition.replace("tints::repeat", rhs))
    old = compile_proof(source, "goal = helper")
    source.write_text(definition)
    verify(source, old, reject=True)
    renewed = compile_proof(source, "goal = helper")
    source.write_text(definition.replace("tints::repeat", "(tints::repeat {board::tone})"))
    verify(source, renewed)
    board = root / "board.no"
    board.write_text(board.read_text().replace("tone : type = colors::hue", "tone : type = colors::tone"))
    verify(source, "goal = helper")
    verify(source, renewed, reject=True)

    # Opening a new definition must not change the meaning of a bare
    # graph name while leaving the graph acceptable. Qualified imports
    # and private dependencies with that spelling are harmless.
    base.write_text("refl : nat\nnil : nat\nlist_ind : nat")
    public = "%import base\nresult : nat = base::refl"
    lib.write_text(public)
    header = "%import lib\n%open lib\n%use lists\n%use foundation\n"
    claim = "p : nat -> type\na : eq nat 0 0 -> p lib::result\n%query p lib::result"
    term = "%check (a (refl nat 0)) : p lib::result"
    source.write_text(header + claim)
    graph = compile_proof(source, term)
    assert "base::refl" in graph
    verify(source, replace(graph, "def lib::result ", "def result "), reject=True)
    for name in ("refl", "nil", "list_ind"):
        lib.write_text(public + f"\n{name} : nat")
        run(no, source, reject=True)
        verify(source, term, reject=True)
        verify(source, graph, reject=True)
        source.write_text(header.replace("%open lib\n", "") + claim)
        verify(source, term)
        verify(source, graph)
        source.write_text(header + claim)
    lib.write_text(public)
    verify(source, graph)

    # A constructor's place in the eliminator matters even when its
    # name and type are unchanged. An opaque assumption cannot replace it.
    source.write_text("%data bit : type where\n  off : bit\n  on : bit\n%synth y : bit")
    selected = compile_proof(source, "y = on")
    for decl in ("%data bit : type where\n  on : bit\n  off : bit", "bit : type\non : bit"):
        source.write_text(decl + "\n%synth y : bit")
        verify(source, "y = on")
        verify(source, selected, reject=True)

    # Target constraints external to the term still apply.
    find = "%find bad through 15 : not ((n : nat) -> lt n 10)"
    source.write_text(find)
    counter = compile_proof(source, "bad = counter 15 decide")
    source.write_text(find.replace("through 15", "through 14"))
    verify(source, counter, reject=True)
    verify(source, replace(counter, "find bad 15 ", "find bad 14 "), reject=True)
    pair_query = "pair : nat -> nat -> type\nc : pair 3 4\n%query pair "
    source.write_text(pair_query + "_ _")
    concrete = compile_proof(source, "%check c : pair 3 4")
    source.write_text(pair_query + "X X")
    verify(source, concrete, reject=True)
    source.write_text(pair_query.replace("3 4", "3 3") + "X X")
    diagonal = compile_proof(source, "%check c : pair 3 3")
    source.write_text(source.read_text().replace("X X", "Y Y"))
    verify(source, diagonal)
    source.write_text(source.read_text().replace("Y Y", "_ _"))
    verify(source, "%check c : pair 3 3")
    verify(source, diagonal, reject=True)

    # A search primitive only applies when no LF declaration owns its name.
    # The same syntax once let a constant function pass as the identity.
    call = "p : nat -> type\na : p 1\n%query p (reify 1)"
    source.write_text(call)
    primitive = run(no, "--proof", source)
    graph = compile_proof(source, primitive)
    declaration = "reify : nat -> nat = x => 0\n"
    for shadowed in (declaration + call, call + "\n" + declaration):
        source.write_text(shadowed)
        assert run(no, source).strip() == "no_answer"
        run(no, "--proof", source, reject=True)
        verify(source, primitive, reject=True)
        verify(source, graph, reject=True)
    source.write_text(declaration + call.split("%query")[0] + "%check a : p (reify 1)")
    run(no, source, reject=True)

    # A genuine LF application, a bare function and a scalar definition
    # must each keep its own meaning, including through opened imports.
    lib.write_text(declaration)
    genuine = call.replace("a : p 1", "a : p (reify 1)")
    for src, answer in (
        (declaration + genuine, "p (reify 1)"),
        ("%import lib\n%open lib\n" + genuine, "p (lib::reify 1)"),
        ("%import lib\n" + genuine.replace("reify", "lib::reify"), "p (lib::reify 1)"),
        (declaration + "p : (nat -> nat) -> type\na : p reify\n%query p reify", "p reify"),
        ("reify : nat = 2\np : nat -> type\na : p 3\n%query p (reify+1)", "p 3"),
        ("offer : nat -> nat -> nat\np : nat -> type\na : p (offer 1 2)\n"
         "%query p (offer 1 2)", "p (offer 1 2)"),
        ("natural : int -> type\na : natural -1\n%query natural (-1)", "natural (-1)"),
    ):
        source.write_text(src)
        assert run(no, source).strip() == answer
        compile_proof(source, run(no, "--proof", source))

    # The value of -0 equals 0, but only the latter can be a natural.
    # In particular ANF must not merge the two additions into one result.
    for natural, signed in (("0", "(-0)"), ("(0+0)", "((-0)+0)"),
                            ("(add 0 0)", "(add (-0) 0)")):
        statement = "p : nat -> int -> type\na : p 0 0\n%query p "
        source.write_text(f"{statement}{natural} {signed}")
        assert run(no, source).strip() == "p 0 0"
        valid = run(no, "--proof", source)
        graph = compile_proof(source, valid)
        verify(source, replace(graph, "-0", "0"), reject=True)
        source.write_text(f"{statement}{signed} {natural}")
        run(no, source, reject=True)
        run(no, "--proof", source, reject=True)
        verify(source, valid, reject=True)
        verify(source, graph, reject=True)
    for expr in ("of_nat (-0)", "int_mul (of_nat (-0)) 0"):
        source.write_text(f"p : int -> type\na : p 0\n%query p ({expr})")
        verify(source, "%check a : p 0", reject=True)
    # The statement may widen a natural or prescribe a signed zero. The
    # same LF evidence works for both, but their source graphs differ.
    source.write_text("p : int -> type\na : p 0\n%query p 0")
    widened = compile_proof(source, "%check a : p 0")
    source.write_text("p : int -> type\na : p 0\n%query p (-0)")
    verify(source, "%check a : p 0")
    verify(source, widened, reject=True)

    # Cross-check inferred comparison heads with the LF elaborator.
    # Intermediate sorts must survive every operation, in either argument.
    for cmp, pattern in (("lt", "{} 1"), ("ne", "1 {}")):
        for ty, op in (("nat", cmp), ("int", "int_" + cmp)):
            decl = f"domain : type = {ty}\nz : domain = 0\n"
            for expression, explicit in (
                ("z", "z"),
                ("(z+0)", "(add z 0)"),
                ("(add ((z+0)*1) 0)", "(add (mul (add z 0) 1) 0)"),
                ("(reify (((z-0)**1)%2)/1)", "z"),
                ("(reify (z=0))", "z"),
            ):
                goal = f"{cmp} {pattern.format(expression)}"
                manual = f"%check decide : {cmp} {pattern.format(explicit)}"
                source.write_text(decl + manual + f"\n%query {goal}")
                assert run(no, source).strip() == f"{op} {pattern.format('0')}"
                generated = run(no, "--proof", source)
                compile_proof(source, generated)
                verify(source, manual)
                other = cmp if ty == "int" else "int_" + cmp
                verify(source, f"%check decide : {other} {pattern.format('0')}", reject=True)
    source.write_text("z : int = 0\n%query lt z 1")
    zero = run(no, "--proof", source)
    linked = compile_proof(source, zero)
    source.write_text("z : int = sub 1 1\n%query lt z 1")
    verify(source, zero)
    verify(source, linked, reject=True)
    for definition in ("z : int = 1", "z : int"):
        source.write_text(definition + "\n%query lt z 1")
        verify(source, zero, reject=True)
    source.write_text("%query lt ((-0)+0) 1")
    compile_proof(source, "%check decide : lt (add (-0) 0) 1")

    # A named proof can mention a neutral LF term that has no numeric
    # value. The query still requires its actual operator and operands.
    prices = """%data color : type where
  red : color
  blue : color
cost : color -> nat = x => case x of
  red => 2
  blue => 3
u : color
v : color
n : nat
below : nat -> type = z => lt z 4
at : color -> type = x => lt (add (cost x) 1) 4
hit : at u
"""
    quote = "%check hit : below (add (cost u) 1)"
    source.write_text(prices + "%query below (add (cost u) 1)")
    graph = compile_proof(source, quote)
    verify(source, "%check decide : below 3", reject=True)
    source.write_text(prices + "%query below (add (cost v) 1)")
    verify(source, quote, reject=True)
    verify(source, graph, reject=True)

    # The other field may close a data application. An independent
    # wildcard cannot borrow that binding to justify a bare number.
    tagged = prices + "tag : color -> nat -> type\nok : tag red 3\nbad : tag blue 3\n"
    source.write_text(tagged + "%query tag X (add (cost X) 1)")
    compact = "%check ok : tag red 3"
    graph = compile_proof(source, compact)
    compile_proof(source, "%check ok : tag red (add (cost red) 1)")
    verify(source, "%check bad : tag blue 3", reject=True)
    source.write_text(tagged + "%query tag _ (add (cost _) 1)")
    verify(source, compact, reject=True)
    verify(source, graph, reject=True)

    # Even if the function erases its input, an exhibited application
    # fixes the slot. Two anonymous inputs stay independent.
    erased = prices + """erase : color -> nat = x => 0
g : nat -> nat -> type
exact : g 1 1
"""
    unequal = "%check exact : g (add (erase u) 1) (add (erase v) 1)"
    shared = "(add (erase X) 1)"
    source.write_text(erased + f"%query g {shared} {shared}")
    verify(source, unequal, reject=True)
    verify(source, "%check exact : g 1 1", reject=True)
    compile_proof(source, unequal.replace("erase v", "erase u"))
    source.write_text(erased + f"%query g {shared} {shared}".replace("X", "_"))
    compile_proof(source, unequal)
    source.write_text(erased + "%query g (add (erase u) 1) 1")
    compile_proof(source, "%check exact : g 1 1")
    verify(source, "%check exact : g (add (erase v) 1) 1", reject=True)

    # A direct arithmetic wire also has an explicit numeric assignment.
    # A matching outer argument cannot stand in for a different inner use.
    wires = "n : nat\np : nat -> nat -> type\nok : p 2 (add n 2)\nbad : p 1 (add n 2)\n"
    source.write_text(wires + "%query p X (add n X)")
    fixed = "%check ok : p 2 (add n 2)\n%inputs 2"
    compile_proof(source, fixed)
    # Assignment rows align with the judgment they accompany.
    for separator in (" ", "\n  ", ".\n"):
        verify(source, fixed.replace("\n", separator), reject=True)
    verify(source, "%check bad : p 1 (add n 2)\n%inputs 1", reject=True)
    for suffix in ("", "%inputs 3", "%inputs 2 2"):
        verify(source, fixed.replace("%inputs 2", suffix), reject=True)
    source.write_text(wires + "%query p _ (add n _)")
    compile_proof(source, "%check bad : p 1 (add n 2)\n%inputs 2")

    # A numerically checked result may be written by value. When a
    # neutral parent exposes its children, every repeated use must fit.
    source.write_text("p : nat -> type\nok : p 6\n%query p (add X X)")
    compile_proof(source, "%check ok : p (add 2 4)\n%inputs 3")
    source.write_text("n : nat\np : nat -> nat -> type\nok : p 6 (add n 1)\n"
                      "%query p (add X X) (add n 1)")
    compile_proof(source, "%check ok : p (add 2 4) (add n 1)\n%inputs 3")
    source.write_text("n : nat\np : nat -> type\nok : p (add n 6)\n%query p (add n (add X X))")
    compile_proof(source, "%check ok : p (add n 6)\n%inputs 3")
    verify(source, "%check ok : p (add n (add 2 4))\n%inputs 3", reject=True)

    # A closed call can also be checked by value. Guessed inputs
    # and different applications with the same result are insufficient.
    closed_cost = prices + "g : nat -> type\nok : g 3\n%query g (add (cost red) 1)"
    source.write_text(closed_cost)
    graph = compile_proof(source, "%check ok : g 3")
    verify(source, run(no, "--proof-graph", source))
    verify(source, "%check ok : g (add (cost blue) 0)", reject=True)
    verify(source, "%check ok : g (mul (cost blue) 1)", reject=True)
    source.write_text(closed_cost.replace("blue => 3", "blue => 4"))
    verify(source, "%check ok : g 3")
    verify(source, graph, reject=True)

    # The name reify here designates an imported LF function. An
    # alias must keep its own spelling under a neutral operation.
    (root / "fees.no").write_text("reify : nat -> nat = x => x\nfee = reify\nn : nat")
    source.write_text("%import fees\n%open fees\np : nat -> type\n"
                      "ok : p (add n 1)\n%query p (add (fee n) 1)")
    compile_proof(source, "%check ok : p (add (fee n) 1)")
    verify(source, "%check ok : p (add (reify n) 1)", reject=True)
    verify(source, "%check ok : p (add n 1)", reject=True)

    source.write_text("n : nat\np : int -> type\na : p (int_add (of_nat n) (-2))\n"
                      "%query p (int_add (of_nat n) X)")
    signed = "%check a : p (int_add (of_nat n) (-2))\n%inputs -2"
    compile_proof(source, signed)
    verify(source, replace(signed, "%inputs -2", "%inputs 2"), reject=True)

    # A fully numeric key may depend on an earlier supplied field.
    source.write_text("""%data packet : type where
  pack : nat -> packet
read : packet -> nat = x => case x of
  pack n => n
p : nat -> nat -> type
a : p 1 2
%query p X (add (read (pack X)) 1)""")
    assert run(no, "--draw-answers", source).strip() == "p 1 2"
    verify(source, run(no, "--draw-answers", "--proof-graph", source))

    # A neutral add must follow the sort of the original binding.
    # Equality of the supplied numbers cannot narrow a signed field.
    for expr, number in [("(-0)", 0), ("i", 2), ("(sub 4 2)", 2), ("(of_nat 2)", 2)]:
        fields = f"{expr} (add n {number})"
        sig = f"n : nat\ni : int = 2\np : int -> nat -> type\nok : p {fields}\n"
        check = f"%check ok : p {fields}\n%inputs {number}"
        source.write_text(sig + "%query p X (add n _)")
        compile_proof(source, check)
        source.write_text(sig + "%query p X (add n X)")
        verify(source, check, reject=True)
    shared = ("n : nat\ni : int = 2\np : int -> int -> type\n"
              "ok : p (add n 2) (add n i)\n")
    check = "%check ok : p (add n 2) (add n i)"
    source.write_text(shared + "%query p (add n _) (add n _)")
    compile_proof(source, check + "\n%inputs 2 2")
    source.write_text(shared + "%query p (add n X) (add n X)")
    verify(source, check + "\n%inputs 2", reject=True)
    source.write_text(shared + "%query p (add n 2) (add n 2)")
    verify(source, check, reject=True)

    # A calculation may erase the argument after its type was checked.
    # Even when only the numeral survives, both sites need one domain.
    for domain in ("lt 0 1", "lt 1 2", "ne 0 1"):
        sig = (f"encode : ({domain}) -> nat = h => 2\np : (lt 0 1) -> nat -> type\n"
               "ok : p decide 3\n%query p X (add (encode X) 1)")
        source.write_text(sig)
        for rhs in ("3", "(add (encode decide) 1)"):
            verify(source, f"%check ok : p decide {rhs}", reject=domain != "lt 0 1")
    for domain in ("nat", "int"):
        source.write_text(f"hide : {domain} -> nat = x => 2\np : nat -> nat -> type\n"
                          "ok : p 2 3\n%query p (add X 0) (add (hide X) 1)")
        verify(source, "%check ok : p 2 3\n%inputs 2", reject=domain != "nat")

    for domain in ("nat", "int"):
        source.write_text(f"f : int -> nat = x => 2\ng : {domain} -> nat = x => 2\n"
                          "p : int -> nat -> nat -> type\nok : p 2 3 3\n"
                          "%query p (add X 0) (add (f X) 1) (add (g X) 1)")
        for rhs in ("3", "(add (f 2) 1)"):
            verify(source, f"%check ok : p 2 {rhs} 3\n%inputs 2", reject=domain != "int")

    # A nonnegative assignment alone leaves the input sort open. Recover
    # the actual argument domain even when the result hides the application.
    color = "color : type\nred : color\n"
    for decl, application in [
        (color + "f : color -> int -> nat = c x => 2", "f red X"),
        (color + "f : int -> color -> nat = x c => 2", "f X red"),
        ("f : (0 a : type) -> a -> nat = a x => 2", "f int X"),
        ("f : {0 a : type} -> a -> nat = a x => 2", "f {int} X"),
        ("%data packet : type where\n  pack : int -> packet\n"
         "read : packet -> nat = x => case x of\n  pack n => 2", "read (pack X)"),
        ("%use lists\nf : list int -> nat = xs => 2", "f [X]"),
    ]:
        query = f"%query p (add X 0) (add ({application}) 1)"
        compact = "%check ok : p 2 3\n%inputs 2"
        shown = application.replace("X", "(of_nat 2)")
        full = f"%check ok : p 2 (add ({shown}) 1)\n%inputs 2"
        source.write_text(f"{decl}\np : int -> nat -> type\nok : p 2 3\n{query}")
        compile_proof(source, compact)
        compile_proof(source, full)
        verify(source, run(no, "--proof", source))
        verify(source, run(no, "--draw-answers", "--proof-graph", source))
        source.write_text(f"{decl}\np : nat -> nat -> type\nok : p 2 3\n{query}")
        verify(source, compact, reject=True)
        verify(source, full, reject=True)

    # A compact number can omit an index forced by the checked type
    # of a later argument. The index itself need not be a number.
    keys = ("key : nat -> type\nr : key 2\ns : key 3\n"
            "cost : {0 n : nat} -> key n -> nat = n k => 2\n"
            "p : nat -> type\nok : p 3\n")
    compact = "%check ok : p 3"
    source.write_text(keys + "%query p (add (cost r) 1)")
    compile_proof(source, "%check ok : p (add (cost r) 1)")
    compile_proof(source, compact)
    verify(source, run(no, "--proof-graph", source))
    assert run(no, "--draw-answers", source).strip() == "p 3"
    for body, valid in [("key n", True), ("key 2", False)]:
        source.write_text(keys + f"f : {{0 n : nat}} -> {body} -> nat = n k => 2\n"
                          "%query p (add (f r) 1)")
        compile_proof(source, "%check ok : p (add (f {2} r) 1)")
        verify(source, compact, reject=not valid)
    # A value from another field pins both the argument and its type.
    # An unrelated sibling cannot change the same inferred index.
    family = keys + ("score : {0 n : nat} -> key n -> key n -> nat = n x y => 2\n"
                     "q : key 2 -> nat -> type\nhit : q r 3\n")
    for arg in ("r", "s"):
        source.write_text(family + f"%query q X (add (score X {arg}) 1)")
        verify(source, "%check hit : q r 3", reject=arg != "r")
    # The later sibling can fix a nested implicit, but two missing
    # indices alone supply no value. A calculated index must replay.
    for args, valid in [("item X", True), ("X item", True), ("item item", False)]:
        source.write_text(family + "item : {0 n : nat} -> key n\n"
                          f"%query q X (add (score {args}) 1)")
        verify(source, "%check hit : q r 3", reject=not valid)
    source.write_text(family + "mk : (0 n : nat) -> key n\n"
                      "%query q X (add (score (mk (add Y 1)) X) 1)")
    compile_proof(source, "%check hit : q r 3\n%inputs 1")
    verify(source, "%check hit : q r 3\n%inputs 2", reject=True)
    source.write_text(color + "f : {0 a : type} -> a -> nat = a x => 2\n"
                      "p : color -> nat -> type\nhit : p red 3\n%query p X (add (f X) 1)")
    compile_proof(source, "%check hit : p red 3")

    # An omitted type can follow from the checked red argument. Its
    # fresh parameter is not an additional data witness to enumerate.
    poly = (color + "blue : color\nf : {0 a : type} -> a -> nat = a x => 2\n"
            "p : nat -> type\nok : p 3\n")
    source.write_text(poly + "%query p (add (f red) 1)")
    compile_proof(source, run(no, "--proof", source))
    verify(source, run(no, "--proof-graph", source))
    assert run(no, "--draw-answers", source).strip() == "p 3"

    # An operation can fix the omitted type even when its value is
    # positive. A later tag can require widening an earlier natural.
    unary = "f : {0 a : type} -> a -> nat = a x => 0\nn : nat = 2\n"
    tagged = ("tag : type -> type\nn : nat = 2\ni : tag int\n"
              "f : {0 a : type} -> a -> tag a -> nat = a x y => 0\n")
    goal = "p : nat -> type\nok : p 1\n%query p (add (f {}) 1)"
    for decl, args in [(unary, "n"), (tagged, "2 i"), (unary, "(sub 0 1)"),
                       (unary, "(sub 3 1)"), (tagged, "n i")]:
        source.write_text(decl + goal.format(args))
        assert run(no, source).strip() == "p 1"
        graph = compile_proof(source, "%check ok : p 1")
        verify(source, run(no, "--proof", source))
        assert run(no, "--proof-graph", source) == graph
        assert run(no, "--draw-answers", "--proof-graph", source) == graph

    # A numeral alone is ambiguous. An int cannot narrow to nat.
    narrow = tagged + "s : int = 2\nj : tag nat\n"
    for decl, args in [(unary, "2"), (narrow, "s j"), (narrow, "(sub 3 1) j")]:
        source.write_text(decl + goal.format(args))
        verify(source, "%check ok : p 1", reject=True)
        run(no, "--proof-graph", source, reject=True)

    # A negative trailer fixes a later sum's sort even when an earlier
    # operand starts inference first. The sum itself is zero.
    for a, b in [("(-1)", "(add X 1)"), ("(add X 1)", "(-1)")]:
        source.write_text(unary + "p : int -> nat -> nat -> type\nok : p (-1) 1 1\n"
                          f"%query p (add X 0) (add (f {a}) 1) (add (f {b}) 1)")
        graph = compile_proof(source, "%check ok : p (-1) 1 1\n%inputs -1")
        assert run(no, "--proof-graph", source) == graph

    # A named natural can widen. A shared variable keeps one exact type.
    source.write_text(tagged + "p : nat -> nat -> type\nok : p 2 1\n"
                      "%query p X (add (f X i) 1)")
    verify(source, "%check ok : p 2 1", reject=True)

    # Inference must preserve both answer order and weighted bit intervals.
    choices = ("p : nat -> nat -> type\none : p 1 5\ntwo : p 1 3\nthree : p 1 4\n"
               "%query all p (add (f {}) 1) _")
    for decl, supplied, inferred in [(unary, "{int} (sub 0 1)", "(sub 0 1)"),
                                     (tagged, "{int} (of_nat n) i", "n i")]:
        source.write_text(decl + choices.format(supplied))
        weighted = ("--draw", "--weight", "one=2")
        draws = run(no, *weighted, source)
        answers = run(no, "--draw-answers", source)
        assert len(draws.splitlines()) == len(answers.splitlines()) == 3
        source.write_text(decl + choices.format(inferred))
        assert run(no, *weighted, source) == draws
        assert run(no, "--draw-answers", source) == answers

    # The same operation can also hide a real choice and use a
    # nonnegative signed input. Replay still needs both assignments.
    source.write_text(poly + "get : {0 a : type} -> a -> int -> nat = a x y => 2\n"
                      "erase : color -> nat = c => 1\nq : int -> nat -> type\nhit : q 2 3\n"
                      "%query q (add Y 0) (add (get red Y) (erase X))")
    answer = run(no, "--draw-answers", "--proof", source)
    compile_proof(source, answer)
    verify(source, replace(answer, "%inputs 2", "%inputs 3"), reject=True)
    verify(source, "%check hit : q 2 3\n%inputs 2", reject=True)

    # A free data index without a forcing equation is still chosen.
    source.write_text(poly + "h : {0 i : color} -> color -> nat = i c => 2\n"
                      "%query p (add (h red) 1)")
    verify(source, run(no, "--proof-graph", source))
    source.write_text(source.read_text().replace("%query ", "%query all "))
    paths = run(no, "--bit-depth", "10", source).splitlines()
    assert len(paths) == 2 and all(line.endswith(" p 3") for line in paths)

    # The same input can be pinned in a different operation, in either order.
    for first, second in (("f", "g"), ("g", "f")):
        source.write_text("f : {0 a : type} -> a -> nat = a x => 2\n"
                          "g : int -> nat = x => 2\np : int -> nat -> nat -> type\n"
                          f"ok : p 2 3 3\n%query p (add X 0) (add ({first} X) 1) (add ({second} X) 1)")
        verify(source, "%check ok : p 2 3 3\n%inputs 2")

    # Here the hidden type has no unique source. The displayed call
    # supplies it, whereas the arithmetic input and result alone cannot.
    source.write_text("f : {0 a : type} -> a -> nat = a x => 2\n"
                      "p : int -> nat -> type\nok : p 2 3\n"
                      "%query p (add X 0) (add (f X) 1)")
    compile_proof(source, "%check ok : p 2 (add (f {int} 2) 1)\n%inputs 2")
    verify(source, "%check ok : p 2 3\n%inputs 2", reject=True)

    # An arithmetic result can hide the only occurrence of a data
    # witness. Ordinary and paid readback both need the actual binding.
    paint = """%data color : type where
  red : color
  blue : color
cost : color -> nat = c => case c of
  red => 0
  blue => 1
price = cost
erase : color -> nat = c => 0
pair : nat -> nat -> type
ok : pair 1 1
"""
    price = "(add (price X) 1)"
    source.write_text(paint + f"%query pair {price} {price}")
    assert run(no, source).strip() == "pair 1 1"
    compile_proof(source, run(no, "--proof", source))
    verify(source, run(no, "--draw-answers", "--proof-graph", source))
    verify(source, "%check ok : pair 1 1", reject=True)
    verify(source, "%check ok : pair (add (price blue) 1) 1", reject=True)
    source.write_text(paint + "diff : pair 1 2\n" + f"%query all pair {price} {price}".replace("X", "_"))
    assert set(run(no, source).splitlines()) == {"pair 1 1", "pair 1 2"}

    # The subject red is fixed. Reading the case still needs a
    # separate color for its unused parameter. Written variables
    # share that choice, omitted arguments are fresh at each call.
    cases = paint + "h : {0 c : color} -> color -> nat = c x => cost x\n"
    for argument, count in (("red", 4), ("{C} red", 2), ("{blue} red", 1)):
        item = f"(add (h {argument}) 1)"
        program = cases + f"%query pair {item} {item}"
        source.write_text(program)
        verify(source, run(no, "--proof-graph", source))
        source.write_text(program.replace("%query ", "%query all "))
        assert run(no, source).splitlines() == ["pair 1 1"] * count
        paths = run(no, "--bit-depth", "12", source).splitlines()
        assert len(paths) == count and all(path.endswith(" pair 1 1") for path in paths)
        assert run(no, "--draw-answers", source).splitlines() == ["pair 1 1"]

    # Either color is a valid witness when the function ignores its
    # argument. Both displays still bind one shared variable.
    slot = "(add (erase X) 1)"
    erased = paint + f"%query pair {slot} {slot}"
    source.write_text(erased)
    evidence = [run(no, "--bits", bit, "--proof", source) for bit in ("0", "1")]
    for claim in evidence:
        compile_proof(source, claim)
    verify(source, "%check ok : pair (add (erase red) 1) (add (erase blue) 1)", reject=True)
    for color in ("red", "blue"):
        source.write_text(erased.replace("X", color))
        accepted = 0
        for claim in evidence:
            cert.write_text(claim)
            accepted += invoke(checker, "--verify-proof", cert, source).returncode == 0
        assert accepted == 1
    source.write_text(erased.replace("%query ", "%query all "))
    assert run(no, "--draw-answers", source).splitlines() == ["pair 1 1"]

    source.write_text(paint + "p : int -> int -> type\nsigned : p 2 2\n"
                      "%query p Y (add (cost X) Y)")
    compile_proof(source, run(no, "--proof", source))
    verify(source, run(no, "--draw-answers", "--proof-graph", source))

    # Widening must survive a compact child whose positive value
    # is visibly signed only through an alias in a sibling field.
    source.write_text(paint + "s : type = int\np : s -> s -> type\nsigned : p 2 3\n"
                      "%query p Y (mul (cost X) (add Y 1))")
    answer = run(no, "--proof", source)
    compile_proof(source, answer)
    verify(source, replace(answer, "%inputs 2", "%inputs 3"), reject=True)
    verify(source, run(no, "--draw-answers", "--proof-graph", source))

    # An open family with non-nullary inhabitants cannot be covered
    # by choosing only the directly visible constants.
    source.write_text(erased.replace("%query", "more : color -> color\n%query"))
    assert run(no, source).strip() == "unresolved"
    for args in (("--proof",), ("--proof-graph",), ("--draw-answers",)):
        run(no, *args, source, reject=True)

    # Bind the actual source calculation and the arithmetic input reference.
    # Swapping addition operands preserves this value but changes the graph.
    computed=pair_query+"(X+1) (X*X)"
    source.write_text(computed)
    proof=run(no,"--proof",source)
    assignment=compile_proof(source,proof)
    assert run(no, "--proof-graph", source) == assignment
    verify(source,replace(assignment,"int 2\n","int 3\n"),reject=True)
    verify(source,replace(assignment,"int 2\n","num 2\n"),reject=True)
    verify(source,assignment[:assignment.rindex("input ")],reject=True)
    source.write_text(computed.replace("X+1","1+X"))
    verify(source,proof)
    verify(source,assignment,reject=True)
    # Multiplication by zero hides the value from the result. The cast
    # still requires a nonnegative operand in both witness formats.
    source.write_text("p : int -> type\na : p 0\n%query p (int_mul (of_nat X) 0)")
    zero="%check a : p 0\n%inputs 7"
    unseen=compile_proof(source,zero)
    for bad in ("-7","--7","7 0"):
        verify(source,zero.replace("7",bad),reject=True)
        verify(source,replace(unseen,"int 7\n",f"int {bad}\n"),reject=True)
    source.write_text(source.read_text().replace("(of_nat X)","X"))
    verify(source,zero.replace("7","-7"))
    named="z : int = 0\np : int -> type\na : p 3\n%query p (z+3)"
    source.write_text(named)
    direct=run(no,"--proof",source)
    closed=compile_proof(source,direct)
    source.write_text(named.replace("= 0","= sub 1 1"))
    verify(source,direct)
    verify(source,closed,reject=True)
    # Source-visible definitions can reduce through a private import,
    # while a source reference to that same private name must fail.
    base.write_text("value : int = 0")
    lib.write_text("%import base\nexposed : int = base::value")
    imported="%import lib\np : int -> type\na : p 3\n%query p (lib::exposed+3)"
    source.write_text(imported)
    closed=compile_proof(source,run(no,"--proof",source))
    source.write_text(imported.replace("lib::exposed","base::value"))
    verify(source,direct,reject=True)
    verify(source,closed,reject=True)

    # Both injections inhabit the dual type. Only the left injection
    # commutes with the cut against this particular forward map.
    source.write_text("alpha : type\nf : alpha & alpha -o alpha = x => fst x\n%contra dual = f")
    dual = compile_proof(source, "dual = n => inl n")
    verify(source, replace(dual, "\ninl ", "\ninr "), reject=True)

    adjunction = examples / "adjunction.no"
    compile_proof(adjunction, run(no, "--proof", adjunction))
    verify(adjunction, "reject = a n => inr n", reject=True)

    source.write_text("%synth id : (0 a : type) -> a -o a\n%synth next : nat")
    chain = compile_proof(source, "id = a x => x\nnext = id nat 3")
    verify(source, chain[:chain.rindex("\nbind ") + 1], reject=True)

    source.write_text(identity)
    for bad in (once + once, once + "num 0\n", replace(once, "NO-LF-1", "NO-LF-2"),
                replace(once, "var 0", "var 1"), replace(once, "var 0", "var " + "9"*80),
                replace(once, "lam ", "lam 900000"), replace(once, "bind use ", "bind fake ")):
        verify(source, bad, reject=True)
    cert.write_text(once)
    for tool in (checker, no):
        run(tool, "--verify-proof", cert, "--steps", "0", source, reject=True)
        run(tool, "--verify-proof", cert, "--compile-proof", cert, source, reject=True)
        run(tool, "--compile-proof", cert, "--help", source, reject=True)
    cert.write_text("use = x => 0")
    for tool in (checker, no):
        run(tool, "--compile-proof", cert, source, reject=True)

    # The same three witnesses check as text and as a shared graph.
    recurrence = examples / "recurrence.no"
    terms = run(no, "--proof", recurrence)
    graph = compile_proof(recurrence, terms)
    assert run(no, "--proof-graph", recurrence) == graph
    for relation in ("fib", "reduced"):
        source.write_text(replace(recurrence.read_text(),
                                  f"{relation} 10000 _", f"{relation} 10000 0"))
        for data in (terms, graph):
            verify(source, data, reject=True)

    # Build a long path directly in the wire format. No parser recursion
    # is needed to create this input, so its depth is the reader's concern.
    source.write_text("%synth goal : nat")
    lines = compile_proof(source, "goal = add 0 0").splitlines()
    tag, name, ty, value = lines.pop().split()
    app, add_zero, _ = lines[-1].split()
    for n in range(1, 4097):
        lines.append(f"{app} {add_zero} {value}")
        value = len(lines) - 2  # Header, then zero-based nodes.
        if n in (128, 4096):
            dag = "\n".join([*lines, f"{tag} {name} {ty} {value}", ""])
            verify(source, dag, reject=n == 4096)

print("Explicit LF: canonical evidence, linear use, imports, bounds and changed goals passed")
