"""Recover a signed LF judgment from the same opening the proof verifier reads."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 5:
    raise SystemExit("Usage: python3 tests/signed.py NO NO_REPLAY NO_LEAN NO_CHECK")
no, replay, lean, check = (Path(arg).resolve() for arg in sys.argv[1:])
example = Path(__file__).resolve().parents[1] / "examples" / "signed.no"


def run(*args, reject=False):
    p = subprocess.run(args, capture_output=True, text=True, timeout=30)
    if reject:
        assert p.returncode == (2 if args[0] in (no, check) else 1) and not p.stdout, p
    else:
        assert p.returncode == 0, p
    return p.stdout


def values(source, bits, answer, reject=False):
    candidate.write_text("$values " + " ".join(map(str, answer)) + "\n")
    return run(lean, "--signed-values", bits, source, candidate, reject=reject)


def prove(folder, source, bits, name, answer, inputs=()):
    folder.mkdir()
    plan, full, boundary, nonce, proof, cert = (
        folder / file for file in ("plan", "full", "boundary", "nonce", "proof", "cert"))
    plan.write_text(run(lean, "--signed-plan", bits, source))
    full.write_text(values(source, bits, answer + inputs))
    boundary.write_text(run(replay, "--boundary", plan, full))
    root = run(replay, "--commit", plan, boundary, nonce).strip()
    statement = run(replay, "--prove-fri", root, plan, full, nonce, proof).strip()
    graph = folder / "graph"
    for record in full, boundary:
        run(replay, "--verify-projection", root, plan, record, nonce, statement, proof)
        claim = run(lean, "--link-signed", bits, source, plan, record)
        expected = [f"%check decide : ({name} {' '.join(map(str, answer))})."]
        if inputs:
            expected.append(f"%inputs {' '.join(map(str, inputs))}.")
        assert claim.splitlines() == expected, claim
        cert.write_text(claim)
        for verifier in no, check:
            run(verifier, "--verify-proof", cert, source)
        if record == full:
            graph.write_text(run(check, "--compile-proof", cert, source))
            run(check, "--verify-proof", graph, source)
            assert run(lean, "--signed-values", bits, source, graph) == full.read_text()
        assert run(lean, "--link-signed", bits, source, plan, record, graph) == claim
    return plan, boundary, (root, full, nonce, statement, proof)


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    candidate, source = work / "answer", work / "case.no"
    # A shadowed binder still occupies its original query column.
    # Both source readers must agree with the Rust plan on the live one.
    source.write_text("dupe:nat->nat->type=x x=>lt x 2.%query dupe 7 _.")
    natural = work / "natural"
    natural.write_text(run(no, "--air", "16", source))
    for y in [1, 2]:
        values(source, "8", (7, y), reject=y == 2)
        run(lean, "--relation-values", source, natural, candidate, reject=y == 2)

    # The public inputs fix a center and scale factor. Either side of
    # zero is admissible, but only the selected record opens a given root.
    name, *args = run(no, example).split()
    chosen = tuple(int(s.strip("()")) for s in args)
    assert name == "scale" and chosen in {
        (-3, x, 2, -3 + 2*(x+3)) for x in range(-5, 3) if x != -3
    }
    external = (-3, -5, 2, -7) if chosen[1] >= 0 else (-3, 2, 2, 7)
    plan, short, first = prove(work / "solver", example, "8", name, chosen)
    other, second, _ = prove(work / "external", example, "8", name, external)
    assert plan.read_bytes() == other.read_bytes()
    # Each graph checks against this query. The record fixes which
    # accepted answer must appear in the graph.
    run(lean, "--link-signed", "8", example, plan, short, work / "external" / "graph", reject=True)
    root, full, nonce, statement, proof = first
    run(replay, "--verify-projection", root, plan, second, nonce, statement, proof, reject=True)
    run(lean, "--link-signed", "16", example, plan, short, reject=True)
    source.write_text(example.read_text().replace("(-3)", "(-4)"))
    run(lean, "--link-signed", "8", source, plan, short, reject=True)
    for bad in [(-3, -5, 2, 7), (-3, -3, 2, -3), (-3, -5, 1, -5),
                (-3, -6, 2, -9), (-3, -5, 2), (-3, -5, 2, -7, 0)]:
        values(example, "8", bad, reject=True)

    # A changed scratch value must fail the exact source link on its own.
    fields = full.read_text().split()
    fields[-1] = str(int(fields[-1]) ^ 1)
    full.write_text(" ".join(fields) + "\n")
    run(lean, "--link-signed", "8", example, plan, full, reject=True)

    product = "times : int -> int -> int -> type = x y z => not (ne (mul x y) z).\n"
    source.write_text(product + "%query times _ _ _.\n")
    for width in (8, 256):
        bits = str(width)
        b = 1 << (width - 1)
        ring, opened, _ = prove(work / bits, source, bits, "times", (-b, 1, -b))
        # Both occurrences share a negative literal. Flipping its sign
        # leaves the product equation true but changes the opened tuple.
        graph = work / bits / "graph"
        graph.write_text(graph.read_text().replace(f"int {-b}\n", f"int {b}\n"))
        run(check, "--verify-proof", graph, source)
        run(lean, "--signed-values", bits, source, graph, reject=True)
        run(lean, "--link-signed", bits, source, ring, opened, graph, reject=True)
        values(source, bits, (-b + 1, -1, b - 1))
        values(source, bits, (b - 1, 1, b - 1))
        for bad in [(-b, -1, b), (-b, -1, -b), (-b - 1, 0, 0), (b, 0, 0)]:
            values(source, bits, bad, reject=True)

    source.write_text(product + "%query times A A _.\n")
    values(source, "8", (-7, -7, 49))
    values(source, "8", (7, -7, -49), reject=True)
    # The two additions share an address after identifying X. Both
    # wrong-coordinate tuples satisfy the formula in isolation.
    source.write_text("square : int -> int -> nat -> int -> type = x y n z => "
                      "not (lt x y) & lt (add x n) z & ne (add y n) z & "
                      "not (ne (mul (add x n) (add y n)) z). %query square X X 1 _.")
    prove(work / "shared", source, "8", "square", (2, 2, 1, 9))
    for bad in [(3, 2, 1, 12), (2, 2, 2, 16), (2, 2, 1, 8), (2, 2, 1, 9, 0)]:
        values(source, "8", bad, reject=True)

    # The answer is unchanged under all these edits. Declaration casts
    # and the caller's repeated variables are significant even when their
    # integer values agree. Bound variable names are irrelevant.
    point = ("point : int -> int -> nat -> nat -> type = x y n z => "
             "lt n 2 & not (lt x y) & not (ne y (of_nat (add n z))). "
             "%query point A A _ 0.")
    source.write_text(point)
    folder = work / "point"
    plan, short, _ = prove(folder, source, "8", "point", (0, 0, 0, 0))
    graph, cert = folder / "graph", folder / "cert"
    original = graph.read_text()
    link = (lean, "--link-signed", "8", source, plan, short)
    claim = run(*link)
    source.write_text(point.replace("x y n z", "a b n z").replace("lt x y", "lt a b")
                      .replace("ne y", "ne b").replace("A A", "B B"))
    run(check, "--verify-proof", graph, source)
    assert run(*link, graph) == claim
    # Keep the same typed graph under alpha-renaming, including names
    # that are globals in the surrounding language. Arrows are indivisible.
    renamed = ("point:int->int->nat->nat->type=mul end nat of=>lt nat 2&"
               "not(lt mul end)&not(ne end(of_nat(add nat of))).%query point B B _ 0.")
    source.write_text(renamed)
    run(check, "--verify-proof", graph, source)
    assert run(*link, graph) == claim
    for bad in [renamed.replace("=>", "= >"), renamed.replace("=>", "=# comment\n>"),
                renamed.replace("mul", "lt"), renamed.replace("mul", "add")]:
        source.write_text(bad)
        run(check, "--verify-proof", graph, source, reject=True)
        run(*link, graph, reject=True)
    source.write_text(point)
    # Signed zero is also a genuine int literal. Positive numeral syntax
    # in an int argument elaborates to an application of of_nat.
    for tuple_text in ("-0 -0 0 0", "0 (sub 1 1) (add 0 0) 0"):
        cert.write_text(f"%check decide : (point {tuple_text}).")
        graph.write_text(run(check, "--compile-proof", cert, source))
        assert run(*link, graph) == claim

    def reject_graph(text):
        assert text != original
        graph.write_text(text)
        run(check, "--verify-proof", graph, source, reject=True)
        run(lean, "--signed-values", "8", source, graph, reject=True)
        run(*link, graph, reject=True)

    variant = work / "variant.no"
    for old, new in [("lt n 2", "int_lt n 2"), ("of_nat (add n z)", "int_add n z"),
                     ("point", "other"), ("lt x y", "lt y x"), ("A A _ 0", "A B _ 0"),
                     ("A A _ 0", "A A 0 _"), ("add n z", "mul n z")]:
        variant.write_text(point.replace(old, new))
        cert.write_text(claim.replace(old, new))
        reject_graph(run(check, "--compile-proof", cert, variant))
    for old, new in [("\nnum 0\n", "\nint 0\n"), ("\nvar 1\n", "\nvar 4\n"),
                     ("\narrow w ", "\narrow 1 "), ("\ndecide\n", "\n"),
                     ("\nquery ", "\ntype\nquery "), ("\nquery ", "\nnum 4\nquery ")]:
        reject_graph(original.replace(old, new, 1))
    reject_graph("".join(line for line in original.splitlines(True) if not line.startswith("not ")))
    reject_graph(original + "decide\n")
    assert run(*link) == claim

    # Parentheses preserve the sign of a source literal. Replacing
    # signed zero by natural zero changes only the typed declaration.
    signed = "origin : nat -> type = x => not (lt x (-0)). %query origin _."
    source.write_text(signed)
    folder = work / "origin"
    ring, opened, _ = prove(folder, source, "8", "origin", (0,))
    graph = folder / "graph"
    source.write_text(signed.replace("(-0)", "-0"))
    link = (lean, "--link-signed", "8", source, ring, opened)
    assert run(*link, graph) == run(*link)
    source.write_text(signed.replace("(-0)", "0"))
    run(*link)
    run(check, "--verify-proof", graph, source, reject=True)
    run(*link, graph, reject=True)

    # Two witnesses give the same LF answer. Each valid graph must
    # open only the record carrying its own hidden input.
    square = "square : int -> type = z => lt z 10. %query square (int_mul X X)."
    source.write_text(square)
    positive = prove(work / "positive", source, "8", "square", (4,), (2,))
    negative = prove(work / "negative", source, "8", "square", (4,), (-2,))
    assert positive[0].read_bytes() == negative[0].read_bytes()
    for (ring, compact, (_, full, _, _, _)), wrong in ((positive, "negative"), (negative, "positive")):
        for record in full, compact:
            run(lean, "--link-signed", "8", source, ring, record, work / wrong / "graph", reject=True)
    for bad in [(4,), (4, 3), (4, -2, 2), (5, 2)]:
        values(source, "8", bad, reject=True)

    # A occurs directly first, but enters arithmetic only after Y and Z.
    # It still owns the first input and agrees with the direct coordinate.
    mix = ("mix : nat -> int -> int -> int -> type = a b c d => lt a 6 & ne c 0. "
           "%query mix A (Y+Z) (sub Z A) (int_add (of_nat A) Y).")
    source.write_text(mix)
    folder = work / "mix"
    answer, inputs = (4, 5, -1, 6), (4, 2, 3)
    plan, short, _ = prove(folder, source, "8", "mix", answer, inputs)
    for row in [answer + (2, 3, 4), answer + (4, 3, 2), (3,) + answer[1:] + inputs]:
        values(source, "8", row, reject=True)
    link = (lean, "--link-signed", "8", source, plan, short)
    graph = folder / "graph"
    original = graph.read_text()
    rows = original.splitlines(True)
    first, second, _ = (line for line in rows if line.startswith("input "))
    reject_graph(original.replace(first + second, second + first))
    reject_graph(original.replace(first, ""))
    reject_graph(original + first)
    reject_graph(original.replace("int 4\n", "num 4\n"))
    # Swapping the two addends preserves every numeric equation, but
    # query rows still describe the source computation in operand order.
    variant.write_text(mix.replace("int_add (of_nat A) Y", "int_add Y (of_nat A)"))
    reject_graph(run(check, "--compile-proof", folder / "cert", variant))

    # Even a positive value bound directly at int stays signed. It
    # cannot also supply a natural operand or be narrowed under a cast.
    source.write_text("split : int -> nat -> type = x y => lt x y. %query split X (X+1).")
    values(source, "8", (2, 3, 2), reject=True)
    source.write_text("split : int -> int -> type = x y => lt x y. "
                      "%query split X (int_add (of_nat X) 1).")
    values(source, "8", (2, 3, 2), reject=True)

    # A zero factor hides a negative input from the answer. The cast
    # checks the input itself even though multiplication discards it.
    zero = "keep : int -> type = z => not (ne z 0). %query keep "
    source.write_text(zero + "(int_mul (of_nat X) 0).")
    values(source, "8", (0, 7))
    values(source, "8", (0, -7), reject=True)
    source.write_text(zero + "(int_mul X (-0)).")
    prove(work / "zero", source, "8", "keep", (0,), (-7,))
    values(source, "8", (0, 128), reject=True)
    source.write_text(zero + "(-0).")
    plan, short, _ = prove(work / "pin", source, "8", "keep", (0,))
    link = (lean, "--link-signed", "8", source, plan, short)
    graph = work / "pin" / "graph"
    original = graph.read_text()
    reject_graph(original.replace("query (keep -0)", "query (keep 0)"))

    # Repeating an expression shares its witness. Two underscores stay
    # distinct even when they point at the same literal in the graph.
    duo = "duo : int -> int -> type = a b => not (ne a b). %query duo "
    source.write_text(duo + "(X+1) (add X 1).")
    values(source, "8", (2, 2, 1))
    values(source, "8", (2, 2, 1, 1), reject=True)
    source.write_text(duo + "(_+1) (_+1).")
    prove(work / "fresh", source, "8", "duo", (2, 2), (1, 1))
    values(source, "8", (2, 2, 1), reject=True)
    source.write_text("one : nat -> type = x => lt x 10. %query one (X+1).")
    values(source, "8", (1, 0))
    values(source, "8", (0, -1), reject=True)
    # An explicit cast needs no separate input unless its operand is
    # part of an arithmetic query. Both uses here share one natural.
    pair = "pair : nat -> int -> type = a b => not (ne a b). %query pair "
    source.write_text(pair + "X (of_nat X).")
    prove(work / "direct", source, "8", "pair", (3, 3))
    source.write_text(pair + "(X+1) (of_nat (X+1)).")
    prove(work / "cast", source, "8", "pair", (3, 3), (2,))
    values(source, "8", (3, 4, 2), reject=True)
    # One computed result can feed both sorts. Each occurrence still
    # checks its own domain, regardless of which argument comes first.
    for first, second in (("nat", "int"), ("int", "nat")):
        source.write_text(f"pair : {first} -> {second} -> type = a b => not (ne a b). "
                          "%query pair (X+1) (add X 1).")
        prove(work / first, source, "8", "pair", (3, 3), (2,))
        values(source, "8", (0, 0, -1), reject=True)

    source.write_text("same : nat -> int -> type = n i => not (ne (of_nat n) i). %query same _ _.\n")
    values(source, "8", (0, 0))
    values(source, "8", (-1, -1), reject=True)
    # An equal numerical value alone cannot identify different LF types.
    source.write_text(source.read_text().replace("same _ _", "same X X"))
    run(lean, "--signed-plan", "8", source, reject=True)
    source.write_text("bad : int -> type = x => ne (of_nat x) 0. %query bad 1.\n")
    run(lean, "--signed-plan", "8", source, reject=True)
    # A reversed commutative expression reuses the first result, even
    # across a cast. Keep the complete source formula in the LF graph.
    shared = ("reuse : int -> nat -> int -> type = x y z => "
              "ne (mul x y) z & lt (add x y) z")
    extra = " & ne z (mul (of_nat y) x) & lt (int_add (of_nat y) x) z"
    query = ". %query reuse _ _ _."
    source.write_text(shared+query)
    control = run(lean, "--signed-plan", "8", source)
    vector = (-4, 2, 5)
    baseline = values(source, "8", vector)
    source.write_text(shared+extra+query)
    reuse = work / "reuse"
    reduced, compact, (_, complete, _, _, _) = prove(reuse, source, "8", "reuse", vector)
    assert reduced.read_text() == control
    assert complete.read_text() == baseline
    source.write_text(shared+query)
    run(lean, "--link-signed", "8", source, reduced, compact, reuse / "graph", reject=True)
    source.write_text(shared+extra+query)
    values(source, "8", (-4, -2, 5), reject=True)

    # A shared offset preserves order. Moving the variables to the
    # subtrahend side of a difference reverses order.
    def shifted(atom):
        source.write_text("offset : int -> int -> int -> type = x y w => " + atom +
                          ". %query offset _ _ _.")

    for left, right in [("add w x", "add y w"), ("sub x w", "sub y w"),
                       ("sub w y", "sub w x")]:
        guard = f"lt ({left}) ({right})"
        shifted(guard)
        ring = run(lean, "--signed-plan", "8", source)
        shifted(guard + " & ne y x & not (lt y x)")
        assert run(lean, "--signed-plan", "8", source) == ring
        values(source, "8", (-4, 2, 5))
        values(source, "8", (2, -4, 5), reject=True)
        values(source, "8", (1, 1, 5), reject=True)
    # Equal offsets never excuse an out-of-range intermediate.
    shifted("lt (sub w y) (sub w x)")
    values(source, "8", (-128, 0, 0), reject=True)
    values(source, "16", (-128, 0, 0))
    shifted("ne (sub x y) (sub y x)")
    values(source, "8", (-1, 2, 0))
    values(source, "8", (2, 2, 0), reject=True)

    # The result fits but an intermediate does not.
    source.write_text("cancel : int -> type = x => not (ne (sub (add x 1) 1) x). %query cancel _.\n")
    values(source, "8", (126,))
    values(source, "8", (127,), reject=True)
    values(source, "16", (127,))
    for bits in ("0", "9", "264"):
        run(lean, "--signed-plan", bits, source, reject=True)

    # Both completions agree on a visible x. The first multiplies by
    # two before cancellation. The second has only a unit factor.
    source.write_text("times : nat -> nat -> type = x y => lt x 2 & lt y 2 & "
                      "not (ne (sub (mul (sub 2 y) 64) (mul (sub 2 y) 64)) 0). "
                      "%query times _ _.")
    for x in (0, 1):
        for y in (0, 1):
            values(source, "8", (x, y), reject=(y == 0))
            values(source, "16", (x, y))
    # An unused argument still crosses the signed boundary and must fit.
    source.write_text("extra : nat -> int -> type = n i => lt n 3. %query extra 0 (-129).")
    run(lean, "--signed-plan", "8", source, reject=True)
    values(source, "16", (0, -129))

print("Signed arithmetic: both endpoints, aliases, widening, overflow, full and compact proofs")
