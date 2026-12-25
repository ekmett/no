"""Check separator projections and all witness multiplicities against enumeration."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Usage: python3 tests/separator.py NO [NO_LEAN] (without -O)")
no = Path(sys.argv[1]).resolve()
lean = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None


def run(*args, reject=False):
    p = subprocess.run(args, text=True, capture_output=True, cwd=root, timeout=15)
    failure = 1 if args[0] == lean else 2
    assert p.returncode == (failure if reject else 0), (args, p, source.read_text())
    if reject:
        assert not p.stdout and p.stderr, p
    return p


def stats(line):
    return {k: int(v) for k, v in (item.split("=", 1) for item in line.split() if "=" in item)}


def separate(arg, *, bits=16, reject=False, options=()):
    p = run(no, *options, "--separator", str(bits), str(arg), source, reject=reject)
    if reject:
        return p.stderr
    report = stats(p.stderr)
    assert p.stdout, p
    rows = [] if p.stdout == "no_answer\n" else p.stdout.splitlines()
    assert all(row.startswith("$values ") for row in rows), p
    assert report["witnesses"] == len(rows) == len(set(rows)), p
    if rows and lean:
        plan.write_text(run(no, "--air", str(bits), source).stdout)
        answer.write_text(p.stdout)
        run(lean, plan, answer)
    return rows, report


def reference(pitch, width, shift, holes, origin=0):
    # Derive the exact reference directly from the original relation.
    # Enumerate even the lane whose reversal determines its partner.
    return [
        (shift, origin + pitch*i + u, i, u, j, v, w)
        for i, j in product(range(4), repeat=2)
        if not (holes and (i == 2 or j == 1))
        for u, v, w in product(range(width), repeat=3)
        if v+w == width-1 and pitch*i+u == pitch*j+w+shift
    ]


def compare(rows, assignments):
    assert len(rows) == len(assignments), (source.read_text(), assignments, rows)
    assert len(set(rows)) == len(rows) and all(row.startswith("$values ") for row in rows), rows
    if lean and assignments:
        # Recover each record from its source-level tuple. This avoids
        # baking the compiler's order of auxiliary wires into the oracle.
        records = []
        for xs in assignments:
            answer.write_text("$values " + " ".join(map(str, xs)) + "\n")
            records.append(run(lean, "--relation-values", source, plan, answer).stdout.strip())
        assert sorted(rows) == sorted(records), (rows, records)


def family(pitch, width, shift, holes, origin=0, reverse=False, shared=False):
    guards = [f"not (lt {x} 0) & not (lt {n} {x})"
              for x, n in zip("iujvw", (3, width-1, 3, width-1, width-1))]
    if holes:
        guards += ["ne i 2", "ne j 1"]
    left = f"(add (mul {pitch} i) u)"
    right = f"(add (add (mul j {pitch}) w) k)"
    if origin:
        left = f"(add {origin} {left})"
        right = f"(add {right} {origin})"
    guards += [f"not (ne (add v w) {width-1})", f"not (ne {left} s)", f"not (ne {right} s)"]
    if reverse:
        guards.reverse()
    indices = "I _ I" if shared else "_ _ _"
    source.write_text("meet : " + "nat -> "*7 + "type = k s i u j v w =>\n" +
                      " &\n".join(guards) + f".\n%query meet {shift} _ {indices} _ _.\n")


def tiled(pitch, width, shift, holes, *, origin=0, reverse=False):
    family(pitch, width, shift, holes, origin, reverse)
    bits = 320 if origin.bit_length() > 16 else 16
    rows, counters = separate(2, bits=bits)
    assignments = reference(pitch, width, shift, holes, origin)
    compare(rows, assignments)
    b, m, e = (counters[k] for k in ("interval", "residues", "exclusions"))
    addresses = {row[1] for row in assignments}
    assert b >= m >= e >= len(addresses), (counters, assignments)
    # For disjoint tiles in one short span each address determines its
    # private coordinate pair. Dropping an excluded tile is then exact.
    if pitch >= width and 3*pitch+width <= 64:
        # Each value in this hull has a distinct residue. The reduced
        # mask is therefore exact, including every excluded tile.
        span = max(addresses)-min(addresses)+1 if addresses else 0
        assert (b, m, e) == (span, len(addresses), len(addresses)), (shift, holes, counters)
    return b, m, e


def batch(text, *, cut=2, cold=False, reject=False, bits=16):
    cases.write_text(text)
    return run(no, "--separator", str(bits), str(cut), *(["--cold"] if cold else []),
               "--cases", cases, source, reject=reject)


def auto_batch(text, forbidden, expected):
    reports, _, rows = replay(text, "auto")
    assert [s["witnesses"] for s in reports] == expected
    plans = {(s.get("argument"), s.get("wire")) for s in reports}
    assert len(plans) == 1 and all(arg not in forbidden for arg, _ in plans)
    return rows


def replay(text, cut):
    warm, cold = batch(text, cut=cut), batch(text, cut=cut, cold=True)
    assert warm.stdout == cold.stdout, (warm, cold)
    cached, fresh = ([stats(line) for line in p.stderr.splitlines()] for p in (warm, cold))
    assert len(cached) == len(fresh) == len(text.splitlines())
    assert all(x["witnesses"] == y["witnesses"] for x, y in zip(cached, fresh))
    assert all(s["reuses"] == s["hits"] == 0 for s in fresh if "components" in s)
    return cached, fresh, warm.stdout.splitlines()


def sweep(holes):
    # Shift changes constrain only the right component. Also change and
    # drop pins from either side, interleaving successful and empty joins.
    family(8, 4, "_", holes)
    pins = [{1: k} for k in range(32)]
    pins += [{1: 3, 3: i} for i in range(4)] + [{1: 3, 5: j} for j in range(4)]
    pins += [{1: k} for k in (3, 16, 3)]
    text = "".join(" ".join(f"{i}={n}" for i, n in pin.items()) + "\n" for pin in pins)
    cached, fresh, rows = replay(text, 2)
    # Either S or W separates the same graph. The join order and the
    # multiplicity at one cut value may change, the witness multiset cannot.
    lanes, _, by_lane = replay(text, 7)
    assert sum(s["visits"] for s in cached) < sum(s["visits"] for s in fresh)
    assert sum(s["searches"] for s in cached) < sum(s["searches"] for s in fresh)
    assert any(s["reuses"] for s in cached)
    if lean:
        plan.write_text(run(no, "--air", "16", source).stdout)
    records = iter(rows)
    alternative = iter(by_lane)
    for pin, stat, other in zip(pins, cached, lanes):
        expected = [row for row in reference(8, 4, pin[1], holes)
                    if all(row[i-1] == n for i, n in pin.items())]
        assert stat["witnesses"] == other["witnesses"] == len(expected), (pin, stat, other)
        if expected:
            group = [next(records) for _ in expected]
            assert sorted(group) == sorted(next(alternative) for _ in expected)
            compare(group, expected)
        else:
            assert next(records) == next(alternative) == "no_answer"
    assert next(records, None) is None
    assert next(alternative, None) is None


def paired():
    # Two bounded ports, an aliased pin and a hidden completion. Only
    # private columns are independent, and only once both ports are fixed.
    source.write_text("""
        %rule r : between 0 1 S -> between 0 2 T ->
            between 0 5 A -> S<=A -> A!=S -> A!=T ->
            between 0 7 B -> T<=B -> S!=B ->
            between 0 6 C -> C!=S -> S!=C -> C!=T -> q S T A B A.
        %query q _ _ I _ I.
    """)
    for cut in (1, 2):
        assert "separate" in separate(cut, reject=True)
    rows = [(s, t, a, b, c)
            for s, t, a, b, c in product(range(2), range(3), range(6), range(8), range(7))
            if s < a != t and t <= b != s and c not in (s, t)]
    edits = [(5, 4), (4, 1), (3, 0), (4, 3), (3, 2), (5, 4)]
    text = "".join(f"{arg}={n}\n" for arg, n in edits)
    reports, _, records = replay(text, "auto")
    assert any("outer" in s for s in reports)
    assert all("outer" not in s for s in reports if not s["witnesses"])
    stream = iter(records)
    for (arg, n), report in zip(edits, reports):
        expected = sorted(r for r in rows if r[2 if arg == 5 else arg-1] == n)
        assert report["witnesses"] == len(expected)
        if expected:
            assert sorted(tuple(map(int, next(stream).split()[1:])) for _ in expected) == expected
        else:
            assert next(stream) == "no_answer"
    assert not list(stream)
    batch(text + "3=2 5=2\n", cut="auto", reject=True)

    # Wide input boxes can still have empty or almost empty joins.
    for guards, count in [("X<S -> T<X", 0), ("X<=S -> X<=T", 11), ("X!=S -> X!=T -> X!=X", 0)]:
        arms = "".join(f"between 0 5000 {x} -> {guards.replace('X', x)} -> " for x in "ABC")
        source.write_text(f"%rule r : between 0 1 S -> between 0 1 T -> {arms} q S T. %query q _ _.")
        answers, report = separate("auto")
        assert len(answers) == count and "outer" not in report


def computed_query():
    # K*2 is allocated before J. X occurs both directly and in a sum.
    # Equal visible triples can have different private preimages.
    family = ("pair : nat -> nat -> nat -> type = s t x => "
              "lt s 4 & lt t 4 & lt x 4 & not (ne (add s t) 3).\n")
    source.write_text(family + "%query pair (X+Y) (J+(K*2)) X.\n")
    rows, _ = separate(1)
    assert sorted(rows) == sorted(separate(2)[0])
    compare(rows, [(x+y, j+2*k, x, x, y, j, k) for x, y, j, k in product(range(4), repeat=4)
                   if x + y + j + 2*k == 3])
    if not lean:
        return

    def recover(private, reject=False):
        answer.write_text(f"$values 1 2 0 {private}\n")
        return run(lean, "--relation-values", source, plan, answer, reject=reject).stdout

    for bad in ("1 0 0 1", "0 1 1 0", "0 1 0", "0 1 0 1 0"):
        recover(bad, reject=True)
    original = source.read_text()
    source.write_text(original.replace(" X.", " Y."))
    recover("0 1 0 1", reject=True)
    source.write_text(original)
    cert, ground, graph = (root / name for name in ("cert", "ground.no", "graph"))
    ground.write_text(family + "solved : pair (add 0 1) (add 0 (mul 1 2)) 0 = decide.\n"
                      "plain : pair 1 2 0 = decide.\n")
    graph.write_text(run(no, "--core", "solved", ground).stdout)
    for extras in ("0 1 0 1", "0 1 2 0"):
        record = recover(extras)
        assert record.strip() in rows
        answer.write_text(record)
        proof = run(lean, "--relation", source, plan, answer).stdout
        assert proof == f"%check decide : (pair 1 2 0).\n%inputs {extras}.\n"
        cert.write_text(proof)
        run(no, "--verify-proof", cert, source)
        run(lean, "--link-relation", graph, source, plan, answer, reject=extras != "0 1 0 1")
    graph.write_text(run(no, "--core", "plain", ground).stdout)
    run(lean, "--link-relation", graph, source, plan, answer, reject=True)

    # An unused calculation cannot be made admissible by deleting its gate.
    source.write_text("p : nat -> nat -> type = x y => lt y 5. %query p (X+Y) _.\n")
    actual = run(no, "--air", "16", source).stdout
    answer.write_text("$values 1 2 1 3\n")
    plan.write_text(actual)
    run(lean, "--relation", source, plan, answer, reject=True)
    plan.write_text("".join(line for line in actual.splitlines(True) if not line.startswith("add ")))
    run(lean, "--relation", source, plan, answer, reject=True)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, plan, answer, cases = (root / name for name in ("case.no", "plan", "answer", "cases"))
    computed_query()
    paired()
    for holes in (False, True):
        totals = [sum(stage) for stage in zip(*(tiled(8, 4, k, holes) for k in range(32)))]
        print("Missing tiles" if holes else "Dense", *totals)
        sweep(holes)
    batch("", reject=True)
    for bad in ("", "0=0", "8=2", "2=3", "1=-1", "1=65536", "1=2 1=3"):
        batch(f"1=3\n{bad}\n", reject=True)
    # Two dense product masks still determine the low bits. A pin
    # change on the opposite writer may revive the entire projection.
    source.write_text("""
        %rule p : between 0 15 I -> between 0 15 J -> X=4*I+1 ->
                  Y=4*J+3 -> X*Y=S -> between 0 12 K -> S=4*K+D -> p S D.
        %query p _ _.
    """)
    offsets = (1, 3, 1, 7)
    cached, fresh, _ = replay("".join(f"2={d}\n" for d in offsets), 1)
    assert [r["witnesses"] for r in cached] == [
        sum((4*i+1)*(4*j+3) == 4*k+d for i, j, k in product(range(16), range(16), range(13)))
        for d in offsets
    ]
    assert all(fresh[i]["searches"] == 0 for i in (0, 2))

    # All three summaries can be individually nonempty yet disjoint.
    # Changing the last exclusion restores one private value, X=128.
    source.write_text("""
        %rule p : between 0 2 I -> X = 64*I -> X != 0 -> X != 64 ->
                  X != K -> X < S -> between 0 200 J -> S=J -> select S K.
        %query select _ _.
    """)
    cached, fresh, _ = replay("2=128\n2=127\n2=128\n2=64\n", 1)
    assert [s["witnesses"] for s in cached] == [0, 72, 0, 72]
    assert all(fresh[j]["searches"] == 0 for j in (0, 2))
    assert all(fresh[j]["interval"] == 72 for j in (1, 3))
    for pitch, width in [(3, 4), (5, 3), (16, 2)]:
        for k in (0, 1, pitch, 3*pitch):
            tiled(pitch, width, k, True, origin=2**260+17, reverse=True)
    separate(1, reject=True)  # A public constant cannot serve as a choice.
    batch("1=1\n", reject=True)  # Constants cannot be pinned.
    # Removing S leaves a path through I. This is not a one-variable cut.
    family(8, 4, 1, False, shared=True)
    separate(2, reject=True)

    # Independent private variables instantiated at two calls and a
    # disconnected choice. Each public answer admits two distinct records.
    source.write_text("""
        %rule tile : between 0 3 I -> between 0 1 U -> S = 2*I+U -> view S I U.
        %rule join : view S I U -> view S J V -> between 0 1 H -> both S.
        %query both _.
    """)
    rows, _ = separate(1)
    assert len(rows) == 16
    separate(0, reject=True)
    separate(2, reject=True)
    # A partial answer set is never an exhaustive result.
    assert "budget" in separate(1, options=("--steps", "1"), reject=True)
    # Grounding a boundary still leaves more than 2^512 completions of
    # the disconnected product. Incomplete enumeration cannot refute it.
    source.write_text("""
        %rule hidden : between 0 3 I -> between 0 3 J -> S=I -> S=J ->
                       X*Y=0 -> both S.
        %query both _.
    """)
    error = separate(1, bits=512, options=("--steps", "4096"), reject=True)
    assert "unresolved" in error or "budget" in error, error

    # An address supplied by a computed argument is still constrained by
    # its defining equation. Exactly 0, 1 and 4 are squares in this range.
    source.write_text("""
        %rule bothI : between 0 5 X -> S=X -> between 0 5 Y -> S=Y -> both S.
        %query both (K*K).
    """)
    rows, _ = separate(1)
    assert len(rows) == 3

    # A repeated original coordinate may be pinned through either position
    # but it cannot carry two different assumptions in a single case.
    source.write_text("""
        %rule p : between 0 3 I -> between 0 3 J -> S=I -> S=J -> same S I I J.
        %query same _ I I _.
    """)
    assert batch("2=3\n", cut=1).stdout == batch("3=3\n", cut=1).stdout
    batch("2=3 3=0\n", cut=1, reject=True)

    # A changed guard in one component can be irrelevant to its projection
    # while still ruling out witnesses. The final join checks it each time.
    source.write_text("""
        %rule g : between 0 3 X -> X < H -> between 0 3 Y -> S=X -> S=Y -> both S H.
        %query both _ _.
    """)
    cached, _, _ = replay("2=20\n2=21\n2=1\n2=0\n2=0\n2=20\n", 1)
    assert [s["witnesses"] for s in cached] == [4, 4, 1, 0, 0, 4]
    assert cached[1]["reuses"] >= 2
    assert cached[1]["searches"] == 0  # both bounds exceed every possible X

    # H=0 and H=1 are indistinguishable below X. Removing H exposes
    # all nine completions. Values above X give a scoped empty answer.
    source.write_text("""
        %rule g : between 2 4 X -> H<X -> S=X -> between 0 4 Y ->
                  S=Y -> between 0 1 K -> guard S H K.
        %query guard _ _ _.
    """)
    edits = "2=0 3=0\n2=1 3=0\n3=0\n2=0 3=0\n2=65535 3=0\n2=65534 3=0\n2=1 3=0\n"
    cached, _, _ = replay(edits, 1)
    assert [s["witnesses"] for s in cached] == [3, 3, 9, 3, 0, 0, 3]
    assert cached[1]["searches"] == cached[5]["searches"] == 0
    assert cached[5]["empty_hits"] or not cached[5]["exclusions"]

    # A stricter guard preserves exhausted empty tables. Relaxing it can
    # restore the missing 13 * 13 witness at separator value 169.
    for guard, bound in [("X<H", 13), ("X<=H", 12), ("between 11 H X", 12)]:
        source.write_text(f"""
            %rule p : between 160 180 S -> between 11 100 X ->
                      between 11 100 Y -> {guard} -> S=X*Y ->
                      between 11 100 U -> between 11 100 V -> S=U*V -> point S H X.
            %query point _ _ _.
        """)
        edits = [bound+1, bound, bound+1, bound-1, bound+2]
        warm, _, _ = replay("".join(f"2={x}\n" for x in edits), 1)
        assert warm[1]["empty_hits"] > 0
        assert warm[2]["witnesses"] == warm[0]["witnesses"] > warm[1]["witnesses"]
        # Both ends of the comparison tighten. Changing X also changes
        # the multiplication, so its old exclusion of 169 must expire.
        warm, _, _ = replay("2=17 3=11\n2=16 3=13\n2=15\n", 1)
        assert warm[1]["witnesses"] == 1

    # At S=168 the two private factors give (12,14) and (14,12).
    # Tightening leaves one row, then none. Loosening restores a
    # witness. The other component still doubles its multiplicity.
    for guard, values in [("H<X", [11, 13, 14, 13, 11, 13]),
                          ("X<H", [23, 14, 12, 14, 23, 14])]:
        source.write_text(f"""
            %rule p : between 168 168 S -> between 11 100 X ->
                      between 11 100 Y -> {guard} -> S=X*Y ->
                      between 11 100 U -> between 11 100 V -> S=U*V -> point S H.
            %query point _ _.
        """)
        warm, _, _ = replay("".join(f"2={v}\n" for v in values), 1)
        assert [s["witnesses"] for s in warm] == [4, 2, 0, 2, 4, 2]
        assert warm[1]["searches"] == warm[2]["searches"] == warm[5]["searches"] == 0

    # A shared intermediate of a changed guard is absent from the
    # stored choice columns. Both hidden factor orders must survive.
    source.write_text("""
        %rule product : between 11 120 Y -> between 11 120 Z ->
                  (Y+Z)*(Y+Z)<H -> S=Y*Z -> between 168 168 K -> S=K -> cell S H.
        %query cell _ _.
    """)
    bounds = [760, 720, 677, 676, 672, 720]
    warm, cold, _ = replay("".join(f"2={h}\n" for h in bounds), 1)
    assert [s["witnesses"] for s in warm] == [
        sum(y*z == 168 and (y+z)**2 < h for y, z in product(range(11, 121), repeat=2))
        for h in bounds
    ]
    assert warm[1]["order_hits"] and warm[1]["searches"] < cold[1]["searches"]

    # Rebinding the query on the last key would exclude rows from
    # earlier keys. Alternate alias positions for H and include cuts
    # that are themselves computed from a hidden source variable.
    for cut, keys in [("_", range(4)), ("(I+1)", range(1, 4)), ("(I+I)", (0, 2))]:
        source.write_text(f"""
            %rule shifted : between 0 3 S -> between 0 2 X -> X!=1 ->
                      S+X<H -> between 0 3 K -> K=S -> cell S H X K J.
            %query cell {cut} A _ _ A.
        """)
        edits = [(2, 8), (5, 4), (2, 3), (5, 2), (2, 8), (5, 3)]
        warm, cold, _ = replay("".join(f"{i}={h}\n" for i, h in edits), 1)
        assert [s["witnesses"] for s in warm] == [
            sum(s+x < h for s in keys for x in (0, 2)) for _, h in edits
        ]
        assert warm[1]["order_hits"] and warm[1]["searches"] < cold[1]["searches"]

    # Tighten an old guard while removing a nonfinal column, then bind
    # the remaining factors through two names for Y. Fully fixing the
    # choices leaves one empty tuple. Retraction restores both factors.
    # Raising H from 13 to 20 while fixing Y=14 admits a new assignment.
    source.write_text("""
        %rule pins : between 0 1 X -> between 11 100 Y -> Y<H -> between 11 40 Z ->
                     S=X+Y*Z -> between 168 168 K -> S=K -> cell S H X Y Z K U.
        %query cell _ _ _ A _ _ A.
    """)
    warm, _, rows = replay(
        "2=60\n2=32 3=0\n2=30 3=0 7=12\n2=18 3=0 4=12 5=14\n2=18 3=0\n"
        "2=13\n2=20 7=14\n", 1)
    assert [s["witnesses"] for s in warm] == [2, 2, 1, 1, 2, 1, 1]
    assert warm[1]["order_hits"] and not any(s["searches"] for s in warm[1:4])
    assert rows[-1].split()[4:6] == ["14", "12"]

    # A pin can arrive while another component excludes this key.
    # Only the layout changes immediately. The order must be checked
    # against the actual later traversal on the key's return.
    warm, _, _ = replay("2=60 6=168\n2=60 3=0 6=167\n2=60 3=0 6=168\n", 1)
    assert [s["witnesses"] for s in warm] == [2, 0, 2] and warm[2]["order_hits"]

    # Each exclusion is evaluated at its own tile address. The reflected
    # view S-U removes a whole tile when H is its base.
    declaration = (Path(__file__).resolve().parents[1] / "examples" / "overlap.no")
    overlap = declaration.read_text().split("%query", 1)[0]
    for sign, formula in [(1, "S+U"), (-1, "S-U")]:
        source.write_text(overlap + f"""
            %rule tiles : overlap 0 S I U J V W -> {formula}!=H ->
                          line S H I U J V W.
            %query line _ _ _ _ _ _ _.
        """)
        holes = [40, 41, 8, 9, 16, 18, 24, 30]
        warm, _, _ = replay("".join(f"2={h}\n" for h in holes), 1)
        assert [s["witnesses"] for s in warm] == [
            sum(8*i + u + sign*u != h for i, u in product(range(4), repeat=2))
            for h in holes
        ]
        assert not warm[1]["searches"]

    # The excluded value passes through an explicit equation X=Y+S.
    # Moving it onto a reachable factor must restore the previous hole.
    source.write_text("""
        %rule section : between 11 120 Y -> between 11 120 Z -> X=Y+S ->
                        X!=H -> Y*Z=S -> between 168 168 K -> K=S -> cell S H Y Z K.
        %query cell _ _ _ _ _.
    """)
    warm, _, rows = replay("2=50\n2=90\n2=180\n2=182\n2=181\n", 1)
    assert warm[1]["order_hits"]
    assert [s["witnesses"] for s in warm] == [2, 2, 1, 1, 2]
    assert [row.split()[3] for row in rows[4:6]] == ["14", "12"]

    # Jointly moved comparison ports, including a repeated H argument.
    source.write_text("""
        %rule joint : between 11 120 Y -> between 11 120 Z -> Y<H -> H<F ->
                      Y*Z=S -> between 168 168 K -> K=S -> cell S H F Y Z K H.
        %query cell _ A _ _ _ _ A.
    """)
    warm, _, _ = replay("2=60 3=62\n7=40 3=42\n2=40 3=39\n7=15 3=16\n", 1)
    assert warm[1]["order_hits"]
    assert [s["witnesses"] for s in warm] == [2, 2, 0, 2]

    # The tighter bound kills every old row just as the new exclusion
    # admits a different row. Check all guards even after the last drop.
    for tests in ("Y<H -> Y!=F", "Y!=F -> Y<H"):
        source.write_text(f"""
            %rule wake : between 11 120 Y -> between 11 120 Z -> {tests} ->
                         Y*Z=S -> between 168 168 K -> K=S -> cell S H F Y Z K.
            %query cell _ _ _ _ _ _.
        """)
        _, _, rows = replay("2=15 3=12\n2=14 3=13\n", 1)
        assert [row.split()[4] for row in rows] == ["14", "12"]

    # A fresh traversal may change which coordinate it visits first.
    # Filtering the original rows in their old order would be wrong.
    # Even the small table has more than one row per split value.
    for y, h in [(2, 5), (1, 3)]:
        source.write_text(f"""
            %rule p : between 0 20 X -> X<H -> between 0 {y} Y -> between 0 20 Z ->
                      S=X+Y+Z -> between 20 20 K -> K=S -> cell S H X Y Z K.
            %query cell _ _ _ _ _ _.
        """)
        warm, _, _ = replay(f"2={h}\n2=2\n2={h}\n", 1)
        assert [s["witnesses"] for s in warm] == [n*(y+1) for n in (h, 2, h)]

    # One singleton and two rows in the same child. Charge the temporary
    # order and continuation storage, then discard both after this edit.
    source.write_text("""
        %rule small : between 0 20 X -> X<H -> between 0 8 Y -> between 0 20 Z ->
                      S=X+Y+Z -> between 1 1 K -> K=S -> cell S H X Y Z K.
        %query cell _ _ _ _ _ _.
    """)
    warm, _, _ = replay("2=18\n2=16\n2=15\n", 1)
    assert all(s["witnesses"] == 3 for s in warm)
    assert all(s["order_hits"] and not s["searches"] for s in warm[1:])
    assert warm[1]["table_peak"] > warm[1]["retained"]

    # Both factors survive the first two edits, tied on X=0. Narrowing
    # Y and Z changes which one is enumerated first under that child.
    # Repeat with every factor private, then drop and restore a witness.
    for fields in ("S H F X Y Z K", "S H F"):
        holes = " ".join("_" for _ in fields.split())
        source.write_text(f"""
            %rule factors : between 0 1 X -> between 11 100 Y -> Y<H ->
                    between 11 40 Z -> Z<F -> S=X+Y*Z ->
                    between 168 168 K -> K=S -> cell {fields}.
            %query cell {holes}.
        """)
        warm, _, rows = replay("2=60 3=39\n2=32 3=37\n2=15 3=13\n2=13 3=15\n2=60 3=39\n", 1)
        assert [s["witnesses"] for s in warm] == [2, 2, 1, 1, 2]
        assert warm[1]["order_hits"] and not warm[1]["searches"]
        if fields.endswith("K"):
            factors = [row.split()[5:7] for row in rows]
            assert factors[:2] == factors[2:4][::-1]
            assert sorted(factors[:2]) == [["12", "14"], ["14", "12"]]

    # Four singleton placements precede a tied block with no stored
    # (Y+Z) column. Recover its ranks from the original definition.
    source.write_text("""
        %rule partial : between 0 1 A -> between 0 1 B -> between 0 1 C ->
                  between 0 2 X -> between 0 120 Y -> Y<H -> between 0 80 Z ->
                  between 0 5 (Y+Z) -> S=A+B+C+X+Y+Z ->
                  between 1 1 K -> K=S -> cell S H X Y Z K.
        %query cell _ _ _ _ _ _.
    """)
    warm, _, _ = replay("2=78\n2=72\n2=50\n", 1)
    assert all(s["witnesses"] == 6 for s in warm)
    assert all(s["order_hits"] and not s["searches"] for s in warm[1:])
    assert warm[1]["table_peak"] > warm[1]["retained"]

    # Shared operand, both orientations and a repeated ambient pin.
    # P is supplied through alternate occurrences on successive edits.
    for view in ("(Y+Z)*(Y+Z)", "P-(Y+Z)"):
        source.write_text(f"""
            %rule shared : between 0 2 X -> between 0 120 Y -> Y<H ->
                       between 0 80 Z -> between 0 25 ({view}) -> S=X+Y+Z ->
                       between 3 3 K -> S=K -> cell S H X Y Z K P P.
            %query cell _ _ _ _ _ _ P P.
        """)
        warm, _, _ = replay("2=78 7=5\n2=72 8=5\n2=50 7=5\n", 1)
        assert all(s["witnesses"] == 9 for s in warm)
        assert all(s["order_hits"] and not s["searches"] for s in warm[1:])

    # K skips the key just when H makes X a cheaper choice than Y.
    # All four ordered factor pairs survive. The next lookup must
    # establish the new order before reusing any of these private rows.
    source.write_text("""
        %rule p : between 288 288 S -> between 11 200 X -> between 11 40 Y ->
                  X<H -> S=X*Y -> between 280 292 K -> K=S -> pair S H K.
        %query pair _ _ _.
    """)
    warm, _, _ = replay("2=75 3=288\n2=30 3=287\n2=30 3=288\n2=18 3=288\n2=75 3=288\n", 1)
    assert [s["witnesses"] for s in warm] == [4, 0, 4, 2, 4]
    assert warm[2]["order_hits"]

    # The permutation need not be a reversal. A peak in Y puts X=3
    # after X=4 when Y supplies the outer choice.
    source.write_text("""
        %rule curve : between 0 20 X -> X<H -> between 0 9 Y -> Y=X*(6-X) ->
                      between 0 10 Z -> S=Y+Z -> between 9 9 K -> K=S -> pair S H X Y Z.
        %query pair _ _ _ _ _.
    """)
    warm, _, _ = replay("2=20\n2=5\n2=20\n", 1)
    assert [s["witnesses"] for s in warm] == [7, 5, 7]
    assert warm[1]["order_hits"]

    # An unbound choice is an observation too. The left component sometimes
    # has two witnesses per address. H is independent of the address.
    source.write_text("""
        %rule branches : between 0 2 I -> between 0 1 U -> S=I+U ->
                         between 0 3 J -> S=J -> between 0 1 H -> join S U H.
        %query join _ _ _.
    """)
    cached, _, _ = replay("3=0\n3=1\n3=0 2=1\n3=0 2=0\n3=0\n2=1\n3=1\n", 1)
    assert [s["witnesses"] for s in cached] == [6, 6, 3, 3, 6, 6, 6]
    assert cached[1]["hits"] > 0

    # A known nonzero multiplier sends the result cover back to the
    # input in either order. The wide sum must retain both decompositions.
    for product_term in ("S*1", "1*S"):
        source.write_text(f"""
            %rule f : between 0 1 C -> {product_term}=C ->
                      between 0 100000 A -> between 0 100000 B ->
                      between 0 100000 U -> between 0 100000 V ->
                      A+B=S -> U+V=S -> target S C.
            %query target _ _.
        """)
        rows, report = separate(1, bits=32)
        assert len(rows) == 5 and report["interval"] == 2

    # Both inputs name A. The reflected self-edge fixes its integral
    # midpoint. Odd offsets and a hidden exclusion can refute it.
    source.write_text("""
        %rule halve : A+A=K -> A!=H -> S=A -> S=R -> mid S K H.
        %query mid _ _ _.
    """)
    n = 2**270 + 7
    pins = [(2*n, n-1), (2*n+1, n), (2*n, n), (2*n, n+1), (2*n, n-1)]
    text = "".join(f"2={k} 3={h}\n" for k,h in pins)
    warm = batch(text, cut=1, bits=320)
    assert warm.stdout == batch(text, cut=1, bits=320, cold=True).stdout
    assert [stats(line)["witnesses"] for line in warm.stderr.splitlines()] == [1, 0, 0, 1, 1]

    # A translated self-edge is either tautological or impossible.
    source.write_text("""
        %rule shift : between 0 7 A -> A-A=K -> S=A -> S=R -> gap S K.
        %query gap _ _.
    """)
    warm, _, _ = replay("2=0\n2=1\n2=0\n", 1)
    assert [s["witnesses"] for s in warm] == [8, 0, 8]

    # A changed scale cannot reuse an inverse justified by a different
    # pin. Zero imposes no input restriction if its result is admitted.
    source.write_text("""
        %rule f : between 0 127 I -> I = S -> between 0 256 Z ->
                  Z != 64 -> Z = S*K -> answer S K.
        %query answer _ _.
    """)
    scales = (1, 64, 0, 65, 64)
    cached, _, _ = replay("".join(f"2={k}\n" for k in scales), 1)
    assert [row["witnesses"] for row in cached] == [
        sum(s*k <= 256 and s*k != 64 for s in range(128)) for k in scales
    ]

    # With a variable cofactor the quotient only supplies bounds.
    # Every private cofactor in each revised interval must still count.
    for prod in ("S*Y", "Y*S"):
        source.write_text(f"""
            %rule f : between M 7 Y -> between L H T -> T={prod} -> R=S -> pair S M L H.
            %query pair _ _ _ _.
        """)
        bounds = [(2, 12, 18), (0, 1, 7), (3, 0, 0), (3, 13, 17), (2, 12, 18)]
        text = "".join(f"2={a} 3={lo} 4={hi}\n" for a, lo, hi in bounds)
        warm = batch(text, cut=1, bits=320)
        assert warm.stdout == batch(text, cut=1, bits=320, cold=True).stdout
        assert [stats(line)["witnesses"] for line in warm.stderr.splitlines()] == [
            sum(lo <= s*y <= hi for y in range(a, 8) for s in range(hi+1))
            for a, lo, hi in bounds
        ]
        # Y=T=0 leaves every 320-bit S possible. No completed prefix escapes.
        batch(text+"2=0 3=0 4=0\n", cut=1, bits=320, reject=True)

    # Splitting X proves a union of boundary intervals, independent of H.
    # Intervals for distinct X can overlap. Keep both completions there.
    source.write_text("""
        %rule arc : between 0 15 X -> X < H -> between 0 2 U ->
                    S=X*(15-X)+U+K -> between 0 255 Y -> S=Y -> join S H K.
        %query join _ _ _.
    """)
    params = [(16, 0), (23, 0), (3, 0), (1, 7), (17, 7), (17, 0)]
    text = "".join(f"2={h} 3={k}\n" for h, k in params)
    cached, _, _ = replay(text, 1)
    for (h, k), stat in zip(params, cached):
        assert stat["witnesses"] == min(h, 16) * 3
    support = {x*(15-x)+u for x in range(16) for u in range(3)}
    assert cached[0]["exclusions"] == cached[1]["exclusions"] == len(support)
    assert cached[1]["split_reuses"] > 0

    # A fixed private multiplier projects the other input onto an
    # arithmetic progression, including its holes. Shifting the result
    # must preserve the support, and shared products keep every witness.
    for lo in [0, 12]:
        source.write_text(f"""
            %rule stride : between 100 119 X -> between {lo} {lo+7} Z ->
                X!=111 -> S=7+X*Z -> between 0 4095 K -> S=K -> pair S.
            %query pair _.
        """)
        rows, report = separate(1)
        expected = [7+x*z for x in range(100, 120) if x != 111 for z in range(lo, lo+8)]
        assert len(rows) == len(expected)
        assert report["exclusions"] == len(set(expected)), report

    # Reject a disconnected contradiction without stepping across the
    # entire word range. Both manual and planned searches must finish.
    source.write_text("""
        %rule p : between 0 15 S -> between 0 15 X -> between 0 15 Y -> S=X+Y ->
                  between 0 15 I -> between 0 15 J -> S=I+J -> U=U+1 -> join S.
        %query join _.
    """)
    for cut, bits in [(1, 32), (1, 512), ("auto", 512)]:
        rows, _ = separate(cut, bits=bits, options=("--steps", "2000"))
        assert not rows

    # The return path cancels even a multiword translation or reflection.
    # Strictness is the difference between a negative cycle and equality.
    n = 2**300+19
    for path, left, right in [(f"B={n}-A", "A+B", n),
                              (f"B=A+{n} -> C=B-1", "C", f"A+{n-1}")]:
        for op, expected in [("<", 0), ("<=", 3)]:
            source.write_text(f"""
                %rule q : between 0 2 I -> S=I -> between 0 2 J -> S=J ->
                          A=S -> {path} -> {left} {op} {right} -> join S.
                %query join _.
            """)
            rows, report = separate(1, bits=512, options=("--steps", "10000"))
            assert len(rows) == expected
            assert bool(report["cycles"]) == (expected == 0)

    # Only K is needed for the contradiction. Dropping that pin lets
    # the equation choose zero, leaving the unrelated disequality live.
    source.write_text("""
        %rule r : U=S -> U=U+K -> U!=H -> between 0 2 Y -> S=Y -> test S K H.
        %query test _ _ _.
    """)
    edits = f"2=1 3=4\n2=1 3=5\n2=0 3=0\n2={n} 3=0\n3=5\n"
    charges = []
    for cold in (True, False):
        run_cases = batch(edits, cut=1, bits=512, cold=cold)
        reports = [stats(line) for line in run_cases.stderr.splitlines()]
        assert [r["witnesses"] for r in reports] == [0, 0, 2, 0, 3]
        assert reports[1]["cycles"]
        charges.append(reports[1]["cycle_steps"])
    assert charges[1] < charges[0]

    # Contradicting a shared literal on the left must not poison the
    # cached explanation on the right when the pin subsequently changes.
    source.write_text("""
        %rule t : X=3 -> S=X -> Y=3 -> S=Y -> both S X Y.
        %query both _ _ _.
    """)
    cached, _, rows = replay("2=2\n2=3\n", 1)
    assert [s["witnesses"] for s in cached] == [0, 1]
    assert rows == ["no_answer", "$values 3 3 3"]

    # The cut can be the last original argument. Even if its two
    # neighbors agree, keep ground constraints and bound hidden wires.
    for guard, count in [("2 < 1", 0), ("U = 65535+(1-I)", 1)]:
        source.write_text(f"""
            %rule equal : between 0 2 I -> between 0 2 J -> S=I -> S=J ->
                          {guard} -> paired I J S.
            %query paired _ _ _.
        """)
        rows, _ = separate(3)
        assert len(rows) == count
        if count:
            assert rows == run(no, "--air-witness", "16", source).stdout.splitlines()

    # Each shared sum has (s+1)^2 independently checked completions.
    # Equivalent bounds expressed as inequalities work on LF arguments.
    source.write_text("""
        shared : nat -> nat -> nat -> nat -> nat -> type = s x y u v =>
            not (lt 3 s) & not (lt 5 x) & not (lt 5 y) &
            not (lt 5 u) & not (lt 5 v) &
            not (ne (add x y) s) & not (ne (add u v) s).
        %query shared _ _ _ _ _.
    """)
    rows, report = separate("auto")
    assert report["argument"] == 1
    expected = [(s,x,s-x,u,s-u) for s in range(4) for x,u in product(range(s+1), repeat=2)]
    compare(rows, expected)
    assert sorted(rows) == sorted(separate(1)[0])
    # Planning happens once over the batch. A later pin on S precludes
    # cutting at S even in the first and last cases.
    mixed = auto_batch("2=1\n1=3\n2=1\n", {1, 2}, [9, 16, 9])
    assert mixed[:9] == mixed[-9:]
    batch("1=3\n1=1 1=2\n", cut="auto", reject=True)

    # H=0 refutes both arms. J is still irrelevant even when the two
    # original wires have the very same value. Changing H must refresh
    # both sides. At H=2 only the guard rejects the otherwise live cut.
    source.write_text("""
        %rule f : between 0 3 H -> between 0 3 J -> H != 2 ->
                  between 0 3 A -> between 0 3 B -> A<H -> A+B=S ->
                  between 0 3 U -> between 0 3 V -> U<H -> U+V=S ->
                  between 2 2 S -> join S H H J.
        %query join _ P P _.
    """)
    pins = "2=0 4=3\n3=0 4=3\n3=0 4=0\n2=3 4=0\n3=2 4=1\n2=0 4=2\n"
    hot, cold, _ = replay(pins, "auto")
    for series in (hot, cold):
        assert [s["witnesses"] for s in series] == [0, 0, 0, 9, 0, 0]
        assert all(s["irrelevant"] == 1 for s in series[:3])
    assert hot[2]["reuses"] > 0

    # Reflect the width of C onto S. Writing the sums again in reverse
    # must leave both private coordinates free. A contradictory writer
    # or a fixed private coordinate still needs exact checking.
    for extra, count in [("", 25), ("Y+X+1=S ->", 0), ("X-Y=S ->", 7)]:
        source.write_text(f"""
            %rule sums : between 0 1 C -> S+C=3 ->
                         between 0 4 X -> between 0 4 Y -> X+Y=S -> Y+X=S ->
                         between 0 4 U -> between 0 4 V -> U+V=S -> V+U=S ->
                         {extra} sums S C S.
            %query sums T _ T.
        """)
        rows, report = separate("auto")
        assert len(rows) == count and sorted(rows) == sorted(separate(1)[0])
        if not extra:
            assert report["argument"] in (1, 3)
            # Pin S via the second occurrence. The first one cannot
            # be selected as a separator in any case of the batch.
            auto_batch("2=0\n3=2\n2=0\n", {1, 2, 3}, [16, 9, 16])
            batch("2=0\n1=2 3=2\n", cut="auto", reject=True)

    # C has no declared bound. A pin in every case gives S width
    # one, with no witness when its computed value needs a 17th bit.
    source.write_text("""
        %rule sums : C+1=S -> X<=S -> Y<=S -> sums S C X Y.
        %query sums _ _ _ _.
    """)
    auto_batch("2=0\n2=1\n2=65535\n", {2}, [4, 9, 0])
    # A missing or invalid later pin cannot publish the earlier prefix.
    for later in ("3=0", "2=65536"):
        batch(f"2=0\n{later}\n", cut="auto", reject=True)

    # A hidden separator never changes the original record coordinates.
    source.write_text("""
        %rule shared : between 0 3 S -> between 0 5 X -> between 0 5 Y ->
                       between 0 5 U -> between 0 5 V -> S=X+Y -> S=U+V -> shared X U.
        %query shared _ _.
    """)
    hidden, info = separate("auto")
    assert "wire" in info and len(hidden) == len(expected)
    assert "budget" in separate("auto", options=("--steps","1"), reject=True)

    # Some useful cuts have machine-unrepresentable spans. Leave these to
    # ordinary DFS, which only needs the bounded inputs on either side.
    source.write_text("""
        %rule wide : between 0 2 X -> between 0 2 Y ->
                     S=18446744073709551619*X -> S=18446744073709551621*Y -> wide S.
        %query wide _.
    """)
    separate(1, bits=272, reject=True)
    assert len(separate("auto", bits=272)[0]) == 1

    # The first row implies X+Y <= 12. The second sees X+Y+3 through
    # two chains of signed links. Its lower bound is 13 or exactly 12.
    layered = """
        %rule r : between 0 12 X -> between 0 12 Y ->
          between 1 12 A -> between 1 12 B -> between 0 12 U -> between 0 12 V ->
          12-Y<=X -> X<=13-Y -> I=1+X -> J=12-Y -> K=I+1 -> L=13-J ->
          X+A+B=14-Y -> K+U+V=40-L -> rows X Y A B U V I J K L.
        %query rows _ _ _ _ _ _ _ _ _ _.
    """
    source.write_text(layered)
    assert not separate("auto", options=("--steps", "12000"))[0]
    batch("1=0\n2=1 2=0\n", cut="auto", reject=True)
    source.write_text(layered.replace("40-L", "39-L"))
    live, _ = separate("auto")
    def inputs(records, n):
        return sorted(tuple(map(int, line.split()[1:n+1])) for line in records)

    assert inputs(live, 10) == [
        (x, 12-x, 1, 1, 12, 12, x+1, x, x+2, 13-x) for x in range(13)
    ]
    auto_batch("1=0\n2=1\n3=2\n1=0\n", {1, 2, 3}, [1, 1, 0, 1])

    # The shared X+Y is even in the first row and odd in the second.
    parity = """
        %rule r : between 0 12 X -> between 0 12 Y ->
          between 0 12 A -> between 0 12 U -> I=1+X -> J=12-Y ->
          X+2*A=8-Y -> I+2*U=J-2 -> r X Y A U I J.
        %query r _ _ _ _ _ _.
    """
    source.write_text(parity)
    assert not separate("auto", options=("--steps", "1000"))[0]
    source.write_text(parity.replace("J-2", "J-3"))
    assert inputs(separate("auto")[0], 6) == sorted(
        (x, 8-2*a-x, a, a, x+1, 4+2*a+x) for a in range(5) for x in range(9-2*a)
    )

    # Subtracting the two rows gives 2*Y=5. Considering each occurrence
    # of Y independently loses this parity constraint.
    mixed = """
        %rule r : between 0 12 X -> between 0 12 Y -> between 0 3 Z ->
          X+Y=7+2*Z -> X-Y=2+2*Z -> r X Y Z. %query r _ _ _.
    """
    source.write_text(mixed)
    assert not separate("auto", options=("--steps", "128"))[0]
    source.write_text(mixed.replace("2+2*Z", "3+2*Z"))
    assert inputs(separate("auto")[0], 3) == [(5+2*z, 2, z) for z in range(4)]

    # The residual strides still constrain X+Y without upper bounds on A,U.
    unbounded = parity.replace("between 0 12 A -> between 0 12 U ->", "")
    source.write_text(unbounded)
    assert not separate("auto", options=("--steps", "1000"))[0]

    # The immutable intersection is [6,8]. Closing the first case with
    # H=0 cannot make that rejection valid under different pins.
    source.write_text("""
        %rule sums : between 0 4 X -> between 0 4 Y -> X<H -> X+Y=S ->
                     between 3 7 U -> between 3 7 V -> U+V=S -> q S X U H X.
        %query q _ T _ _ T.
    """)
    edits = "4=0\n4=5\n5=2 4=3\n3=3 4=5\n4=1\n4=5\n"
    rows = auto_batch(edits, {2, 3, 4, 5}, [0, 10, 1, 6, 0, 10])
    assert sorted(rows) == sorted(batch(edits, cut=1).stdout.splitlines())

    # Each individual product covers a span wider than a machine word.
    # Their hulls can touch at a single witness or miss entirely.
    m = 1 << 200
    for gap, count in [(2, 1), (3, 0)]:
        source.write_text(f"""
            %rule products : between {m} {m+2} A -> between {m} {m+2} B ->
                             between {m+gap} {m+gap+2} U -> between {m+gap} {m+gap+2} V ->
                             A*B=S -> U*V=S -> q S.
            %query q _.
        """)
        rows, info = separate("auto", bits=512)
        assert len(rows) == info["interval"] == count

    # The two feasible products are n*(n-1) and n*n. Their residues
    # are 42 and 49. A private square sharing both reads removes the
    # lower product without invalidating either interval estimate.
    n = (1 << 200) + 7
    for tied in (False, True):
        square = f"between {n-7} {n} T -> T*T=S ->" if tied else ""
        source.write_text(f"""
            %rule products : {square}
                between {n-7} {n} A -> between {n-7} {n} B -> A*B=S ->
                between {n-1} {n+6} U -> between {n} {n+7} V -> S=U*V -> q S.
            %query q _.
        """)
        rows, info = separate("auto", bits=512)
        assert len(rows) == (1 if tied else 3)
        if not tied:
            assert info["interval"] == n+1
            assert info["residues"] == 2*((n+1)//64)+2
            assert info["exclusions"] == 2

    # An unresolved suffix invalidates the entire batch.
    source.write_text("""
        %rule open : X*Y=0 -> possible X.
        %query possible _.
    """)
    batch("1=1\n1=0\n", cut="auto", reject=True)

    # A fixed reflection may have a unique integral fixed point. It
    # cannot be refuted solely by returning to the opposite signed view.
    source.write_text("""
        %rule t : between 0 8 I -> S=I -> between 0 8 J -> S=J ->
                  S=K-S -> midpoint S K.
        %query midpoint _ _.
    """)
    edits = "".join(f"2={k}\n" for k in range(18))
    trial = batch(edits, cut=1, bits=512)
    reports = [stats(line) for line in trial.stderr.splitlines()]
    assert [r["witnesses"] for r in reports] == [1, 0]*9

    # Equal pins retain their separate dependencies. Changing either
    # invalidates the corresponding explanation. Repeating a source
    # coordinate instead identifies both ports before planning.
    body = """%rule t : between 0 3 I -> S=I -> between 0 3 J -> S=J ->
                       S+K=V -> S+H=V -> shift S K H."""
    source.write_text(body+" %query shift _ _ _.")
    edits = "2=5 3=5\n2=4 3=5\n2=4 3=4\n2=5 3=4\n2=5 3=5\n"
    for cold in (True, False):
        trial = batch(edits, cut=1, bits=512, cold=cold)
        reports = [stats(line) for line in trial.stderr.splitlines()]
        assert [r["witnesses"] for r in reports] == [4, 0, 4, 0, 4]
    source.write_text(body+" %query shift _ A A.")
    trial = batch("2=5\n3=5\n", cut=1, bits=512)
    assert [stats(line)["witnesses"] for line in trial.stderr.splitlines()] == [4, 4]
