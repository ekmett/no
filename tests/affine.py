"""Check affine propagation against enumeration in the original coordinates."""
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("Usage: python3 tests/affine.py NO (without -O)")
no = Path(sys.argv[1]).resolve()


def run(src, *opts, error=None):
    source.write_text(src)
    proc = subprocess.run([no, *opts, source], text=True, capture_output=True, timeout=10)
    if error is not None:
        assert proc.returncode == 2 and not proc.stdout and error in proc.stderr, (src, opts, proc)
        return
    assert proc.returncode == 0, (src, opts, proc.stderr)
    return proc.stdout.splitlines()


def number(n):
    return f"({n})" if n < 0 else str(n)


def answers(name, tuples):
    return sorted(name + " " + " ".join(map(number, row)) for row in tuples) or ["no_answer"]


def check(src, expected, *opts):
    found = sorted(run(src, *opts))
    assert found == expected, (src, opts, found, expected)


def joined(origin, slope, scale):
    # Y = slope*X + 5, Z = Y - 3, W = scale*Z. Put one bound
    # at each end of the chain and exclusions in different coordinates.
    def row(x):
        y = slope*x + 5
        return x, y, y-3, scale*(y-3)

    end = row(origin+6)[3]
    holes = row(origin+1)[1], row(origin+4)[2]
    expected = answers("tuple", (row(x) for x in range(origin, origin+7)
                                 if row(x)[1] != holes[0] and row(x)[2] != holes[1]))
    edges = ["Y - X = 5" if slope == 1 else "X + Y = 5",
             "Z + 3 = Y", f"W = {number(scale)} * Z"]
    last = f"W {number(end+1)}" if slope == scale else f"{number(end-1)} W"
    guards = [f"int_lt {number(origin-1)} X", f"int_lt {last}",
              f"Y != {number(holes[0])}", f"Z != {number(holes[1])}"]
    # Merge two components before adding the middle edge, or extend one
    # component from either end. The choice of representative is invisible.
    for order in (edges, edges[::-1], [edges[0], edges[2], edges[1]]):
        body = " -> ".join(guards + order)
        check(f"%rule path : {body} -> tuple X Y Z W\n%query all tuple _ _ _ _", expected)


with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "case.no"
    # Neither coordinate is bounded alone. Sharing the result with Y
    # imposes Y = X+5, which transfers Y's upper bound to X.
    shift = """
pair : int -> int -> int -> type
step : (0 x : int, 0 y : int) -> lt -3 x -> lt y 7 -> pair x y (int_add x 5)
%query all pair _ Y Y
"""
    expected = answers("pair", ((x, x+5, x+5) for x in range(-2, 2)))
    check(shift, expected)
    # The decoder must also discover this previously unbounded choice,
    # and build evidence for the original query at every chosen address.
    rows = run(shift, "--bit-depth", "10")
    assert sorted(row.split(") ", 1)[1] for row in rows) == expected
    proof = Path(tmp) / "path.proof"
    for row in rows:
        bits = row.split()[0]
        answer = row.split(") ", 1)[1]
        text, = run(shift.replace("%query all", "%query"), "--proof", "--range",
                    "--bits", bits)
        proof.write_text(text + "\n")
        ground = shift.split("%query")[0] + f"%query {answer}"
        assert run(ground, "--verify-proof", proof) == ["verified 1 LF obligation"]
    for origin, slope, scale in product((-2**271, -3, 2**271), (-1, 1), (-1, 1)):
        joined(origin, slope, scale)

    # The signed link changes with each K. A parallel comparison is
    # impossible regardless of the remaining 2,048 candidate values.
    parallel = """%rule edge : between 1 32 K -> between 0 2047 X ->
  Y=X+K -> Y<=X -> out K X Y
%query all out _ _ _"""
    check(parallel, ["no_answer"], "--steps", "2048")

    # Reflection at a negative odd offset moves the lower endpoint.
    # Preserve the existing exclusion of zero and check the first proof.
    mirror = """thin : int -> int -> type = x y =>
  lt (-9000) x & lt x 4 & ne x 0 &
  not (ne y (sub (-3) x)) & lt y x
%query all thin _ _"""
    answers_in_order = [f"thin {number(x)} {number(-3-x)}" for x in (-1, 1, 2, 3)]
    assert run(mirror, "--steps", "512") == answers_in_order
    text, = run(mirror.replace("%query all", "%query"), "--proof", "--steps", "512")
    proof.write_text(text + "\n")
    ground = mirror.split("%query")[0] + f"%query {answers_in_order[0]}"
    assert run(ground, "--verify-proof", proof) == ["verified 1 LF obligation"]

    # Odd K has no integral midpoint. The decoder keeps the original
    # 5×14 path space, including the dead first address.
    midpoint = """%rule mid : between (-2) 2 K -> between (-6) 7 X ->
  Y=K-X -> X<=Y -> Y<=X -> hit K X
%query all hit _ _"""
    assert run(midpoint) == ["hit (-2) (-1)", "hit 0 0", "hit 2 1"]
    assert run(midpoint, "--bits", "0000000") == ["0000000 [0/70, 1/70) no_answer"]
    assert run(midpoint, "--bit-depth", "8") == run(midpoint, "--cold", "--bit-depth", "8")

    # A is independently finite. The three views of B leave only
    # values 1 and 2, then exclude both in a different coordinate.
    holes = """
bad : nat -> nat -> type
checkHole : (0 a b : nat) ->
  lt 0 a -> lt a 4097 -> lt 0 b -> lt b 4097 ->
  lt (add b 1) 4 -> ne (add b 2) 3 -> ne (add b 2) 4 ->
  bad a b
%query bad _ _
"""
    check(holes, ["no_answer"], "--steps", "256")
    unrelated = holes.replace("a b : nat", "a b h : nat").replace(
        "lt 0 a ->", "ne h 1 -> lt 0 a ->")
    check(unrelated, ["no_answer"], "--steps", "256")
    # Decoding must still pay for both binary choices, including
    # failures. An exterior exclusion with the same residue is harmless.
    tiny = holes.replace("4097", "3")
    for a,b in product(range(2), repeat=2):
        bits = f"{a}{b}"
        assert run(tiny,"--bits",bits)[0].endswith(") no_answer")
        if b:
            live = tiny.replace("b 2) 4", "b 2) 68")
            assert run(live,"--bits",bits)[0].endswith(f") bad {a+1} 2")

    # An unselected class can already refute the whole branch. Equal
    # lanes are impossible in overlap because V + W = 3.
    example = Path(__file__).resolve().parents[1] / "examples" / "overlap.no"
    equal_lanes = example.read_text().split("%query", 1)[0] + """
%rule q : overlap 0 S I U J V W -> V<=W -> W<=V -> tile S I U J V W
%query all tile _ _ _ _ _ _
"""
    check(equal_lanes, ["no_answer"], "--steps", "256")

    # Two reversed lane pairs give the same signed gap in opposite
    # directions. Equality retains every private choice of tile address.
    aligned = example.read_text().split("%query", 1)[0] + """
%rule twin : overlap 0 S I U J V W -> overlap 0 T R P Q M N ->
  V<=M -> N>=W -> visit V W M N
%query all visit _ _ _ _
"""
    check(aligned, answers("visit", ((v, 3-v, v, 3-v) for v in range(4) for _ in range(16))))
    check(aligned.replace("N>=W", "N>=W -> W!=N"), ["no_answer"], "--steps", "256")

    # Each negative K makes X−Y both ≥ −K and ≤ K. The last branch
    # survives, with the same hole and the same first LF certificate.
    gap = """pair : int -> int -> int -> type = k x y =>
  lt (-17) k & lt k 1 & lt (-1) x & lt x 512 & lt (-1) y & lt y 1024 &
  ne x 7 & not (lt (int_add x k) y) & not (lt (int_add y k) x)
%query all pair _ _ _"""
    assert run(gap, "--steps", "32768") == [f"pair 0 {x} {x}" for x in range(512) if x != 7]
    text, = run(gap.replace("%query all", "%query"), "--proof", "--steps", "2048")
    proof.write_text(text + "\n")
    ground = gap.split("%query")[0] + "%query pair 0 0 0"
    assert run(ground, "--verify-proof", proof) == ["verified 1 LF obligation"]

    # No unrelated finite choice is needed. Replacing a difference
    # by a sum changes the key even with the same two root IDs.
    unbounded = """%rule r : A=X+1 -> B=Y+1 -> A<=Y -> B<=X -> out X Y
%query all out _ _"""
    check(unbounded, ["no_answer"])
    check(unbounded.replace("B=Y+1", "B=1-Y"), ["unresolved"])
    crossed = """%rule r : A=2-X -> B=0-Y -> A<=Y -> B>=X -> out X Y
%query all out _ _"""
    check(crossed, ["no_answer"])
    check(crossed.replace("A=2-X", "A=0-X"), ["unresolved"])

    # An unresolved decoder leaf or an opaque obligation must stay visible.
    assert run(unbounded, "--bits", "-") == ["- [0/1, 1/1) unresolved"]
    opaque = """hidden : int
p : int -> int -> type = x y =>
  lt hidden x & not (lt y (int_add x 1)) & not (lt x (int_add y 1))
%query all p _ _"""
    check(opaque, ["unresolved"])

    # A single comparison can clip the chosen X using one known
    # endpoint of Y. Keep the holes on both original coordinates.
    ordered = """ordered : int -> int -> type = x y =>
  lt (-1) x & lt x 8192 & lt 8186 y & ne x 8189 & ne y 8188 & lt y x
%query all ordered _ _"""
    assert run(ordered, "--steps", "512") == [
        f"ordered {x} {y}" for x in range(8188, 8192) for y in range(8187, x)
        if x != 8189 and y != 8188
    ]
    assert run(ordered, "--bits", "-") == ["- [0/1, 1/1) need_bit 8191"]
    reflected = """ordered : int -> int -> type = x y =>
  lt (-1) x & lt x 8192 & lt 1 y & lt x (sub 6 y)
%query all ordered _ _"""
    assert run(reflected, "--steps", "512") == [
        f"ordered {x} {y}" for x in range(4) for y in range(2, 6-x)
    ]

    # Identity views need neither a spare affine link nor a finite sibling.
    bare = "%rule bad : X<Y -> Y<=X -> out X Y\n%query all out _ _"
    check(bare, ["no_answer"])
    check(bare.replace("Y<=X", "X<=Y"), ["unresolved"])
    check(bare.replace("Y<=X", "between 0 1 X -> int_lt 4 Y"), ["unresolved"])

    # Meeting bounds force Y=X+1, Z=Y+2, Z=7-X. The reflected
    # cycle fixes X=2, or has no integral solution at offset 8.
    chain = """%rule chain : A=X+1 -> B=Y+2 -> C=7-X ->
  A<=Y -> Y<=A -> B<=Z -> Z<=B -> C<=Z -> Z<=C -> out X Y Z
%query all out _ _ _"""
    check(chain, ["out 2 3 5"])
    check(chain.replace("7-X", "8-X"), ["no_answer"])
    check(chain.replace("A=X+1", "between 0 8191 K -> Y!=3 -> A=X+1"),
          ["no_answer"], "--steps", "512")
    check("""%rule c : between 0 8191 K -> int_lt (-1) X -> int_lt Y 0 ->
  X<=Y -> Y<=X -> out K
%query all out _""",
          ["no_answer"], "--steps", "512")

    # A width-three band over excluded values. A duplicated hole is
    # not a substitute for the missing middle point. Reverse the band
    # and use a pooled offset to exercise both directions.
    for base, reverse in ((0, False), (-2**300, True)):
        def edge(shift):
            return f"{number(base+127+shift)}-X" if reverse else f"X+{number(base+shift)}"

        def band(skip):
            holes = [3] + [i for i in range(132, 2, -1) if i != skip]
            guards = " -> ".join(f"Y!={number(base+i)}" for i in holes)
            return f"""%rule c : between 0 127 X -> A={edge(3)} -> B={edge(5)} ->
  A<=Y -> Y<=B -> {guards} -> out X Y
%query all out _ _"""

        check(band(4), answers("out", ((127-i if reverse else i, base+4) for i in (0, 1))),
              "--steps", "8192")
        check(band(None), ["budget_exhausted"], "--steps", "512")
        check(band(None), ["no_answer"], "--steps", "8192")

    # Tight comparisons give B=2-X, D=B+1 and Q=4-Y. The intervening
    # band therefore imposes -X <= Q <= 2-X. Only Q=0 survives the
    # peer holes, and X=1 was already excluded on the original wire.
    holes = " -> ".join(f"Q!={number(q)}" for q in range(66, -64, -1) if q)
    linked = f"""%rule c : between (-64) 63 X -> X!=1 -> A=2-X -> A<=B -> B<=A ->
  C=B+1 -> C<=D -> D<=C -> E=5-D -> F=7-D -> E<=Y -> Y<=F ->
  P=4-Y -> P<=Q -> Q<=P -> {holes} -> out X B D Y Q
%query all out _ _ _ _ _"""
    assert run(linked, "--steps", "8192") == ["out 0 2 3 4 0", "out 2 0 1 4 0"]
    check(linked.replace("-> out", "-> Q!=0 -> out"), ["no_answer"], "--steps", "8192")
    # Decoding still pays for all 127 choices of X and three of Y.
    assert run(linked, "--bits", "000000000") == ["000000000 [0/381, 1/381) no_answer"]
    assert run(linked, "--bits", "100000101") == ["100000101 [194/381, 195/381) out 0 2 3 4 0"]
    # The same upper endpoint now comes from a different pair of roots.
    split = linked.replace("F=7-D", "F=B-2").replace("Y<=F", "Q>=F")
    assert run(split, "--steps", "16384") == ["out 0 2 3 4 0", "out 2 0 1 4 0"]

    # After linking Z=X+2, 3 <= X+Z <= 5 leaves just the even sum 4.
    # Deleting it refutes the component even when another wire was chosen.
    diagonal = """%rule c : A=X+1 -> A<=Y -> Y<=A -> B=Y+1 -> B<=Z -> Z<=B ->
  L=3-X -> H=5-X -> L<=Z -> Z<=H -> F=3-X -> F!=Z ->
  out X Y Z
%query all out _ _ _"""
    check(diagonal, ["out 1 2 3"])
    other = diagonal.replace("A=X+1", "between 0 8191 K -> A=X+1")
    for forbidden in ("4-X", "X+2"):
        check(other.replace("F=3-X", f"F={forbidden}"), ["no_answer"], "--steps", "512")

    # The difference is one, so only an odd sum gives integer roots.
    # Exercise both signs across the pool boundary and replay the LF term.
    for y in (2, 2**300, -(2**300)):
        total = number(2*y + 1)
        joint = f"""coord : int -> int -> type = x y =>
  not (lt (int_add y 1) x) & not (lt x (int_add y 1)) &
  not (lt (sub {total} y) x) & not (lt x (sub {total} y))
%query all coord _ _"""
        key = f"coord {number(y+1)} {number(y)}"
        check(joint, [key])
        check(joint.replace(f"sub {total}", f"sub {number(2*y)}"), ["no_answer"])
        check(joint.replace("=>", f"=> ne y {number(y)} &"), ["no_answer"])
        text, = run(joint.replace("%query all", "%query"), "--proof")
        proof.write_text(text + "\n")
        ground = joint.split("%query")[0] + f"%query {key}"
        assert run(ground, "--verify-proof", proof) == ["verified 1 LF obligation"]
    assert run(joint, "--bits", "-") == ["- [0/1, 1/1) unresolved"]
    check("hidden : int\n" + joint.replace("=>", "=> lt hidden x &"), ["unresolved"])

    # Every K changes the projection. Preserve the already selected
    # coordinate and its original order, including both exclusions.
    strips = """%rule c : between 0 15 K -> between (-1024) 1023 X ->
  Z=K-Y -> C=Z+5 -> D=Y+3 -> X<=D -> Y<=X -> X<=C -> Z<=X ->
  X!=5 -> Y!=3 -> out K X Y
%query all out _ _ _"""
    expected = [f"out {k} {x} {number(y)}" for k in range(16) for x in range(12)
                for y in range(-3, 12) if 0 <= x-y <= 3 and k <= x+y <= k+5 and x != 5 and y != 3]
    assert run(strips, "--steps", "16384") == expected

    # The same 23 points admit two traversal orders. A redundant
    # quadratic bound already selected Y before paired projection.
    diamond = """%rule row : A=Y+(-2) -> B=Y+2 -> C=(-4)-Y -> D=4-Y ->
  A<=X -> X<=B -> C<=X -> X<=D -> hit X Y
%query all hit _ _"""
    prior = diamond.replace("-> hit", "-> int_lt (Y*Y) 10 -> hit")
    points = [(x, y) for x, y in product(range(-3, 4), repeat=2)
              if abs(x-y) <= 2 and abs(x+y) <= 4]
    assert run(diamond) == [f"hit {number(x)} {number(y)}" for x, y in points]
    assert run(prior) == [f"hit {number(x)} {number(y)}" for y, x in points]

    # A closed translation either imposes no restriction or contradicts
    # itself. A reflected cycle fixes X exactly when the offset is even.
    for delta in (-2**280-5, 0, 8):
        for offset in (-10, -9, 0, 1, 2**260):
            src = f"""%rule cycle : Y = X + {number(delta)} ->
  Y = {number(delta+offset)} - X -> pair X Y
%query all pair _ _"""
            roots = [] if offset % 2 else [(offset//2, offset//2+delta)]
            check(src, answers("pair", roots))
        for drift in (0, 1):
            src = f"""%rule cycle : Y = X + {number(delta)} ->
  X = Y - {number(delta+drift)} -> pair X Y
%query all pair _ _"""
            check(src, ["no_answer" if drift else "unresolved"])

    # The first two equations leave (x,y,z)=(21t,14t,10t).
    # The return edge pins 163t, including through reflected inputs.
    scaled_cycle = """p : int -> int -> int -> type = x y z =>
  not (ne (int_mul 2 x) (int_mul 3 y)) &
  not (ne (int_mul 5 y) (int_mul 7 z)) &
  not (ne (int_mul (-11) z) (sub 163 (int_mul 13 x)))
%query all p (sub 1 X) (int_add Y 2) _"""
    check(scaled_cycle, ["p 21 14 10"])
    check(scaled_cycle.replace("163", "162"), ["no_answer"])
    single = scaled_cycle.replace("%query all", "%query")
    claim, inputs = run(single, "--proof", "--range", "--bits", "-")
    assert inputs == "%inputs -20 12"
    proof.write_text(f"{claim}\n{inputs}\n")
    assert run(single, "--verify-proof", proof) == ["verified 1 LF obligation"]
    # Cancellation can refute an odd offset. With an even one the
    # integer preimages remain unbounded, as with an absorbed input.
    offset = """p : int -> int -> type = x y =>
  not (ne (int_mul 2 x) (int_add (int_mul 4 y) 1))
%query all p _ _"""
    check(offset, ["no_answer"])
    check(offset.replace("y) 1", "y) 2"), ["unresolved"])
    check(offset.replace("2 x", "0 x").replace("y) 1", "y) 4"), ["unresolved"])

    # W=4-Z is a single signed view. Z and W cannot both be multiples
    # of 3, even when the first seed is V and both readings have divisor 15.
    branches = ("not (ne (int_mul 5 z) v)", "not (ne z (int_mul 3 x))",
                "not (ne w (int_mul 3 y))")
    for order in permutations(branches):
        text = ("p : int -> int -> int -> int -> int -> type = z w v x y => "
                "not (ne w (sub 4 z)) & " + " & ".join(order) + "\n%query all p _ _ _ _ _")
        check(text, ["no_answer"])
        check(text.replace("sub 4", "sub 3"), ["unresolved"])

    # The two readings of y differ by slope 2*x-3, whose only
    # zero is nonintegral. The actual y still needs exact division.
    def band(t):
        return f"lt (int_mul (int_add {t} {t}) (int_add {t} 2)) 30"

    shared = f"""p : int -> int -> int -> type = x y z =>
  {band("x")} & {band("z")} &
  not (ne (int_mul x (int_add (int_mul 2 y) 1)) (int_add (int_mul 3 y) z))
%query all p (sub 1 X) (int_add Y 2) (sub 2 Z)"""
    pairs = product(range(-4, 3), repeat=2)
    expected = answers("p", ((x, (z-x)//(2*x-3), z) for x, z in pairs if (z-x) % (2*x-3) == 0))
    check(shared, expected, "--draw-answers")
    regrouped = shared.replace("(int_mul x (int_add (int_mul 2 y) 1))",
                               "(int_add (int_mul (int_mul 2 x) y) x)")
    check(regrouped, expected, "--draw-answers")

    # At either shifted root the equation forces z=0 for every y.
    # Excluding just one root leaves the other free. Both shifts
    # matter to the size of the intermediate interval estimates.
    h = 2**255 - 1
    t = f"(sub x {h})"
    square = f"""p : int -> int -> int -> type = x y z =>
  {band(t)} & {band("z")} & ne z 0 &
  not (ne (int_mul (int_mul {t} {t}) y) (int_add y z))
%query all p _ (sub {h} Y) _"""
    pairs = product(range(-4, 3), repeat=2)
    check(square, answers("p", ((h+x, z//(x*x-1), z) for x,z in pairs
                                if z and x*x != 1 and z%(x*x-1) == 0)))
    for root in ("1", "(-1)"):
        check(square.replace("ne z 0", f"ne {t} {root}"), ["unresolved"])

    # At x=2-z both products agree for every y. An order guard
    # can rule that out, as can disjoint runs inside overlapping hulls.
    other = "(sub 2 z)"
    joint = (f"p : int -> int -> int -> type = x y z => {band('x')} & {band(other)} & "
             f"not (ne (int_mul x y) (int_mul {other} y))")
    query = "\n%query all p (int_add X 1) (sub 3 Y) (int_add Z 2)"
    check(joint+query, ["unresolved"])
    roots = range(-4, 3)
    check(joint+f" & lt x {other}"+query,
          answers("p", ((x, 0, 2-t) for x,t in product(roots,repeat=2) if x<t)),
          "--draw-answers")
    holes = "".join(f" & ne {('x' if n%2 else other)} {number(n)}" for n in roots)
    check(joint+holes+query,
          answers("p", ((x, 0, 2-t) for x,t in product(roots,repeat=2) if not x%2 and t%2)))

    # Equality of the two coefficients requires (x, 2-z)=(3k, 2k).
    # Different holes remove k=0 and k=-1, although the hulls overlap.
    unequal = (f"p : int -> int -> int -> type = x y z => {band('x')} & {band(other)} & "
               f"not (ne (int_mul (int_mul 2 x) y) (int_mul (int_mul 3 {other}) y))")
    cuts = f" & ne x 0 & ne {other} (-2)"
    check(unequal+cuts+query, answers("p", ((x, 0, 2-t) for x,t in product(roots, repeat=2)
                                          if x and t != -2)))
    check(unequal+" & ne x 0"+query, ["unresolved"])

    # The small output requires 2*x=3*z and w=-y. Expanding about
    # Y=3 keeps the estimate for y small enough for all the writers.
    scale = 2**270 + 3
    moving = f"""p : int -> int -> int -> int -> type = w z y x =>
  not (ne w (sub (int_mul y (int_mul {2*scale} x))
  (int_mul (int_add (int_mul {3*scale} z) 1) y))) &
  ne w 0 & {band('w')} & {band('(sub 0 z)')} & {band('x')}
%query all p (sub W 2) (sub 1 Z) (sub 3 Y) (int_add X 2)"""
    check(moving, answers("p", ((w,z,-w,x) for x,z in [(-3,-2),(0,0)] for w in roots if w)))

    # The summand shared by both sides cancels. Its actual value
    # must fit even though it disappears from the final equation.
    m = 2**270 + 3
    term = f"(int_mul {m} y)"
    both = f"""p : int -> int -> int -> type = x y z =>
  {band("x")} & {band(f"(sub z {m})")} & ne x 0 &
  not (ne (int_add (int_mul x y) {term}) (int_add z {term}))
%query all p _ _ _"""
    check(both, answers("p", ((x, z//x, z) for x in range(-4, 3)
                              for z in range(m-4, m+3) if x and z%x == 0)))
    check(both.replace(term, f"(int_mul {m} {term})"), ["unresolved"])

    # A reflected cycle pins X to -3. Joining a larger component must
    # carry that fact through its new coordinates, including exclusions.
    for guard in ("", "R != 3 ->"):
        src = f"""%rule bridge : Y = X+5 -> Y = (-1)-X ->
  Q = P+1 -> R = 7-Q -> P = 0-X -> {guard} t X Y P Q R
%query all t _ _ _ _ _"""
        check(src, ["no_answer" if guard else "t (-3) 2 3 4 3"])

    # Zero is an enumeration default only when the component supplies
    # no lower bound. Explicit natural guards still impose that bound.
    for upper in (0, 1, 4):
        for guard in ("", "natural X ->"):
            src = f"""%rule shifted : X < {upper} -> Y >= 0 -> Y = X+3 ->
  {guard} pair X Y
%query all pair _ _"""
            expected = answers("pair", ((x, x+3) for x in range(0 if guard else -3, upper)))
            check(src, expected)
            rows = run(src, "--draw", "--seed", "8")
            assert sorted(r.split(") ", 1)[-1] for r in rows) == expected
    check("%rule pin : X < 5 -> Y = X+3 -> X+Y=1 -> pair X Y\n%query all pair _ _",
          ["pair (-1) 2"])

    # Increasing the gap by one takes the intersection from a singleton
    # to empty. Either query can finish without visiting 512 branches.
    for gap in (511, 512):
        src = f"""%rule near : between 0 511 X -> between 0 511 Y ->
  Y = X + {gap} -> close X Y
%query all close _ _"""
        check(src, answers("close", ((x, x+gap) for x in range(512-gap))), "--steps", "128")

    # A dead sibling must not leave constraints on either later branch.
    # Equal solutions reached by different derivations retain both paths.
    branches = """
%rule miss : between 0 6 X -> between 0 6 Y -> Y = X + 7 -> pair X Y
%rule straight : between 0 6 X -> between 0 6 Y -> Y = X + 4 -> pair X Y
%rule flip : between 0 6 X -> between 0 6 Y -> Y = 6 - X -> pair X Y
%query all pair _ _
"""
    solutions = answers("pair", ((x, y) for x in range(7) for y in (x+4, 6-x) if y <= 6))
    check(branches, solutions)
    # Pruning the empty subtree in DFS must not renumber decoder choices.
    assert run(branches, "--bits", "00")[0].endswith("need_bit 7")
    draw = ("--draw", "--seed", "42")
    rows = run(branches, *draw)
    assert rows == run(branches, *draw, "--cold")
    assert sorted(row.split(") ", 1)[1] for row in rows) == solutions
    for row in rows:
        assert run(branches, "--range", "--bits", row.split()[0]) == [row]

    # An unbounded quotient and a lane too wide to enumerate still
    # determine one product. Check both assignment producers.
    scaled = "%rule q : between 0 300000 Y -> 1000000*X+Y = 7000007 -> split X Y\n%query split _ _"
    check(scaled, ["split 7 7"], "--steps", "128")
    assert run(scaled, "--separator", "32", "auto") == run(scaled, "--air-witness", "32")

    # A wide bound on the lane can still leave a single multiple.
    # If several survive, keep every original solution. Explicitly
    # bound X in those cases to make ordinary enumeration possible.
    for width in (2**64-1, 2**64, 2**64+1, 2**260+1):
        base, period = -(2**300+13), width//2
        for sign, reflected in product((-1, 1), (False, True)):
            k = sign*period
            term = f"(int_mul {number(k)} X)"
            eq = (f"int_add {term} Y = {number(base)}" if reflected
                  else f"sub {term} Y = {number(-base)}")
            for omit in ((), (0,), (0, 2), (0, 1, 2)):
                holes = {base + j*period for j in omit}
                pairs = [(x, y) for x in range(-3, 4)
                         for y in [base + (-k if reflected else k)*x]
                         if base <= y < base+width and y not in holes]
                guards = [f"between {number(base)} {number(base+width-1)} Y", eq]
                guards.extend(f"Y != {number(n)}" for n in sorted(holes))
                if len(pairs) > 1:
                    guards.append("between (-3) 3 X")
                src = "%rule r : "+" -> ".join(guards)+" -> hit X Y\n%query all hit _ _"
                check(src, answers("hit", pairs))

    # Unless a factor can absorb zero, a finite product constrains
    # its inputs. Inverting a negative scale reverses the endpoints.
    for product_value in (-6, 6):
        src = f"""p : int -> int -> type = x y =>
  not (ne (int_mul x y) {number(product_value)})
%query all p _ _"""
        expected = answers("p", ((x, product_value//x) for x in range(-6, 7)
                                 if x and product_value%x == 0))
        check(src, expected)
        check(src, expected, "--draw-answers")
    # Only the scaled comparison supplies the upper bound on xy - x.
    # Its new endpoint must reach the shifted product even across a swap.
    for factors in ("x y", "y x"):
        src = f"p : int -> int -> type = x y => lt x (int_mul x y) & " \
              f"lt (int_mul 2 (sub (int_mul {factors}) x)) 10\n%query all p _ _"
        expected = answers("p", ((x, y) for x in range(-4, 5) for y in range(-3, 6)
                                 if 0 < x*(y-1) < 5))
        check(src, expected)
        check(src, expected, "--draw-answers")
    # Neither scaled difference gives a small window by itself.
    # The two differences are x*(y-1) and x*(y-1+h). After dividing
    # by 2 their separation fixes x, then either product fixes y.
    a, b, h, radius = 300001, 1000003, 1000000, 100000
    guards = []
    for offset, term in [(0, "x y"), (h, f"(int_add y {h}) x")]:
        diff = f"(sub (int_mul {term}) x)"
        value = a*(b-1+offset)
        expr = f"(int_add {diff} {diff})" if offset else f"(int_mul 2 {diff})"
        guards += [f"lt {2*(value-radius)-1} {expr}", f"lt {expr} {2*(value+radius)+1}"]
    for order in (guards, guards[::-1]):
        body = " & ".join(order)
        src = f"p : int -> int -> type = x y => {body}\n%query all p _ _"
        check(src, [f"p {a} {b}"], "--draw-answers")
        check(src.replace("=>", f"=> ne y {b} &"), ["no_answer"])
    # Equal numerical offsets on independent second factors cannot
    # justify the same subtraction.
    body = " & ".join(guards).replace("int_add y", "int_add z")
    check(f"p : int -> int -> int -> type = x y z => {body}\n%query p _ _ _",
          ["unresolved"])
    # The first two bands bound A = R²*V too loosely to choose it.
    # The width is less than h, enough to recover R² from R²*(V+h).
    # Reversing the displayed fields changes the input order. The two
    # signs give different private witnesses for the same public key.
    r, v, h, gap = 1234, 1000003, 3000031, 1000003
    a, width = r*r*v, 2*100001*gap
    b = 3*a
    def observations(uv, u):
        return [(f"(int_mul 2 (int_mul B {uv}))", 2*a*b, width),
                (f"(int_mul 2 (int_mul {uv} (int_add B {gap})))", 2*a*(b+gap), width),
                (f"(int_mul {u} (int_add V {h}))", r*r*(v+h), 0)]

    def bands(fields):
        return " & ".join(f"lt {z-w-1} {name} & lt {name} {z+w+1}" if w
                          else f"not (ne {name} {z})"
                          for name, (_, z, w) in zip("xyz", fields))

    square = "(int_mul R R)"
    fields = observations(f"(int_mul {square} V)", square)
    for order, private in [(fields, {f"{b} {x} {v}" for x in (r, -r)}),
                           (fields[::-1], {f"{x} {v} {b}" for x in (r, -r)})]:
        src = (f"p : int -> int -> int -> type = x y z => {bands(order)}\n%query p "
               + " ".join(e for e, _, _ in order))
        key = "p " + " ".join(str(z) for _, z, _ in order)
        check(src, [key], "--draw-answers")
        proofs = [run(src, "--proof", "--bits", bit) for bit in ("0", "1")]
        assert all(row[0] == f"%check decide : ({key})" for row in proofs)
        assert {row[1] for row in proofs} == {f"%inputs {xs}" for xs in private}

    # A may also differ from U*V by a bounded amount. That interval
    # plus the width on A still leaves less than h between endpoints.
    fields = observations("A", "U")
    src = (f"p : int -> int -> int -> int -> int -> type = x y z d e => {bands(fields)}"
           " & lt (-800001) d & lt d 800001 & not (ne d e)\n%query p "
           + " ".join(e for e, _, _ in fields)
           + f" (sub (int_mul 2 U) {2*r*r}) (sub (int_mul U V) A)")
    assert run(src, "--proof", "--bits", "-")[1] == f"%inputs {b} {a} {r*r} {v}"
    run(src, "--draw-answers", "--steps", "32", error="budget_exhausted")

    # Each product output supplies the other group. At x = u = 0
    # both y and v are arbitrary, so draining the cycle cannot certify
    # a complete finite answer set.
    cycle = """p : int -> int -> int -> int -> type = x y u v =>
  not (ne (mul x y) u) & not (ne (mul u v) x) &
  not (ne (mul x (add y 3)) 0) & not (ne (mul u (add v 3)) 0)
%query all p _ _ _ _"""
    check(cycle, ["unresolved"])
    run(cycle, "--draw-answers", error="unresolved branch")
    # Tightening one positive endpoint can make another window finite
    # without changing either sign. The two product bounds force y <= 3.
    # Substituting y = 2 gives a nonintegral x.
    c, h = 10**6+1, 100007
    guards = ["lt 1 y", f"lt (int_mul 2 (sub (int_mul x y) x)) {8*c+1}",
              f"not (ne (int_mul x (int_add y {h})) {2*c*(h+3)})"]
    for order in (guards, guards[::-1]):
        src = "p : int -> int -> type = x y => " + " & ".join(order) + "\n%query all p _ _"
        check(src, [f"p {2*c} 3"])
        check(src, [f"p {2*c} 3"], "--draw-answers")
    # Both comparisons consume the same square.
    check("p : int -> type = x => lt (sub (int_mul x x) x) 5 & "
          "lt (-100) (int_add (int_mul x x) x)\n%query all p _",
          answers("p", ((x,) for x in range(-1, 3))))
    # With both factors on one affine root, their two zeros can be
    # arbitrarily far apart. A repeated root contributes one branch.
    for k, target, roots in ((2**270+1, 0, (0, 2**270+1)), (7, 12, (3, 4)),
                             (6, 9, (3,)), (1, 1, ())):
        for reflected in (False, True):
            factor = f"(sub {k} x)" if reflected else f"(sub x {k})"
            value = target if reflected else -target
            src = f"""p : int -> type = x =>
  not (ne (int_mul x {factor}) {number(value)})
%query all p _"""
            expected = answers("p", ((x,) for x in roots))
            check(src, expected)
            check(src, expected, "--draw-answers")
    # The same reduction bounds an inequality on translated factors.
    for op, guard in (("int_add x 1", "lt (int_mul x y) 9"),
                      ("sub (-1) x", "lt (-9) (int_mul x y)")):
        src = f"""p : int -> int -> type = x y =>
  not (ne y ({op})) & {guard}
%query all p _ _"""
        sign = 1 if op.startswith("int_add") else -1
        check(src, answers("p", ((x, sign*(x+1)) for x in range(-3, 3))))
    # When the product shares the first factor's coordinate,
    # x*y = t*x + b becomes x*(y-t) = b.
    for relation in ("", "not (ne x y) & "):
        src = f"""p : int -> int -> type = x y =>
  {relation}not (ne (int_mul x y) (sub 2 x))
%query all p _ _"""
        check(src, answers("p", ((x, y) for x in range(-2, 3) for y in range(-3, 2)
                                 if x*y == 2-x and (not relation or x == y))))
    # The exterior bounds and the omitted middle interval can come
    # from different occurrences. Exclusions live in either coordinate.
    h = 2**270 + 1
    for sign in (1,-1):
        factor = f"sub x {h}" if sign == 1 else f"sub {h} x"
        src = f"""p : int -> int -> type = x y =>
  not (ne y ({factor})) & lt {-2*h-1} (int_mul x y) &
  lt (int_mul y x) {2*h+1} & ne y 0 & ne x 1 & ne x 1
%query all p _ _"""
        rows = [(x, sign*(x-h)) for x in (-1, 0, 2, h-2, h-1, h+1)]
        expected = answers("p", rows)
        check(src, expected)
        weights = ("--weight", f"{h+1}=7")
        draw = run(src, "--draw", *weights)
        assert draw == run(src, "--draw", "--cold", *weights)
        assert sorted(line.split(") ", 1)[1] for line in draw) == expected
        check(src, expected, "--draw-answers")
    # Two independently supplied gaps leave three isolated values.
    src = f"""p : int -> type = x => lt -1 x & lt x {2*h+1} &
  lt -1 (int_mul x (sub x {h})) &
  lt -1 (int_mul (sub x {h}) (sub x {2*h}))
%query all p _"""
    check(src, answers("p", [(0,), (h,), (2*h,)]))
    # Pull both sides through their affine views. These guards all
    # express x*x - x ≤ 2 on integers, with either orientation.
    for guard in ("lt (int_mul x x) (int_add x 3)",
                  "not (lt (int_add x 9) (int_add (int_mul x x) 7))",
                  "lt (sub 4 x) (sub 7 (int_mul x x))"):
        src = f"p : int -> type = x => {guard}\n%query all p _"
        check(src, answers("p", ((x,) for x in range(-1, 3))))
    # Independent factors use the same shift. Neither comparison
    # bounds a factor alone. Together they give 1 < x*(y-1) < 5.
    src = """p : int -> int -> type = x y =>
  lt (int_add x 1) (int_mul x y) & lt (int_mul x y) (int_add x 5)
%query all p _ _"""
    expected = answers("p", ((x,y) for x in range(-4,5) for y in range(-3,6)
                             if 1 < x*(y-1) < 5))
    check(src, expected)
    check(src, expected, "--draw-answers")
    # Reverse the second product and encode one comparison as a
    # difference. Both observations constrain the same shifted value.
    for guard in ("lt (int_add x 1) (int_mul x y) & lt (int_mul y x) (int_add x 5)",
                  "lt 1 (sub (int_mul x y) x) & lt (-5) (sub x (int_mul y x))"):
        check(f"p : int -> int -> type = x y => {guard}\n%query all p _ _", expected)
    # Lower endpoints of a pair of squares bound either operand
    # through their sum, even when only the sum is displayed.
    pairs = [(x,y) for x,y in product(range(-3,4),repeat=2) if x*x+y*y<10]
    for a,b in (("x","y"), ("y","x")):
        condition=f"lt (int_add (int_mul {a} {a}) (int_mul {b} {b})) 10"
        check(f"p : int -> int -> type = x y => {condition}\n%query all p _ _",
              answers("p", pairs))
    sums = [x*x+y*y for x,y in pairs]
    hidden = """p : int -> type = z => lt z 10
%query all p (int_add (int_mul X X) (int_mul Y Y))"""
    check(hidden, answers("p", ((z,) for z in sums)))
    check(hidden, answers("p", ((z,) for z in set(sums))), "--draw-answers")
    assert sorted(row.split(") ",1)[1] for row in run(hidden,"--draw")) == answers(
        "p", ((z,) for z in sums))
    # Strict and non-strict inequalities move opposite endpoints.
    for origin in (-2**270,0,2**270):
        chain=f"""p : int -> int -> int -> type = x y z =>
  lt y z & lt z {origin+3} & not (lt y x) & lt {origin-3} x
%query all p _ _ _"""
        check(chain, answers("p", ((x,y,z) for x,y,z in product(range(origin-2,origin+3),repeat=3)
                                   if x<=y<z)))
    # Regrouping a one-root product with its linear term leaves
    # the same contribution to the interval on the other coordinate.
    q, r = "(int_mul x x)", "(int_mul y y)"
    expected = answers("p", ((x,y) for x,y in product(range(-4,5),repeat=2)
                             if x*x+x+y*y<10))
    for guard in (f"lt (int_add (int_mul x (int_add x 1)) {r}) 10",
                  f"lt (int_add (int_add {q} x) {r}) 10",
                  f"lt (int_add (int_add {q} {r}) x) 10",
                  f"lt (int_add {q} {r}) (sub 10 x)"):
        src = f"p : int -> int -> type = x y => {guard}\n%query all p _ _"
        check(src, expected)
        check(src, expected, "--draw-answers")
    # Two users share the sum of squares. Accumulate both signed
    # contributions before projecting the original hidden coordinates.
    shared = "(int_add (int_mul X X) (int_mul Y Y))"
    hidden = f"""p : int -> type = z => lt z 5
%query all p (int_add (int_add {shared} X) (sub {shared} Y))"""
    totals = [2*(x*x+y*y)+x-y for x,y in product(range(-3,4),repeat=2)
              if 2*(x*x+y*y)+x-y<5]
    check(hidden, answers("p", ((n,) for n in totals)))
    check(hidden, answers("p", ((n,) for n in set(totals))), "--draw-answers")
    # Neither product gives a small search window. Adding their signed
    # observations cancels y and pins 2*(x-h), including a parity check.
    h = 2**270 + 17
    for delta in (-6, 0, 1, 6):
        src = f"""p : int -> int -> type = x y =>
  not (ne (int_mul (sub x {h}) y) {3*h}) &
  not (ne (int_mul (sub 2 y) (sub x {h})) {number(delta-3*h)})
%query all p _ _"""
        expected = [] if delta in (0,1) else [(h+delta//2, 6*h//delta)]
        check(src, answers("p", expected))
        check(src, answers("p", expected), "--draw-answers")
    # A common zero is compatible with every y.
    open_pair = """p : int -> int -> type
a : p 0 0
%query all p (int_mul X Y) (int_mul (sub 2 Y) X)"""
    check(open_pair, ["unresolved"])
    # Equal roots alone do not establish equal factors. Both systems
    # admit x=1 with arbitrarily large y, and z=0 in the first one.
    for inputs, middle, query in (("x y z", "int_mul x (sub z 1)", "_ _ _"),
                                  ("x y", "int_mul (sub x 2) (sub y 1)", "_ _")):
        src = f"""p : {"int -> "*len(inputs.split())}type = {inputs} =>
  lt 1 (int_mul x y) & lt ({middle}) 0 & lt 1 (int_mul x (sub y 2))
%query all p {query}"""
        check(src, ["unresolved"])
    # Subtract the two observed products to recover X. Their sum
    # fixes Y=h. Replaying each draw must restore the hidden tuple.
    c = 2**270+3
    h = 2**130+7
    k = c*h
    src = f"""p : int -> int -> type = z w => lt {k-h-1} z & lt z {k+h+1} &
  lt {-k-h-1} w & lt w {-k+h+1}
%query all p (int_mul X Y) (int_mul X (sub Y {2*h}))"""
    expected = answers("p", ((n*h, -n*h) for n in range(c-1,c+2)))
    check(src, expected, "--draw-answers")
    weights = ("--weight", f"{c+1}=2")
    draw = run(src, "--draw", *weights)
    assert draw == run(src, "--draw", "--cold", *weights)
    assert sorted(row.split(") ", 1)[1] for row in draw) == expected
    single = src.replace("query all", "query")
    for row in draw:
        bits, answer = row.split(") ", 1)
        text, inputs = run(single, "--range", "--bits", bits.split()[0], "--proof", *weights)
        assert inputs == f"%inputs {int(answer.split()[1])//h} {h}"
        proof.write_text(text+"\n"+inputs+"\n")
        assert run(single, "--verify-proof", proof) == ["verified 1 LF obligation"]
    # The large intermediate product exceeds a search window. Its
    # endpoints still constrain the preceding scale.
    k = 2**270+3
    src = f"""p : int -> type
c : p {6*k}
%query all p (int_mul (int_mul X {k}) Y)"""
    check(src, [f"p {6*k}"]*8)
    check(src, [f"p {6*k}"], "--draw-answers")
    for scale in (2**270+3, -(2**270+3)):
        low, high = sorted((-3*scale, 2*scale))
        src = f"""p : int -> type = z => lt {low} z & lt z {high}
%query all p (int_mul X {number(scale)})"""
        expected = answers("p", ((x*scale,) for x in range(-2, 2)))
        check(src, expected)
        check(src, expected, "--draw-answers")
    check("p : int -> type = x => lt (int_mul x x) 0\n%query all p _", ["no_answer"])
    check("p : int -> int -> type = x y => not (ne (int_mul x y) 0)\n%query all p _ _",
          ["unresolved"])

    # Decoding retains all six prior choices of Y. DFS can infer the
    # unique product from its affine image and the known scale.
    pin = """
pin : nat -> nat -> type = x y => not (lt x 0) & not (lt 11 x) &
  not (lt y 0) & not (lt 5 y) & not (ne (add (mul 10 x) y) 31)
%query all pin _ _
"""
    check(pin, ["pin 3 1"])
    assert run(pin, "--bits", "-")[0].endswith("need_bit 6")
    assert run(pin, "--draw-answers", "--seed", "7") == ["pin 3 1"]
    for path in run(pin, "--draw", "--seed", "7"):
        assert run(pin, "--range", "--bits", path.split()[0]) == [path]

    # The first solution and its AIR row must satisfy the original
    # ordered factors even when several products feed one measured sum.
    def weighted(n, target):
        pairs = [(f"r{i}", f"w{i}") for i in range(n)]
        args = " ".join(v for pair in pairs for v in pair)
        bounds = [f"lt 7 {r} & lt 9 {w} & lt {r} 13 & lt {w} 15" for r, w in pairs]

        def sum_tree(terms):
            if len(terms) == 1:
                return terms[0]
            m = len(terms)//2
            return f"(add {sum_tree(terms[:m])} {sum_tree(terms[m:])})"

        value = sum_tree([f"(mul {r} {w})" for r, w in pairs])
        return ("cost : " + "nat -> " * (2*n+1) + f"type = {args} total => " +
                " & ".join(bounds + [f"not (ne {value} total)"]) +
                f"\n%query cost {args.upper()} {target}\n")

    def total(row):
        return sum(r*w for r, w in zip(row[::2], row[1::2]))

    count = 8
    target = count * 10 * 12
    query = weighted(count, target)
    for opts in [(), ("--air-witness", "32")]:
        answer, = run(query, *opts)
        head, *fields = answer.split()
        assert head == ("$values" if opts else "cost")
        row = list(map(int, fields[:2*count]))
        assert len(row) == 2*count and total(row) == target
        assert all(8 <= r <= 12 and 10 <= w <= 14 for r, w in zip(row[::2], row[1::2]))
        assert int(fields[-1]) == target

    # An interval can contain unattainable sums. Check the exact small
    # support and retain the dead first address even at the maximum.
    pairs = list(product(range(8, 13), range(10, 15)))
    peak = 2 * max(r*w for r, w in pairs)
    for target in (peak - 12, peak - 1, peak):
        query = weighted(2, target)
        expected = answers("cost", ((*a, *b, target) for a, b in product(pairs, repeat=2)
                                    if total(a+b) == target))
        check(query.replace("%query", "%query all"), expected)
        first, = run(query)
        assert first in expected
    assert run(query, "--bits", "-")[0].endswith("need_bit 5")
    assert run(query, "--bits", "0" * 9)[0].endswith(") no_answer")
    # The maximum requires the upper endpoint of every factor. An
    # exclusion on one wire survives hull-only propagation.
    omitted = query.replace("lt 7 r0", "ne r0 12 & lt 7 r0")
    check(omitted, ["no_answer"])

print("Affine search: translated bounds, exclusions, signed cycles and checkpoint replay")
