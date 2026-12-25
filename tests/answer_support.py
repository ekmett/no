"""Compare checked scalar draws with the whole bounded source denotation."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 4:
    raise SystemExit("Usage: python3 tests/answer_support.py NO NO_CHECK NO_LEAN")
no, check, lean = (Path(arg).resolve() for arg in sys.argv[1:])
triangle = Path(__file__).resolve().parents[1] / "examples" / "pythagoras.no"


def run(*args, reject=False):
    result = subprocess.run(args, text=True, capture_output=True, timeout=15)
    if reject:
        assert result.returncode == 1 and not result.stdout, result
    else:
        assert result.returncode == 0, result
    return result.stdout.splitlines()


def argument(value):
    return f"({value})" if value < 0 else str(value)


with tempfile.TemporaryDirectory() as tmp:
    src, draws, proof = (Path(tmp) / name for name in ("source.no", "draws.no", "cert"))

    def compare(source, witnesses=None):
        draws.write_text(source.read_text().replace("%query ", "%query all "))
        keys = run(lean, "--answer-support", draws)
        assert sorted(run(no, "--draw-answers", draws)) == sorted(keys)
        if witnesses is None:
            witnesses = {key: [()] for key in keys if key != "no_answer"}
        else:
            assert sorted(keys) == sorted(witnesses)
            expected = [key for key, rows in witnesses.items() for _ in rows]
            assert sorted(run(no, draws)) == sorted(expected)
        for key, rows in witnesses.items():
            for row in rows:
                inputs = "%inputs " + " ".join(map(str, row)) + "." if row else ""
                proof.write_text(f"%check decide : ({key}).\n{inputs}")
                run(check, "--verify-proof", proof, source)
        return keys

    def record(bits, row, reject=False):
        proof.write_text("$values " + " ".join(map(str, row)) + "\n")
        run(lean, "--signed-values", str(bits), src, proof, reject=reject)

    assert len(compare(triangle)) == 2
    assert run(lean, "--answer-support", triangle) == run(lean, "--answer-support", draws)
    run(lean, "--signed-plan", "16", draws, reject=True)
    base = 1 << 270
    src.write_text(f"p : nat -> type = x => not (lt x {base}) & not (lt {base+1} x). "
                   "%query p _.")
    assert sorted(compare(src)) == [f"p {base}", f"p {base+1}"]
    src.write_text("p : int -> type = x => lt 1 x & lt x 2. %query p _.")
    assert compare(src) == ["no_answer"]

    # A scaled product bounds its own argument. The next query also
    # solves both hidden operands, one through a reflected change of
    # coordinates, the other through the displayed quadratic.
    scaled = "lt (int_mul (int_add x x) (int_add x 2)) 30"
    roots = [x for x in range(-8, 9) if 2*x*(x+2) < 30]
    src.write_text(f"p : int -> type = x => {scaled}. %query p _.")
    assert compare(src) == [f"p {argument(x)}" for x in roots]
    src.write_text(f"p : int -> int -> type = x y => {scaled} & "
                   "not (ne y (int_mul x (sub 5 x))). %query p (sub 1 X) (int_add Y 3).")
    draws.write_text(src.read_text().replace("%query ", "%query all "))
    pairs = [(x, x*(5-x)) for x in roots]
    keys = [f"p {argument(x)} {argument(y)}" for x, y in pairs]
    assert run(lean, "--answer-support", draws) == keys
    assert sorted(run(no, "--draw-answers", draws)) == sorted(keys)
    for x, y in pairs:
        proof.write_text(f"%check decide : (p {x} {y}).\n%inputs {1-x} {y-3}.")
        run(check, "--verify-proof", proof, src)
    record(8, (-4, -36, 5, -39))
    record(8, (-4, -36, 5, -38), reject=True)

    # Only exact quotients survive. The product is requested before
    # its inputs are available, and private inputs occur in Y,X order.
    ratio = "not (ne (int_mul 2 x) (int_mul 3 y))"
    integral = [(x, 2*x//3) for x in roots if 2*x % 3 == 0]
    src.write_text(f"p : int -> int -> type = x y => {scaled} & {ratio}. %query p _ _.")
    assert compare(src) == [f"p {argument(x)} {argument(y)}" for x, y in integral]
    src.write_text(f"p : int -> int -> int -> type = z y x => not (ne z (int_mul x y)) & "
                   f"{scaled} & {ratio}. %query p _ (int_add Y 2) (sub 1 X).")
    chained = {f"p {x*y} {argument(y)} {argument(x)}": [(y-2, 1-x)]
               for x, y in sorted(integral, key=lambda pair: pair[0]*pair[1])}
    assert compare(src, chained) == list(chained)
    src.write_text(f"p : int -> int -> type = x y => {scaled} & "
                   "not (ne (int_mul 2 x) (int_add (int_mul 2 y) 1)). %query p _ _.")
    assert compare(src) == ["no_answer"]
    src.write_text(f"p : int -> int -> type = x y => {scaled} & "
                   "not (ne (int_mul 2 x) (int_mul 0 y)). %query p _ _.")
    run(lean, "--answer-support", src, reject=True)

    # A coefficient known only after choosing x. Dropping the
    # exclusion exposes an unbounded slice at (x,z) = (0,0) after
    # successful earlier candidates, so no subset may be published.
    variable = (f"p : int -> int -> int -> type = x y z => {scaled} & "
                f"{scaled.replace('x', 'z')} & "
                "not (ne z (int_add (int_mul (sub (int_mul x y) x) 5) x))")
    inputs = ". %query p (sub 1 X) (int_add Y 2) (sub 2 Z)."
    src.write_text(variable + " & ne x 0" + inputs)
    nested = {f"p {argument(x)} {argument(y)} {argument(z)}": [(1-x, y-2, 2-z)]
              for x, z in product(roots, repeat=2) if x and (z+4*x) % (5*x) == 0
              for y in [(z+4*x)//(5*x)]}
    assert compare(src, nested) == list(nested)

    # At x = 0 the right side is identically zero. Exclude this
    # branch by its result, or by a fully known deferred guard.
    for guard in ("ne z 0", "ne (int_mul (int_mul x x) x) 0"):
        src.write_text(variable + f" & {guard}" + inputs)
        assert run(lean, "--answer-support", src) == list(nested)
    for extra in ("", " & ne y 0"):
        src.write_text(variable + extra + inputs)
        run(lean, "--answer-support", src, reject=True)

    # Both occurrences of the pivot supply the same cubic. Neither
    # deferred guard may disappear from the original statement.
    cube = "(int_mul (int_mul x x) x)"
    src.write_text(f"p : int -> int -> type = x y => {scaled} & lt {cube} 8 & "
                   f"ne {cube.replace('x', 'y')} 1. %query p A A.")
    assert compare(src) == [f"p {argument(x)} {argument(x)}"
                            for x in roots if x**3 < 8 and x**3 != 1]

    # Keep deriving y from x after deferring y^6. The independent
    # bound on y would make the candidate table exceed its budget.
    y3 = cube.replace("x", "y")
    wide = scaled.replace("x", "y").replace("30", "500000000")
    src.write_text(f"p : int -> int -> type = x y => {scaled} & {wide} & "
                   f"lt (int_mul {y3} {y3}) 50 & {ratio}. %query p _ _.")
    assert run(lean, "--answer-support", src) == ["p 0 0"]

    # Only x = -4 can pass. The larger coefficient overflows the
    # reconstruction bound at the final candidate x = 2.
    for k in (7, 8):
        t = "(int_add x 4)"
        high = f"(int_mul {k*10**105} {t})"
        src.write_text(f"p : int -> type = x => {scaled} & lt {cube.replace('x', t)} 1 & "
                       f"ne {cube.replace('x', high)} 1. %query p _.")
        if k == 7:
            assert run(lean, "--answer-support", src) == ["p (-4)"]
        else:
            run(lean, "--answer-support", src, reject=True)

    # A second defining equation still fixes y at x = z = 0.
    # Both must hold at every other digit.
    first = "not (ne (int_mul x y) z)"
    second = "not (ne (int_mul (int_add x 1) y) (int_add z 2))"
    bands = f"p : int -> int -> int -> type = x y z => {scaled} & {scaled.replace('x', 'z')}"
    src.write_text(f"{bands} & {first} & {second}. %query p _ _ _.")
    assert compare(src) == [f"p {argument(x)} 2 {argument(2*x)}"
                            for x in roots if 2*x in roots]

    # y occurs on both sides. Excluding x = 1 permits exact
    # division. Excluding z = 1 still leaves y free at (x,z) = (1,0).
    shared = "not (ne (int_mul x y) (int_add y z))"
    answers = sorted((x, z//(x-1), z) for x, z in product(roots, repeat=2)
                     if x != 1 and z % (x-1) == 0)
    src.write_text(f"{bands} & {shared} & ne x 1" + inputs)
    private = {f"p {argument(x)} {argument(y)} {argument(z)}": [(1-x, y-2, 2-z)]
               for x, y, z in answers}
    assert compare(src, private) == list(private)
    src.write_text(f"{bands} & {shared} & ne z 1" + inputs)
    run(lean, "--answer-support", src, reject=True)

    # A repeated visible input shares its original coordinate.
    # The hidden cast admits three different witnesses for each key.
    src.write_text("p : int -> int -> int -> int -> int -> int -> type = x c k y z h => "
                   "lt (int_mul (int_add x x) (int_add x k)) 6 & "
                   "lt (int_mul (int_add z z) (int_add z 2)) 6 & "
                   "not (ne (int_mul c y) (int_add y z)) & not (ne h 0). "
                   "%query p V V 2 _ _ (int_mul 0 (of_nat (2-T))).")
    fibers = {f"p {argument(x)} {argument(x)} 2 {argument(y)} {argument(z)} 0":
              [(0,), (1,), (2,)] for x, y, z in answers if -2 <= x <= 0 and -2 <= z <= 0}
    assert compare(src, fibers) == list(fibers)
    record(8, (0, 0, 2, 0, 0, 0, 2))
    record(8, (0, 0, 2, 0, 0, 0, 3), reject=True)

    # T = 1 gives square 0. T = 0 and T = 2 give square 1.
    # Public ranking retains all six rows in four nonuniform groups.
    src.write_text(f"p : int -> int -> int -> type = x y z => {scaled} & {ratio} & "
                   "ne z (-1). %query p _ _ "
                   "(int_add (int_mul 0 (of_nat (2-T))) (int_mul (sub T 1) (sub T 1))).")
    varying = {f"p {argument(x)} {argument(y)} {z}": [(t,) for t in range(3) if (t-1)**2 == z]
               for x, y in integral for z in range(2)}
    assert compare(src, varying) == list(varying)

    # The common coefficient cancels before division. Even when the
    # residual has no integral solution, both operands must fit.
    for exponent in (106, 107):
        c = 10**exponent
        same = f"(int_mul {c} (int_mul {c} {c}))"
        src.write_text(f"p : int -> int -> type = x y => {scaled} & ne x 1 & "
                       f"not (ne (int_add (int_mul (int_mul 2 x) y) {same}) "
                       f"(int_add (int_add (int_mul 2 y) 1) {same})). %query p _ _.")
        if exponent == 106:
            assert run(lean, "--answer-support", src) == ["no_answer"]
        else:
            run(lean, "--answer-support", src, reject=True)

    # The 5 × 4369 primary candidates use 65,535 cells. Only the
    # origin needs a second writer. An extra compatible equation at
    # that same digit would require one more cell than is available.
    edge = bands.replace("30", "16", 1).replace("30", str(2*(2185**2-1)))
    extra = "not (ne (int_mul (int_mul 2 x) y) (int_mul 2 z))"
    src.write_text(f"{edge} & {first} & {second}. %query p _ _ _.")
    assert run(lean, "--answer-support", src) == [
        f"p {argument(x)} 2 {argument(2*x)}" for x in range(-3, 2)]
    src.write_text(f"{edge} & {first} & {extra} & {second}. %query p _ _ _.")
    run(lean, "--answer-support", src, reject=True)

    # At the origin y can take many values. The retry costs 49
    # full rows per value, in addition to the 49 original rows.
    retry = f"{bands} & {first} & lt (int_mul y y) {223**2} & ne {y3} 8"
    src.write_text(retry + " & ne y 222. %query p _ _ _.")
    assert run(lean, "--answer-support", src) == [
        f"p {argument(x)} {argument(y)} {argument(x*y)}"
        for x, y in product(roots, range(-222, 222)) if y**3 != 8 and x*y in roots]
    src.write_text(retry + ". %query p _ _ _.")
    run(lean, "--answer-support", src, reject=True)

    # The inversion leaves one answer. Charge the full box before
    # discounting the fractional candidates.
    for k in (16384, 16385):
        src.write_text("p : int -> int -> type = x y => "
                       f"lt (int_mul (int_add x x) (int_add x 1)) {2*k*(k+1)} & "
                       "not (ne (int_mul 2 x) (int_mul 1000000007 y)). %query p _ _.")
        if k == 16384:
            assert run(lean, "--answer-support", src) == ["p 0 0"]
        else:
            run(lean, "--answer-support", src, reject=True)

    # The literal k is shared, while x and y come from independent
    # reflected and translated inputs. Preserve the private order X Y.
    independent = ("lt (int_mul (int_add x x) (int_add x k)) 30 & "
                   "lt (int_mul (int_add y y) (int_add y k)) 30")
    family = f"p : int -> int -> int -> type = x y k => {independent}. "
    src.write_text(family + "%query p (sub 1 X) (int_add Y 2) 2.")
    witnesses = {f"p {argument(x)} {argument(y)} 2": [(1-x, y-2)]
                 for x, y in product(roots, repeat=2)}
    assert compare(src, witnesses) == list(witnesses)
    record(8, (-4, 2, 2, 5, 0))
    record(8, (-4, 2, 2, 0, 5), reject=True)

    # X is also supplied directly. Both occurrences must still agree.
    src.write_text(f"p : int -> int -> int -> int -> type = x y k v => {independent} & "
                   "not (ne (int_add x v) 1). %query p (sub 1 X) (int_add Y 2) 2 X.")
    copies = {f"p {argument(x)} {argument(y)} 2 {argument(1-x)}": [(1-x, y-2)]
              for x, y in product(roots, repeat=2)}
    assert compare(src, copies) == list(copies)
    record(8, (-4, 2, 2, 5, 5, 0))
    record(8, (-4, 2, 2, 5, 4, 0), reject=True)

    # A direct widening restricts the first axis to naturals. Only Y
    # remains in the hidden suffix.
    src.write_text(family + "%query p (of_nat X) (int_add Y 2) 2.")
    widened = {f"p {x} {argument(y)} 2": [(y-2,)]
               for x, y in product(roots, repeat=2) if x >= 0}
    assert compare(src, widened) == list(widened)
    record(8, (0, -4, 2, -6))
    record(8, (-1, -4, 2, -6), reject=True)

    # Both displayed fields and both private inputs count toward the
    # cell limit. A larger first axis still fits on the display alone.
    def product_box(k):
        return ("p : int -> int -> type = x y => "
                f"lt (int_mul (int_add x x) (int_add x 1)) {2*k*(k+1)} & "
                "lt (int_mul (int_add y y) (int_add y 1)) 8320. "
                "%query all p (sub 1 X) (int_add Y 2).")

    src.write_text(product_box(64))
    assert run(lean, "--answer-support", src) == [
        f"p {argument(x)} {argument(y)}" for x, y in product(range(-64, 64), repeat=2)]
    src.write_text(product_box(65))
    run(lean, "--answer-support", src, reject=True)

    # Remove every root of the first quadratic. One local contradiction
    # settles even a sibling with no finite bounds, an excessive width
    # or an unsupported degree. Restoring a root must reveal that failure.
    holes = " & ".join(f"ne x {argument(x)}" for x in roots[:-1])
    empty = holes + f" & ne x {argument(roots[-1])}"
    src.write_text(f"p : int -> int -> int -> type = x y k => {independent} & {empty}. "
                   "%query p (sub 1 X) (int_add Y 2) 2.")
    assert compare(src) == ["no_answer"]
    for order in ("x y", "y x"):
        for sibling in ("lt 0 y", "lt 0 y & lt y 100000",
                        "lt (int_mul y (int_mul y y)) 7"):
            prefix = f"p : int -> int -> type = {order} => {scaled} & {sibling} & "
            query = ". %query all p (sub 1 X) (int_add Y 2)."
            src.write_text(prefix + empty + query)
            assert run(lean, "--answer-support", src) == ["no_answer"]
            src.write_text(prefix + holes + query)
            run(lean, "--answer-support", src, reject=True)

    # Only the inspected prefix is charged. At width 257 exactly 255
    # local field rows fit. An uninspected contradiction cannot count.
    siblings = [f"u{i}" for i in range(256)]
    guards = " & ".join(f"lt 0 {x}" for x in siblings)
    for slot in (254, 255):
        names = siblings[:slot] + ["x"] + siblings[slot:]
        src.write_text("p : " + "int -> "*257 + "type = " + " ".join(names) +
                       f" => {scaled} & {empty} & {guards}. %query all p" + " _"*257 + ".")
        if slot == 254:
            assert run(lean, "--answer-support", src) == ["no_answer"]
        else:
            run(lean, "--answer-support", src, reject=True)

    # One insertion supplies both occurrences of U. The earlier
    # definition of y must now precede the competing square. Using
    # the square to define y would make the final z quartic.
    src.write_text("p : int -> int -> int -> int -> int -> type = x u v y z => "
                   "lt (int_mul (int_add x x) (int_add x 2)) 64 & "
                   "not (ne u (int_add x 4)) & not (ne y (int_add u v)) & "
                   "not (ne y (int_mul x x)) & not (ne z (int_mul y y)). "
                   "%query all p X U U Y Z.")
    assert run(lean, "--answer-support", src) == ["p (-2) 2 2 4 16", "p 4 8 8 16 256"]

    # The two small spans are separated by a gap too large to enumerate.
    gap = base + 1
    edge = 2*gap + 1
    term = f"(int_mul x (sub x {gap}))"
    band = f"lt -{edge} {term} & lt {term} {edge}"
    src.write_text(f"p : int -> type = x => {band}. %query p _.")
    roots = [-1, 0, 1, 2, gap-2, gap-1, gap, gap+1]
    assert sorted(run(lean, "--answer-support", src)) == sorted(
        f"p {argument(x)}" for x in roots)
    for x in roots:
        proof.write_text(f"%check decide : (p {x}).")
        run(check, "--verify-proof", proof, src)

    # Several exclusions can overlap or split one side further.
    # x*(x-2) is negative only at 1. The second comparison excludes 2 as well.
    src.write_text(f"p : int -> type = x => {band} & not (lt (int_mul x (sub x 2)) 0)"
                   " & not (lt (int_mul x (sub x 3)) 0). %query p _.")
    assert run(lean, "--answer-support", src) == [
        f"p {argument(x)}" for x in roots if x not in (1, 2)]

    # The product is displayed first. The hidden inputs use Y then X,
    # including when a reflection turns a lower bound into a finite band.
    for relation, limit, sign in [("int_add x 1", "lt z 9", 1), ("sub (-1) x", "lt (-9) z", -1)]:
        src.write_text("p : int -> int -> int -> type = z x y => "
                       f"not (ne y ({relation})) & {limit}. %query p (int_mul Y X) X Y.")
        pairs = [(x, sign*(x+1)) for x in range(-3, 3)]
        witnesses = {}
        for z, x, y in sorted((x*y, x, y) for x, y in pairs):
            key = "p " + " ".join(map(argument, (z, x, y)))
            witnesses[key] = [(y, x)]
        assert compare(src, witnesses) == list(witnesses)

    # Both inputs give zero. At X=127 the second factor reaches 128.
    src.write_text("p : int -> type = z => not (ne z 0). "
                   "%query p (int_mul (sub X 127) (int_add X 1)).")
    compare(src, {"p 0": [(-1,), (127,)]})
    record(8, (0, -1))
    record(8, (0, 127), reject=True)
    record(16, (0, 127))
    src.write_text("p : int -> type = z => not (ne z 0). %query p (int_mul X (sub X 0)).")
    compare(src, {"p 0": [(0,)]})
    # All three ports of the product can depend on the same input.
    src.write_text("p : int -> type = x => not (ne (int_mul x x) (int_add x 2)). %query p _.")
    assert sorted(compare(src)) == ["p (-1)", "p 2"]
    # Shifting an independent factor reduces y*x = ±x + 6 to
    # x*(y ∓ 1) = 6. The roots can have either sign.
    for direction, target in ((1, "int_add x 6"), (-1, "sub 6 x")):
        src.write_text("p : int -> int -> type = x y => "
                       f"not (ne (int_mul y x) ({target})). %query p _ _.")
        expected = [f"p {argument(x)} {argument(direction + 6//x)}"
                    for x in range(-6, 7) if x and 6%x == 0]
        assert sorted(compare(src)) == sorted(expected)
    src.write_text("p : int -> type = z => lt -9 z. %query p (int_mul X (int_add X 1)).")
    run(lean, "--answer-support", src, reject=True)

    # These two observations together give 1 < x*(y-1) < 5. Shifting
    # the whole product, reflecting both sides or swapping the factors
    # between observations must leave its support unchanged.
    expected = [f"p {argument(x)} {argument(y)}" for x in range(-4, 5)
                for y in range(-3, 6) if 1 < x*(y-1) < 5]
    for guards in (
        "lt (int_add x 1) (int_mul x y) & lt (int_mul y x) (int_add x 5)",
        "lt (sub 6 (int_mul x y)) (sub 5 x) & lt (sub 1 x) (sub 6 (int_mul y x))",
        "lt 8 (sub (int_add (int_mul x y) 7) x) & lt (sub (int_add (int_mul x y) 7) x) 12",
    ):
        src.write_text(f"p : int -> int -> type = x y => {guards}. %query p _ _.")
        assert sorted(run(lean, "--answer-support", src)) == sorted(expected)
        for key in expected:
            proof.write_text(f"%check decide : ({key}).")
            run(check, "--verify-proof", proof, src)

    # A product band straddling zero has an unbounded branch unless
    # zero is explicitly excluded in the same shifted coordinates.
    band = "p : int -> int -> type = x y => lt (sub x 2) (int_mul x y) & lt (int_mul y x) (int_add x 2)"
    src.write_text(band + ". %query p _ _.")
    run(lean, "--answer-support", src, reject=True)
    src.write_text(band + " & ne (int_mul x y) x. %query p _ _.")
    assert sorted(run(lean, "--answer-support", src)) == ["p (-1) 0", "p (-1) 2", "p 1 0", "p 1 2"]

    # A computed field supplies the interval for the transformed product.
    src.write_text("p : int -> type = z => lt z 11. "
                   "%query p (int_add (int_mul X (int_add X 1)) 2).")
    compare(src, {f"p {x*(x+1)+2}": [(x,), (-1-x,)] for x in range(3)})

    # The signs of both factors matter even when neither input has
    # a finite endpoint. The reflected product contributes a square.
    src.write_text("p : int -> type = z => lt z 5. "
                   "%query p (sub (int_mul X X) (int_mul Y (sub 0 Y))).")
    sums = {}
    for x, y in product(range(-2, 3), repeat=2):
        z = x*x + y*y
        if z < 5:
            sums.setdefault(f"p {z}", []).append((x, y))
    compare(src, sums)

    # A known nonzero square rules out the unbounded X=0 branch of
    # X*Y=0. A fixed sum instead leaves two distinct completions.
    guards = "p : int -> int -> type = z h => not (ne z 0) & "
    fields = ". %query p (int_mul X Y) "
    for sign, bound, square in [(1, "lt h 6", "(int_mul X X)"),
                                (-1, "lt -6 h", "(sub 0 (int_mul X X))")]:
        src.write_text(guards + bound + fields + square + ".")
        run(lean, "--answer-support", src, reject=True)
        src.write_text(guards + bound + " & ne h 0" + fields + square + ".")
        compare(src, {f"p 0 {argument(sign*x*x)}": [(x, 0), (-x, 0)] for x in (1, 2)})
    src.write_text(guards + "not (ne h 3)" + fields + "(X+Y).")
    compare(src, {"p 0 3": [(3, 0), (0, 3)]})

    # A reflected and permuted calculation transports both endpoints
    # to the same product only when the two roots and both zeros match.
    pair = ("p : int -> int -> type = a b => lt 0 a & lt b 4. "
            "%query p (int_mul X (sub Y 3)) (int_mul (sub 3 Y) (sub 0 X)).")
    src.write_text(pair)
    compare(src, {f"p {z} {z}": [(x, 3+z//x) for x in range(-z, z+1) if x and z%x == 0]
                  for z in range(1, 4)})
    src.write_text(pair.replace("sub 3 Y", "sub 4 Y"))
    run(lean, "--answer-support", src, reject=True)

    # The two scales fix X and T even if the target comes first. The
    # fixed factor has no witness slot. The first visible difference
    # determines which real input appears first in the certificate.
    for first, inputs in (("(sub (int_mul 3 X) T)", (1000005, 3000015)),
                          ("(sub T (int_mul X 3))", (3000015, 1000005))):
        src.write_text("p : int -> int -> type = a b => not (ne a 0) & not (ne b (-2000010)). "
                       f"%query p {first} (int_add (int_mul X (-5)) T).")
        compare(src, {"p 0 (-2000010)": [inputs]})
        record(32, (0, -2000010, *inputs))
        record(32, (0, -2000010, *inputs[::-1]), reject=True)

    # Starting with a known factor or learning it from two comparisons
    # gives the same original row, even when the target is listed first.
    for scale, comparisons in (
        ("3", "not (ne (int_mul x y) t) & not (ne (int_mul 5 x) (int_add t 2000010))"),
        ("_", "not (ne (int_mul 5 x) (int_add t 2000010)) & not (ne (int_mul x y) t) "
              "& lt 2 y & lt y 4"),
    ):
        src.write_text(f"p : int -> int -> int -> type = t x y => {comparisons}. %query p _ _ {scale}.")
        assert compare(src) == ["p 3000015 1000005 3"]

    # Equal scales after reflection and distinct target roots both
    # leave X unbounded. Neither admits a new secant.
    src.write_text("p : int -> int -> type = t x => not (ne (int_mul x 3) t) & "
                   "not (ne (int_mul (-3) x) (sub 0 t)). %query p _ _.")
    run(lean, "--answer-support", src, reject=True)
    src.write_text("p : int -> int -> int -> type = t x u => not (ne (int_mul x 3) t) & "
                   "not (ne (int_mul 5 x) u). %query p _ _ _.")
    run(lean, "--answer-support", src, reject=True)

    # Each product alone permits millions of possibilities. A change
    # of offset fixes one factor and the original product fixes its peer.
    pair = ("p : int -> int -> type = x y => not (ne (int_mul x y) 3000003) & "
            "not (ne (int_mul x (int_add y 2)) 3000009). %query p _ _.")
    src.write_text(pair)
    assert compare(src) == ["p 3 1000001"]

    # Each interval is wide. Subtracting them bounds shift*x to less
    # than one shift around the midpoint. A common t cancels as well.
    shift, x, y = 1_000_000, 300_001, 1_000_003
    xy = "(int_mul x y)"
    dx = f"(int_mul x (int_add y {shift}))"
    dy = f"(int_mul (int_add x {shift}) y)"

    def wrapped(product, middle, scale, radius=100_000):
        if scale is None:
            term = f"(int_add {product} {product})"
            scale = 2
        else:
            term = f"(int_mul {product} {argument(scale)})"
        radius *= abs(scale)
        lo = argument(middle*scale - radius - 1)
        hi = argument(middle*scale + radius + 1)
        return f"lt {lo} {term} & lt {term} {hi}"

    for scale in (2, -2, 7, None):
        src.write_text("p : int -> int -> type = x y => "
                       f"{wrapped(xy, x*y, scale)} & {wrapped(dx, x*(y+shift), scale)}. %query p _ _.")
        assert compare(src) == [f"p {x} {y}"]
    for scale in (2, -3, None):
        left = wrapped(f"(sub {dx} t)", x*shift, scale)
        right = wrapped(f"(sub {dy} t)", y*shift, scale)
        src.write_text(f"p : int -> int -> int -> type = x y t => not (ne {xy} t) & "
                       f"{left} & {right}. %query p _ _ _.")
        assert compare(src) == [f"p {x} {y} {x*y}"]

    # A difference with a factor shifts its peer. Its own interval
    # remains absolute even when both copies share a sum node.
    for op, sign in (("sub", -1), ("int_add", 1)):
        left = wrapped(f"({op} {xy} x)", x*(y+sign), None)
        right = wrapped(f"({op} {dx} x)", x*(y+shift+sign), None)
        src.write_text(f"p : int -> int -> type = x y => {left} & {right}. %query p _ _.")
        assert compare(src) == [f"p {x} {y}"]

    # Half a shift leaves no integer in the resulting interval. Two
    # intervals containing zero instead leave the whole X = 0 axis.
    right = wrapped(dx, x*(y+shift) + shift//2, 2)
    src.write_text(f"p : int -> int -> type = x y => {wrapped(xy, x*y, 2)} & {right}. %query p _ _.")
    assert compare(src) == ["no_answer"]
    src.write_text(f"p : int -> int -> type = x y => {wrapped(xy, 0, 2)} & {wrapped(dx, 0, 2)}. "
                   "%query p _ _.")
    run(lean, "--answer-support", src, reject=True)

    # The two outer products determine a broad interval for a. The
    # small translation narrows c only enough to supply the final
    # secant for u. Both a and c have too many candidates to enumerate.
    u, v, h = 300_001, 1_000_003, 3_000_031
    c, w = 7-u*v, -v
    a = (c+2)*w
    b = 3*a+13

    def supplier(a, b, width):
        low = wrapped("(int_mul a b)", a*b, -2, width)
        high = wrapped(f"(int_mul a (int_add b {shift}))", a*(b+shift), None, width)
        return f"{low} & {high}"

    src.write_text("p : int -> int -> int -> int -> int -> int -> type = v c b w a u => "
                   f"not (ne (int_mul u (int_add v {h})) {u*(v+h)}) & "
                   "not (ne (sub 7 c) (int_mul u v)) & "
                   f"not (ne (int_mul (int_add c 2) (int_add w 3)) {(c+2)*(w+3)}) & "
                   "not (ne (int_mul (int_add c 2) w) a) & "
                   + supplier(a, b, 3*100_001*shift) + ". %query p _ _ _ _ _ _.")
    assert compare(src) == [f"p {v} {argument(c)} {b} {argument(w)} {a} {u}"]

    # Move a bounded residual to the other side of the equality. A
    # translation and reflection recover the original private inputs.
    a = u*v
    b = 3*a+13
    delta = f"(sub (int_mul 2 u) {2*u})"
    for relation in (f"not (ne (sub (int_mul u v) a) {delta})",
                     f"not (ne (int_mul u v) (int_add a {delta}))"):
        src.write_text("p : int -> int -> int -> int -> type = a b u v => "
                       f"{supplier(a, b, 100_001*shift)} & {relation} & "
                       f"lt (-800001) {delta} & lt {delta} 800001 & "
                       f"not (ne (int_mul u (int_add v {h})) {u*(v+h)}). "
                       "%query p (int_add A 9) _ _ (sub 0 V).")
        compare(src, {f"p {a} {b} {u} {v}": [(a-9, -v)]})

    # A cycle and the consumer waiting on it all see the same snapshot.
    # The zero branch leaves y, v and w free.
    src.write_text("p : int -> int -> int -> int -> int -> int -> type = x y u v z w => "
                   "not (ne (int_mul x y) u) & not (ne (int_mul x (int_add y 3)) 0) & "
                   "not (ne (int_mul u v) x) & not (ne (int_mul u (int_add v 3)) 0) & "
                   "not (ne (int_mul z w) x) & not (ne (int_mul z (int_add w 3)) 0). "
                   "%query all p _ _ _ _ _ _.")
    assert run(no, src) == ["unresolved"]
    run(lean, "--answer-support", src, reject=True)

    # The new y bound must reach z and then w. Their initial ranges
    # are finite and stay positive, so only a singleton can wake 2w.
    chain = ["not (ne (int_add w w) (int_add z 1))",
             "not (ne (int_add z z) (int_add y 1))"]
    for order in (chain, chain[::-1]):
        src.write_text("p : int -> int -> int -> int -> type = x y z w => "
                       "lt 0 z & lt 0 w & lt z 10000000 & lt w 10000000 & "
                       + " & ".join(order) + " & not (ne (int_mul x y) 3000003) & "
                       "not (ne (int_mul x (int_add y 2)) 3000009). %query p _ _ _ _.")
        assert compare(src) == ["p 3 1000001 500001 250001"]

    src.write_text(pair.replace("3000009", "3000010"))
    assert compare(src) == ["no_answer"]  # 2*x = 7
    src.write_text("p : int -> int -> type = a b => not (ne a 3000003) & "
                   "not (ne b 3000009). %query p (int_mul X Y) (int_mul X (int_add Y 2)).")
    compare(src, {"p 3000003 3000009": [(3, 1000001)]})

    # Both factors are translated. Reflecting and commuting one product
    # must transport its endpoints. The final exclusion still removes
    # the middle solution after interval narrowing.
    a = "(int_mul (sub x 17) (sub y 7))"
    b = "(int_mul (sub (-13) y) (sub x 17))"
    src.write_text(f"p : int -> int -> type = x y => lt 2999999 {a} & lt {a} 3000007 & "
                   f"lt (-3000067) {b} & lt {b} (-3000059) & ne {a} 3000003. %query p _ _.")
    assert compare(src) == ["p 20 1000007", "p 20 1000009"]

    # A common zero can leave the peer free. Two different peers can
    # also each be zero, so their different offsets give no slope.
    src.write_text(pair.replace("3000003", "0").replace("3000009", "0"))
    run(lean, "--answer-support", src, reject=True)
    src.write_text("p : int -> int -> int -> type = x y z => not (ne (int_mul x y) 0) & "
                   "not (ne (int_mul x (int_add z 2)) 0) & lt (-2) y & lt y 2 & "
                   "lt (-4) z & lt z 0. %query p _ _ _.")
    run(lean, "--answer-support", src, reject=True)

    # The first factor has different zeros. With x = 1 every y ≥ 5 works.
    src.write_text("p : int -> int -> type = x y => lt 4 (int_mul x y) & "
                   "lt (int_mul (sub x 2) (sub y 1)) 2 & "
                   "lt (int_mul (sub x 2) (int_add y 1)) 2. %query p _ _.")
    run(lean, "--answer-support", src, reject=True)

    # All three outputs contain the same unknown t. Subtracting from
    # the first observation fixes each factor separately, then t itself.
    src.write_text("p : int -> int -> int -> type = x y t => "
                   "not (ne (int_mul x y) t) & "
                   "not (ne (int_mul x (int_add y 2)) (int_add t 6)) & "
                   "not (ne (int_mul (int_add x 2) y) (int_add t 2000010)). %query p _ _ _.")
    assert compare(src) == ["p 3 1000005 3000015"]

    # Differences of width-three intervals still fix both factors.
    # The reflected third field leaves three private values of T.
    src.write_text("p : int -> int -> int -> type = a b c => "
                   "lt (-2) a & lt a 2 & lt 7 b & lt b 11 & lt (-3000017) c & lt c (-3000013). "
                   "%query p (sub (int_mul X Y) T) (sub (int_mul X (int_add Y 3)) T) "
                   "(sub T (int_mul (int_add X 3) Y)).")
    compare(src, {f"p {argument(i)} {9+i} {argument(-3000015-i)}": [(3, 1000005, 3000015-i)]
                  for i in (-1, 0, 1)})

    # Moving through u = 11-y reflects the target of the last product.
    src.write_text("p : int -> int -> int -> int -> int -> type = x y z w u => "
                   "not (ne (int_mul x y) 3000015) & not (ne (int_mul x (int_add y 2)) 3000021) & "
                   "not (ne u (sub 11 y)) & not (ne (int_mul z w) y) & "
                   "not (ne (int_mul (int_add w 2) (sub 0 z)) (sub u 17)). %query p _ _ _ _ _.")
    assert compare(src) == ["p 3 1000005 3 333335 (-999994)"]

    # Distinct hidden origins or opposite target signs leave infinitely
    # many witnesses, even when every displayed value is fixed.
    shared = ("p : int -> int -> int -> type = a b c => not (ne a 0) & not (ne b 0) & "
              "not (ne c 1). %query p (sub (int_mul X Y) T) (sub (int_mul X (int_add Y 2)) T) Y.")
    src.write_text(shared)
    compare(src, {"p 0 0 1": [(0, 1, 0)]})
    for text in (shared.replace(" T) Y.", " U) Y."),
                 shared.replace("ne c 1", "ne c (-1)").replace(" T) Y.", " (sub 0 T)) Y.")):
        src.write_text(text)
        run(lean, "--answer-support", src, reject=True)
        census = subprocess.run([no, "--draw-answers", src], capture_output=True, timeout=15)
        assert census.returncode == 2 and not census.stdout and b"unresolved" in census.stderr, census

    # Each independently bounded term uses the sum of *all* signed
    # occurrences of its root, irrespective of association or scale.
    for expr, value in [
        ("(int_add (int_add (int_mul X X) X) (int_mul Y Y))", lambda x, y: x*x+x+y*y),
        ("(int_add (int_mul X X) (int_add (int_mul Y Y) X))", lambda x, y: x*x+x+y*y),
        ("(int_add (int_mul 2 (int_mul X X)) (int_add (int_mul 3 (int_mul Y Y)) "
         "(sub Y (int_mul 3 X))))", lambda x, y: 2*x*x+3*y*y+y-3*x),
    ]:
        src.write_text(f"p : int -> type = z => lt z 10. %query p {expr}.")
        witnesses = {}
        for x, y in product(range(-4, 5), repeat=2):
            z = value(x, y)
            if z < 10:
                witnesses.setdefault(f"p {argument(z)}", []).append((x, y))
        compare(src, witnesses)
    # A cancelled input remains a witness coordinate. The possible
    # displayed squares alone do not certify finite support.
    src.write_text("p : int -> type = z => lt z 5. "
                   "%query p (int_add (sub X X) (int_mul Y Y)).")
    run(lean, "--answer-support", src, reject=True)

    # A shared producer contributes twice at each step. Over integers
    # x²+x is nonnegative, so the final bound forces every t to zero.
    depth = 64
    names = ["x", "y"] + [f"t{i}" for i in range(depth+1)]
    equations = ["not (ne (int_add (int_mul x x) x) t0)"]
    for i in range(depth):
        equations.append(f"not (ne (int_add (int_add t{i} y) (sub t{i} y)) t{i+1})")
    equations.append(f"lt (int_add t{depth} (int_mul y y)) 10")
    src.write_text("p : " + "int -> "*len(names) + "type = " + " ".join(names) +
                   " => " + " & ".join(equations) + ". %query p" + " _"*len(names) + ".")
    assert sorted(compare(src)) == sorted(
        f"p {argument(x)} {argument(y)}" + " 0"*(depth+1)
        for x, y in product((-1, 0), range(-3, 4)))

    # A short chain of squarings already exceeds the reconstruction
    # budget. A successful first candidate cannot mask a later failure.
    names = [f"t{i}" for i in range(18)]
    squares = [f"not (ne (int_mul {x} {x}) {y})" for x, y in zip(names, names[1:])]
    for limit in (2, 3):
        guards = ["lt 0 t0", f"lt t0 {limit}", *squares]
        src.write_text("p : " + "int -> "*len(names) + "type = " + " ".join(names) +
                       " => " + " & ".join(guards) + ". %query p" + " _"*len(names) + ".")
        if limit == 2:
            assert run(lean, "--answer-support", src) == ["p" + " 1"*len(names)]
        else:
            run(lean, "--answer-support", src, reject=True)

    # Derive each result from the independent inputs. Both sums share Y.
    # Every increasing pair is attainable by choosing Y = 0.
    for case, expected in [
        ("p : nat -> type = z => lt z 32. %query all p (X+Y).",
         [f"p {z}" for z in range(32)]),
        ("p : nat -> nat -> type = a b => lt a 11 & lt b 11 & lt a b. "
         "%query all p (X+Y) (Y+Z).",
         [f"p {a} {b}" for a in range(11) for b in range(a+1, 11)]),
        ("p : int -> int -> type = a b => lt -1 a & lt a 1600 & not (ne b 0). "
         "%query all p (int_mul X X) (sub (sub 32766 X) (sub 32766 X)).",
         [f"p {x*x} 0" for x in range(40)]),
    ]:
        src.write_text(case)
        assert run(lean, "--answer-support", src) == expected
        assert sorted(run(no, "--draw-answers", src)) == sorted(expected)

    # Reversing the expressions reverses the input slots. The displayed
    # keys are ranked by their integer tuples, independently of root sign.
    balance = ("p : int -> int -> type = a b => lt -5 a & lt a 5 & lt -5 b & lt b 5 & "
               "not (ne (int_add a b) 0) & ne a 0. %query p ")
    expressions = ("(int_mul X X)", "(sub Y 1)")
    for order in ((0, 1), (1, 0)):
        src.write_text(balance + " ".join(expressions[i] for i in order) + ".")
        rows = {}
        for x in (-2, -1, 1, 2):
            a, b = x*x, -(x*x)
            answer = tuple((a, b)[i] for i in order)
            row = tuple((x, b+1)[i] for i in order)
            rows.setdefault(answer, []).append(row)
            record(8, answer + row)
            record(8, answer + row[::-1], reject=True)
        witnesses = {}
        for answer in sorted(rows):
            key = "p " + " ".join(f"({x})" if x < 0 else str(x) for x in answer)
            witnesses[key] = rows[answer]
        assert compare(src, witnesses) == list(witnesses)

    # Four displayed sums have ten ordered completions.
    src.write_text("p : nat -> type = z => lt z 4. %query p (X+Y).")
    compare(src, {f"p {z}": [(x, z-x) for x in range(z+1)] for z in range(4)})
    assert run(lean, "--answer-support", src) == run(lean, "--answer-support", draws)
    src.write_text("p : nat -> type = z => not (ne z 0). %query p (X+1).")
    assert compare(src) == ["no_answer"]

    # Both square roots give the same key. Only one fits at eight bits
    # because 126 - (-2) reaches 128 before cancellation.
    src.write_text("p : int -> int -> type = x y => not (ne x 4) & not (ne y 0). "
                   "%query p (int_mul X X) (sub (sub 126 X) (sub 126 X)).")
    compare(src, {"p 4 0": [(-2,), (2,)]})
    for bits in (8, 16):
        record(bits, (4, 0, 2))
        record(bits, (4, 0, -2), reject=bits == 8)
    record(16, (4, 0), reject=True)

    # A square only needs an upper endpoint. A nonzero product
    # bounds both private factors even with no visible input.
    src.write_text("p : int -> type = z => lt z 10. %query p (int_mul X X).")
    compare(src, {f"p {x*x}": [(x,), (-x,)] if x else [(0,)] for x in range(4)})
    src.write_text("p : int -> type = z => not (ne z 6). %query p (int_mul X Y).")
    compare(src, {"p 6": [(x, 6//x) for x in range(-6, 7) if x and 6%x == 0]})

    # An excluded interior zero bounds the other factor even when the
    # interval crosses zero. With zero allowed, p 0 0 has infinitely many witnesses.
    factors = ("p : int -> int -> type = a z => lt -4 a & lt a 4 & ne a 0 & "
               "lt -5 z & lt z 6. %query p X (int_mul X Y).")
    src.write_text(factors)
    show = {n: f"({n})" if n < 0 else str(n) for n in range(-4, 6)}
    compare(src, {f"p {show[x]} {show[z]}": [(x, z // x)]
                  for x in range(-3, 4) if x for z in show if z % x == 0})
    src.write_text(factors.replace("ne a 0 & ", ""))
    run(lean, "--answer-support", src, reject=True)

    # A shared result has one input, even across different LF sorts.
    src.write_text("p : nat -> int -> type = a b => lt a 4 & not (ne a b). "
                   "%query p (X+1) (add X 1).")
    compare(src, {f"p {z} {z}": [(z-1,)] for z in range(1, 4)})
    # A occurs first in the query but enters arithmetic after Y and Z.
    src.write_text("p : nat -> int -> int -> int -> type = a b c d => "
                   "not (ne a 2) & not (ne b 1) & not (ne c -3) & not (ne d 2). "
                   "%query p A (int_add Y 1) (sub Z A) (int_add (of_nat A) Y).")
    compare(src, {"p 2 1 (-3) 2": [(2, 0, -1)]})
    record(8, (2, 1, -3, 2, 2, 0, -1))
    record(8, (2, 1, -3, 2, 0, -1, 2), reject=True)

    # Alternate the direction in which a bound must travel. D becomes
    # reachable through B+C and then C+D, after D+E was already visited.
    src.write_text("p : int -> int -> int -> int -> int -> type = a b c d e => "
                   "not (lt a 0) & lt a 1 & not (lt b 0) & lt b 2 & "
                   "not (lt c 0) & lt c 2 & not (lt d 0) & lt d 2 & "
                   "not (lt e 0) & lt e 2. %query p A (A+B) (C+D) (B+C) (D+E).")
    expected = {}
    for b, c, d, e in product(range(2), repeat=4):
        third = d - b
        fourth = c - third
        expected[f"p 0 {b} {c} {d} {e}"] = [(0, b, third, fourth, e - fourth)]
    compare(src, expected)

    # An inconsistent strict cycle can tighten finite endpoints one
    # integer at a time. Stop once there is no new bound information.
    cycle = ("p : int -> int -> int -> type = x y z => not (lt x 0) & lt x {} & "
             "lt x y & lt y z & lt z x. %query p A (A+B) (B+C).")
    src.write_text(cycle.format(10))
    assert run(lean, "--answer-support", src) == ["no_answer"]
    src.write_text(cycle.format(10**100))
    run(lean, "--answer-support", src, reject=True)

    # Y fixes the scale in x*Y. The disconnected two-value d and the
    # repeated Y position cannot stand in for the product incidence.
    split = ("p : int -> int -> int -> int -> int -> type = d t x y z => "
             "lt (-1) d & lt d 2 & lt 1 y & lt y 5 & not (ne (int_mul x z) t) & "
             "not (ne (int_mul 5 x) (int_add t 6000030)). %query p _ _ _ Y Y.")
    src.write_text(split)
    assert compare(src) == [f"p {d} {x*y} {x} {y} {y}" for d in (0, 1)
                            for y in (2, 3, 4) for x in [6000030//(5-y)]]
    # Only Y = 4 gives an integral x. Empty slices do not erase it.
    src.write_text(split.replace("6000030", "5"))
    assert compare(src) == ["p 0 20 5 4 4", "p 1 20 5 4 4"]
    # One unbounded slice blocks the whole census. So does a set of
    # individually small slices whose combined cell count is too high.
    src.write_text(split.replace("6000030", "0").replace("int_mul 5", "int_mul 2"))
    run(lean, "--answer-support", src, reject=True)
    src.write_text(split.replace("lt d 2", "lt d 5000"))
    run(lean, "--answer-support", src, reject=True)

    # Two products connected by x < u each need a scale choice.
    # Exchange the slots to change which scale is considered first.
    tandem = ("lt 1 y & lt y 5 & not (ne (int_mul x y) t) & "
              "not (ne (int_mul 5 x) (int_add t 6000030)) & "
              "lt 1 v & lt v 5 & not (ne (int_mul u v) r) & "
              "not (ne (int_mul 5 u) (int_add r 6000030))")
    for slots in ("txyruv", "txvruy"):
        src.write_text("p : " + "int -> "*6 + f"type = {' '.join(slots)} => "
                       + tandem + " & lt x u. %query p _ _ _ _ _ _.")
        expected = []
        for y, v in ((2, 3), (2, 4), (3, 4)):
            x, u = 6000030//(5-y), 6000030//(5-v)
            row = dict(t=x*y, x=x, y=y, r=u*v, u=u, v=v)
            expected.append("p " + " ".join(str(row[j]) for j in slots))
        assert compare(src) == expected

    # A square leaves the interval [1,2], then the gap removes 1.
    # Use that last value to ground xy before visiting a separate axis.
    src.write_text("p : int -> int -> int -> int -> type = t x y w => "
                   "lt 0 y & not (ne (int_mul y y) 4) & "
                   "not (ne (int_mul x y) t) & not (ne (int_mul 5 x) (int_add t 6000000)) & "
                   "lt (-1) w & lt w 700. %query all p _ _ _ _.")
    fixed = [f"p 4000000 2000000 2 {w}" for w in range(700)]
    assert run(lean, "--answer-support", src) == fixed
    assert sorted(run(no, "--draw-answers", src)) == sorted(fixed)

    # One unfinished descendant invalidates all siblings. Completed
    # subtrees may also exceed the shared cell limit in aggregate.
    src.write_text("p : " + "int -> "*6 + "type = t x y r u v => " +
                   tandem.replace("lt v 5", "lt v 6").replace("int_add r 6000030", "int_add r 0")
                   + " & ne x u. %query p _ _ _ _ _ _.")
    run(lean, "--answer-support", src, reject=True)
    src.write_text("p : " + "int -> "*7 + "type = t x y r u v w => " + tandem +
                   " & not (lt u x) & lt (-1) w & lt w 2000. %query p _ _ _ _ _ _ _.")
    run(lean, "--answer-support", src, reject=True)

    # Three private completions survive two connected square choices.
    # Two agree on the public key, while X-U distinguishes the third.
    src.write_text("p : " + "int -> "*7 + "type = a b c d e f g => "
                   "not (ne a 0) & not (ne b 96) & not (ne c 9) & "
                   "not (ne d 0) & not (ne e 96) & not (ne f 9) & ne g 36. "
                   "%query p (sub (int_mul X Y) T) (sub (int_mul 5 X) T) (int_mul Y Y) "
                   "(sub (int_mul U V) R) (sub (int_mul 5 U) R) (int_mul V V) (sub X U).")
    low, high = (12, -3, -36), (48, 3, 144)
    compare(src, {"p 0 96 9 0 96 9 0": [low + low, high + high],
                  "p 0 96 9 0 96 9 (-36)": [low + high]})

    # When y = 5 the two products have the same coefficients. A
    # nonzero difference contradicts their intervals. With equal
    # intervals the explicit exclusion still rules out that branch.
    released = ("p : int -> int -> int -> type = t x y => lt 1 y & lt y 6 & "
                "not (ne (int_mul x y) t) & not (ne (int_mul 5 x) (int_add t 5))")
    src.write_text(released + ". %query p _ _ _.")
    assert compare(src) == ["p 20 5 4"]
    src.write_text(released.replace("int_add t 5", "int_add t 0") + " & ne y 5. %query p _ _ _.")
    assert compare(src) == ["p 0 0 2", "p 0 0 3", "p 0 0 4"]

    # The normalized difference ranges over 5, 6, 7. Repeating an
    # exclusion cannot remove 7, which still has infinitely many inputs.
    span = ("p : int -> int -> type = x y => lt 4 (sub x y) & lt (sub x y) 8 & "
            "ne (sub y x) (-5) & ne (int_add x 1) (int_add y 7) & ne (sub x y) ")
    src.write_text(span + "7. %query p _ _.")
    assert run(lean, "--answer-support", src) == ["no_answer"]
    src.write_text(span + "6. %query p _ _.")
    run(lean, "--answer-support", src, reject=True)
    proof.write_text("%check decide : (p 10 3).")
    run(check, "--verify-proof", proof, src)

    # The two compressed roots have one key but different private
    # rows. The first witness fits in eight bits and the second does not.
    for b, m, k in [(3, 5, 96), (2**120, 2**120+1, 2**121+1)]:
        src.write_text("p : int -> int -> int -> type = a b c => not (ne a 0) & "
                       f"not (ne b {k}) & not (ne c {b*b}). %query p (sub (int_mul X Y) T) "
                       f"(sub (int_mul {m} X) T) (int_mul Y Y).")
        witnesses = [(x, y, x*y) for y in (-b, b) for x in [k//(m-y)]]
        compare(src, {f"p 0 {k} {b*b}": witnesses})
        if b == 3:
            record(8, (0, k, b*b, *witnesses[0]))
            record(8, (0, k, b*b, *witnesses[1]), reject=True)
            record(16, (0, k, b*b, *witnesses[1]))

    # Independent private products are solved in their own input rows.
    # The displayed coordinates alternate between the two components,
    # but their preimages retain the original order X Y T U V W.
    src.write_text("p : int -> int -> int -> int -> int -> int -> type = a d b e c f => "
                   "not (ne a 0) & not (ne b 96) & not (ne c 9) & "
                   "not (ne d 0) & not (ne e 96) & not (ne f 9). "
                   "%query p (sub (int_mul X Y) T) (sub (int_mul U V) W) "
                   "(sub (int_mul 5 X) T) (sub (int_mul 5 U) W) "
                   "(int_mul Y Y) (int_mul V V).")
    triples = [(12, -3, -36), (48, 3, 144)]
    compare(src, {"p 0 0 96 96 9 9": [a + b for a, b in product(triples, repeat=2)]})

    # Each repeated origin spans a bound and a product at different
    # positions. Neither the input order nor the aliases can be dropped.
    src.write_text("p : int -> int -> int -> int -> int -> int -> int -> int -> type = "
                   "t v x w y u z r => lt 1 y & lt y 5 & lt 1 v & lt v 5 & "
                   "not (ne (int_mul x z) t) & not (ne (int_mul 5 x) (int_add t 6000030)) & "
                   "not (ne (int_mul u w) r) & not (ne (int_mul 5 u) (int_add r 6000030)). "
                   "%query p _ V _ V Y _ Y _.")
    triples = [(x*y, x, y) for y in (2, 3, 4) for x in [6000030//(5-y)]]
    assert compare(src) == [f"p {t} {v} {x} {v} {y} {u} {y} {r}"
                            for (t, x, y), (r, u, v) in product(triples, repeat=2)]

    # Independent tables can settle a larger product than depth-first
    # specialization. The complete output still has to fit one budget.
    def independent_products(count):
        names = [f"{c}{i}" for i in range(count) for c in "txy"]
        rules = [f"lt 1 y{i} & lt y{i} 5 & not (ne (int_mul x{i} y{i}) t{i}) & "
                 f"not (ne (int_mul 5 x{i}) (int_add t{i} 6000030))" for i in range(count)]
        return ("p : " + "int -> " * len(names) + "type = " + " ".join(names) + " => " +
                " & ".join(rules) + ". %query all p" + " _" * len(names) + ".")

    src.write_text(independent_products(6))
    expected = ["p " + " ".join(str(v) for triple in row for v in triple)
                for row in product(triples, repeat=6)]
    assert run(lean, "--answer-support", src) == expected
    assert sorted(run(no, "--draw-answers", src)) == sorted(expected)
    src.write_text(independent_products(8))
    run(lean, "--answer-support", src, reject=True)

    # The two full intervals have too many pairs to materialize.
    # The two cube predicates can be checked on the separate axes.
    src.write_text("p : nat -> nat -> type = x y => lt x 200 & lt y 200 & "
                   "lt (mul x (mul x x)) 1000 & lt (mul y (mul y y)) 1000. %query all p _ _.")
    values = [x for x in range(200) if x**3 < 1000]
    assert run(lean, "--answer-support", src) == [
        f"p {x} {y}" for x, y in product(values, repeat=2)]

    # Fixing one source separates two wide cubic tests. The same
    # cut is available when the value came from an earlier equation.
    joint = ("p : nat -> nat -> nat -> type = s x y => lt s 2 & lt x 200 & lt y 200 & "
             "lt (mul x (mul x x)) (add 1000 s) & lt (mul y (mul y y)) (add 1000 s). "
             "%query all p _ _ _.")
    keys = [f"p {s} {x} {y}" for s in (0, 1) for x, y in product(range(10+s), repeat=2)]
    src.write_text(joint)
    assert run(lean, "--answer-support", src) == keys
    assert sorted(run(no, "--draw-answers", src)) == sorted(keys)
    src.write_text(joint.replace("lt s 2", "not (ne s 1)"))
    assert run(lean, "--answer-support", src) == [k for k in keys if k.startswith("p 1 ")]
    src.write_text(joint.replace("lt s 2", "lt s 2 & ne (mul s s) 1"))
    assert run(lean, "--answer-support", src) == [k for k in keys if k.startswith("p 0 ")]
    src.write_text(joint.replace("1000", "8000001"))
    run(lean, "--answer-support", src, reject=True)

    # x is unbounded, but y(y-1)(y-2)(y-3) for y ≥ 0 gives zero
    # or at least 24. Requiring a value of 2 or 3 closes
    # both slices. Permitting zero makes the x branch unresolved.
    consecutive = "(int_mul (int_mul (int_mul y (sub y 1)) (sub y 2)) (sub y 3))"
    open_x = ("p : int -> int -> int -> type = s x y => lt (-1) s & lt s 2 & "
              "lt s x & lt (-1) y & lt y 200 & ")
    for k in [2, 0]:
        src.write_text(open_x + f"lt (int_add s {argument(k-1)}) {consecutive} & "
                       f"lt {consecutive} (int_add s {k+1}). %query p _ _ _.")
        if k:
            assert run(lean, "--answer-support", src) == ["no_answer"]
        else:
            run(lean, "--answer-support", src, reject=True)
            proof.write_text("%check decide : (p 0 1 0).")
            run(check, "--verify-proof", proof, src)

    # The two mixed products read the same signed origin through
    # different argument positions. The excluded zero stays excluded.
    def band(scale, x):
        term = f"(mul {x} (mul {x} {x}))"
        center = f"(mul {scale} {x})"
        return (f"lt (-120) {x} & lt {x} 120 & lt (sub {center} 27) {term} & "
                f"lt {term} (add {center} 27)")

    src.write_text("p : int -> int -> int -> int -> type = s x r y => "
                   "lt (-2) s & lt s 2 & ne s 0 & "
                   f"{band('s', 'x')} & {band('r', 'y')}. %query p K X K Y.")
    expected = []
    for k in [-1, 1]:
        axis = [x for x in range(-119,120) if abs(x**3-k*x) < 27]
        expected.extend(f"p {argument(k)} {argument(x)} {argument(k)} {argument(y)}"
                        for x, y in product(axis, repeat=2))
    assert compare(src) == expected

    # Each nonzero square hides both signs. Three of four witnesses
    # for (9,9) fail at 16 bits, though the key has a valid completion.
    def shifted_square(x):
        term = f"(int_add {x} 32766)"
        return f"(int_mul {term} {term})"

    src.write_text("p : int -> int -> int -> type = s x y => lt (-1) s & lt s 2 & "
                   "lt (-1) x & lt x 2000 & lt (int_mul x (int_mul x x)) (int_add 1000 s) & "
                   "lt (-1) y & lt y 2000 & lt (int_mul y (int_mul y y)) (int_add 1000 s). "
                   f"%query p S {shifted_square('X')} {shifted_square('Y')}.")
    classes = {}
    for s, x, y in product(range(2), range(-3,4), range(-3,4)):
        classes.setdefault(f"p {s} {x*x} {y*y}", []).append((x-32766, y-32766))
    assert compare(src, classes) == sorted(classes)
    for x,y in classes['p 0 9 9']:
        record(16, (0,9,9,x,y), reject=min(x,y) < -32768)
        record(32, (0,9,9,x,y))

    # The scale already fixes x and t. Closing its small direct box
    # leaves room for w, while copying w through a join would not.
    src.write_text("p : int -> int -> int -> int -> type = y t x w => "
                   "lt 1 y & lt y 5 & not (ne (int_mul x y) t) & "
                   "not (ne (int_mul 5 x) (int_add t 6000030)) & lt (-1) w & "
                   "lt w 3000 & lt w (int_add y 3000). %query all p _ _ _ _.")
    assert run(lean, "--answer-support", src) == [
        f"p {y} {x*y} {x} {w}" for y in (2,3,4) for x in [6000030//(5-y)] for w in range(3000)]

    # A single large component can consume most of the allowance. In
    # either coordinate order the three small parts have one row each.
    for names in ["d t x y z w", "t x y d z w"]:
        src.write_text("p : " + "int -> " * 6 + f"type = {names} => "
                       "lt 1 y & lt y 5 & not (ne (int_mul x y) t) & "
                       "not (ne (int_mul 5 x) (int_add t 5)) & lt (-1) d & lt d 5000 & "
                       "lt (-1) z & lt z 1 & lt (-1) w & lt w 1. %query all p _ _ _ _ _ _.")
        rows = run(lean, "--answer-support", src)
        static = {"t": 20, "x": 5, "y": 4, "z": 0, "w": 0}
        assert rows == ["p " + " ".join(str(d if k == "d" else static[k]) for k in names.split())
                        for d in range(5000)]

    # At y = 2, x can still take any value. An independent triangle of
    # bits closes the whole product. A third color makes it unresolved.
    partial = ("p : int -> int -> int -> nat -> nat -> nat -> type = t x y a b c => "
               "lt 1 y & lt y 5 & not (ne (int_mul x y) t) & not (ne (int_mul 2 x) t) & "
               "lt a 2 & lt b 2 & lt c 2 & ne a b & ne b c & ne a c. %query all p _ _ _ _ _ _.")
    src.write_text(partial)
    assert run(lean, "--answer-support", src) == ["no_answer"]
    src.write_text(partial.replace("lt c 2", "lt c 3"))
    run(lean, "--answer-support", src, reject=True)

    # A single displayed tuple can still have unbounded or excessive
    # hidden support. Neither case justifies reporting an empty set.
    for expression in ("int_mul X 0", "int_add X Y"):
        src.write_text(f"p : int -> type = z => not (ne z 0). %query p ({expression}).")
        run(lean, "--answer-support", src, reject=True)
    src.write_text("p : nat -> type = z => not (ne z 65536). %query p (X+Y).")
    run(lean, "--answer-support", src, reject=True)

    # The transparent version exposes t, the opaque one hides it. Multiple
    # t values project to one key. An extra rule duplicates one such key.
    guards = ("lt -4 x & lt x 4 & lt n 4 & lt -3 t & lt t 3 & "
              "ne x c & lt (add x (mul t t)) n")
    src.write_text("walk : int -> int -> nat -> int -> int -> type = x y n c t => "
                   + guards + ". %query walk X X _ (-1) _.")
    rows = compare(src)
    expected = {row.rsplit(" ", 1)[0] for row in rows}
    assert len(rows) == 42 and len(expected) == 14
    draws.write_text("walk : int -> int -> nat -> int -> type. one = 1. same : walk 0 0 one (-1). "
                     "step : pi (0 x : int) (0 n : nat) (0 c : int) (0 t : int). "
                     + guards.replace(" & ", " -> ") + " -> walk x x n c. "
                     "%query all walk X X _ (-1).")
    for options in (["--weight", "same=9"], ["--weight", "step=3", "--cold", "--adaptive"]):
        assert sorted(run(no, "--draw-answers", *options, draws)) == sorted(expected)

    # The full box exceeds the budget. A repeated query variable and
    # an explicit equality each leave one axis.
    for ask, eq in (("X X", "lt y 256"), ("_ _", "not (ne y x)")):
        src.write_text(f"p : nat -> nat -> type = x y => lt x 256 & {eq}. %query p {ask}.")
        assert sorted(run(lean, "--answer-support", src)) == sorted(f"p {i} {i}" for i in range(256))

    # The finite bound comes last. The pin contributes a signed shift
    # and the sum reflects it. A second equation must still be checked.
    dependent = ("p : int -> int -> nat -> int -> type = x y z k => "
                 "not (ne (add x k) y) & not (ne (add y z) 63) & lt z 6")
    for offset in (63, 64):
        src.write_text(f"{dependent} & not (ne (add z y) {offset}). %query p _ _ _ (-7).")
        expected = [f"p {70-i} {63-i} {i} (-7)" for i in range(6)]
        assert sorted(compare(src)) == (sorted(expected) if offset == 63 else ["no_answer"])

    # The signed endpoints lie on different members of one group.
    src.write_text("p : int -> int -> type = x y => lt -2 x & lt -2 y & "
                   "not (ne (add x y) 0). %query p _ _.")
    assert sorted(run(lean, "--answer-support", src)) == sorted(["p (-1) 1", "p 0 0", "p 1 (-1)"])

    # Reindex every use of a repeated argument, including bounds
    # supplied only on its later occurrence or through a pin.
    src.write_text("p : int -> int -> int -> type = x y z => lt -3 y & "
                   "not (ne (sub z 4) y). %query p X X 3.")
    assert compare(src) == ["p (-1) (-1) 3"]

    # No integer x satisfies those two comparisons. The proof can
    # close this query without visiting any value of the other axis.
    src.write_text("p : int -> int -> type = x y => lt 0 x & lt x 1 & "
                   "lt 0 y & lt y 100000000000. %query p _ _.")
    assert run(lean, "--answer-support", src) == ["no_answer"]

    # A nonsquare empties its component even without a contradictory
    # pair of bounds. The other axis may be unbounded or simply too wide.
    for guards in ("lt 0 y & lt y 100000000000", "ne y 5"):
        square = ("p : int -> int -> type = x y => not (ne (int_mul x x) 2) & "
                  f"{guards}. %query p _ _.")
        src.write_text(square)
        assert compare(src) == ["no_answer"]
        src.write_text(square.replace("x x) 2", "x x) 1"))
        run(lean, "--answer-support", src, reject=True)

    for guards in ("not (ne (add x y) 1)", "lt 0 x & lt x 2 & lt 0 y & lt y 100000000000"):
        src.write_text(f"p : int -> int -> type = x y => {guards}. %query p _ _.")
        run(lean, "--answer-support", src, reject=True)
    for guards in ("lt x 3", "lt 0 x & lt x 100000000000"):
        src.write_text(f"p : int -> type = x => {guards}. %query p _.")
        run(lean, "--answer-support", src, reject=True)

print("Bounded scalar support: affine coordinates, exact keys and private witnesses")
