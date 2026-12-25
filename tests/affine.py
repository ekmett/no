"""Check affine propagation against enumeration in the original coordinates."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("Usage: python3 tests/affine.py NO (without -O)")
no = Path(sys.argv[1]).resolve()


def run(src, *opts):
    source.write_text(src)
    proc = subprocess.run([no, *opts, source], text=True, capture_output=True, timeout=10)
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
        check(f"%rule path : {body} -> tuple X Y Z W. %query all tuple _ _ _ _.", expected)


with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "case.no"
    # Neither coordinate is bounded alone. Sharing the result with Y
    # imposes Y = X+5, which transfers Y's upper bound to X.
    shift = """
        pair : int -> int -> int -> type.
        step : pi (0 x : int) (0 y : int). lt -3 x -> lt y 7 -> pair x y (int_add x 5).
        %query all pair _ Y Y.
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
        ground = shift.split("%query")[0] + f"%query {answer}."
        assert run(ground, "--verify-proof", proof) == ["verified 1 LF obligation"]
    for origin, slope, scale in product((-2**271, -3, 2**271), (-1, 1), (-1, 1)):
        joined(origin, slope, scale)

    # A closed translation either imposes no restriction or contradicts
    # itself. A reflected cycle fixes X exactly when the offset is even.
    for delta in (-2**280-5, 0, 8):
        for offset in (-10, -9, 0, 1, 2**260):
            src = f"""%rule cycle : Y = X + {number(delta)} ->
                      Y = {number(delta+offset)} - X -> pair X Y.
                      %query all pair _ _."""
            roots = [] if offset % 2 else [(offset//2, offset//2+delta)]
            check(src, answers("pair", roots))
        for drift in (0, 1):
            src = f"""%rule cycle : Y = X + {number(delta)} ->
                      X = Y - {number(delta+drift)} -> pair X Y.
                      %query all pair _ _."""
            check(src, ["no_answer" if drift else "unresolved"])

    # A reflected cycle pins X to -3. Joining a larger component must
    # carry that fact through its new coordinates, including exclusions.
    for guard in ("", "R != 3 ->"):
        src = f"""%rule bridge : Y = X+5 -> Y = (-1)-X ->
                  Q = P+1 -> R = 7-Q -> P = 0-X -> {guard} t X Y P Q R.
                  %query all t _ _ _ _ _."""
        check(src, ["no_answer" if guard else "t (-3) 2 3 4 3"])

    # Zero is an enumeration default only when the component supplies
    # no lower bound. Explicit natural guards still impose that bound.
    for upper in (0, 1, 4):
        for guard in ("", "natural X ->"):
            src = f"""%rule shifted : X < {upper} -> Y >= 0 -> Y = X+3 ->
                      {guard} pair X Y. %query all pair _ _."""
            expected = answers("pair", ((x, x+3) for x in range(0 if guard else -3, upper)))
            check(src, expected)
            rows = run(src, "--draw", "--seed", "8")
            assert sorted(r.split(") ", 1)[-1] for r in rows) == expected
    check("%rule pin : X < 5 -> Y = X+3 -> X+Y=1 -> pair X Y. %query all pair _ _.",
          ["pair (-1) 2"])

    # Increasing the gap by one takes the intersection from a singleton
    # to empty. Either query can finish without visiting 512 branches.
    for gap in (511, 512):
        src = f"""%rule near : between 0 511 X -> between 0 511 Y ->
                  Y = X + {gap} -> close X Y. %query all close _ _."""
        check(src, answers("close", ((x, x+gap) for x in range(512-gap))), "--steps", "128")

    # A dead sibling must not leave constraints on either later branch.
    # Equal solutions reached by different derivations retain both paths.
    branches = """
        %rule miss : between 0 6 X -> between 0 6 Y -> Y = X + 7 -> pair X Y.
        %rule straight : between 0 6 X -> between 0 6 Y -> Y = X + 4 -> pair X Y.
        %rule flip : between 0 6 X -> between 0 6 Y -> Y = 6 - X -> pair X Y.
        %query all pair _ _.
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

print("Affine search: translated bounds, exclusions, signed cycles and checkpoint replay")
