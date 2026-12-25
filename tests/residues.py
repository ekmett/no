"""Arithmetic rejection must preserve the answers of exact enumeration."""
from itertools import permutations, product
from operator import add, mul, sub
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Usage: python3 tests/residues.py NO [BASELINE] (without -O)")
no = Path(sys.argv[1]).resolve()
baseline = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None


def solve(binary, *args):
    p = subprocess.run([binary, *args, source], check=True, capture_output=True,
                       text=True, timeout=10)
    return p.stdout.splitlines()


def minimum_steps(binary, answers):
    """Optional comparison using the existing DFS budget, independent of time."""
    lo, hi = 0, 1_000_000
    assert solve(binary) == answers
    while hi > lo + 1:
        mid = (lo + hi) // 2
        lines = solve(binary, "--steps", str(mid))
        if "budget_exhausted" in lines:
            lo = mid
        else:
            assert lines == answers
            hi = mid
    return hi


def number(n):
    return f"({n})" if n < 0 else str(n)


def translated(base, drift):
    # X = base + Y + 5. The two scales are even, so adding one to
    # the right-hand side refutes the whole interval before branching.
    scale = -(2**260 + 2)
    source.write_text(f"""
        %rule r : between {number(base)} {number(base+63)} X ->
                  X != {number(base+9)} -> between 0 63 Y ->
                  S = int_mul {number(scale)} (sub X {number(base)}) ->
                  S = int_add (int_mul {number(scale)} Y) {number(5*scale+drift)} ->
                  meet X Y.
        %query all meet _ _.
    """)
    if drift:
        assert solve(no, "--steps", "128") == ["no_answer"]
        assert "need_bit" in solve(no, "--bits", "-")[0]
    else:
        expected = [f"meet {number(base+y+5)} {y}" for y in range(59) if y != 4]
        assert sorted(solve(no)) == sorted(expected)


def overlap(stride, width, holes, shared):
    # Keep the reversed lane explicit. A repeated query variable additionally
    # constrains the two tile indices to denote the same value.
    guard = "ne i 2 & ne j 1 &" if holes else ""
    indices = "I _ I" if shared else "_ _ _"
    before = after = 0
    for shift in range(4 * stride):
        source.write_text(f"""
            meet : nat -> nat -> nat -> nat -> nat -> nat -> nat -> type =
              k s i u j v w =>
                not (lt i 0) & not (lt 3 i) &
                not (lt u 0) & not (lt {width-1} u) &
                not (lt j 0) & not (lt 3 j) &
                not (lt v 0) & not (lt {width-1} v) &
                not (lt w 0) & not (lt {width-1} w) &
                {guard} not (ne (add v w) {width-1}) &
                not (ne (add (mul {stride} i) u) s) &
                not (ne (add (add (mul j {stride}) w) k) s).
            %query all meet {shift} _ {indices} _ _.
        """)
        expected = [
            f"meet {shift} {stride*i+u} {i} {u} {j} {v} {w}"
            for i, j in product(range(4), repeat=2)
            if not (shared and i != j or holes and (i == 2 or j == 1))
            for u, v, w in product(range(width), repeat=3)
            if v + w == width-1 and stride*i+u == stride*j+w+shift
        ]
        found = solve(no)
        assert sorted(found) == sorted(expected or ["no_answer"]), (shift, found, expected)
        if baseline and stride == 8:
            before += minimum_steps(baseline, found)
            after += minimum_steps(no, found)
    if before:
        print(f"Overlap DFS, holes={holes}, {before} -> {after} steps")


with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp)/"case.no"
    # Interleaved ranges are disjoint by parity. A small work budget should
    # suffice to reject them without visiting all 64 branches.
    for odd in ("2*Y+1", "2*Y-1", "1-2*Y"):
        source.write_text(f"""
            %rule split : between 0 63 X -> between 0 63 Y ->
                          S = 2*X -> S = {odd} -> split S X Y.
            %query all split _ _ _.
        """)
        assert solve(no) == ["no_answer"]
        early = solve(no, "--steps", "128")
        assert early == ["no_answer"], early
        # The rejected subtree must still have its original decoding address.
        assert "need_bit" in solve(no, "--bits", "-")[0]
        assert solve(no, "--bit-depth", "0", "--cold") == ["depth_exhausted"]

    # Both inputs span every residue. The diagonal excludes the target
    # class, but replacing the second X with Y admits actual witnesses.
    for op, evaluate, shift in [("+", add, 1), ("-", sub, 1), ("*", mul, 2)]:
        case = f"""
            %rule test : between 0 63 X -> between 0 63 Y ->
                         S = X{op}X -> S = 4*Y+{shift} -> hit X Y.
            %query all hit _ _.
        """
        source.write_text(case)
        assert solve(no, "--steps", "128") == ["no_answer"]
        assert solve(no, "--bits", "-") == ["- [0/1, 1/1) need_bit 64"]

        independent = case.replace(f"X{op}X", f"X{op}Y")
        source.write_text(independent)
        expected = sorted(f"hit {x} {y}" for x, y in product(range(64), repeat=2)
                          if evaluate(x, y) == 4*y+shift)
        assert sorted(solve(no)) == expected

        # Draw through both clauses. The dead first clause still occupies
        # the lower half of the address space, even with checkpoints.
        dead = case.split("%query")[0].replace("%rule test", "%rule miss")
        source.write_text(dead + independent)
        draw = ("--draw", "--seed", "42")
        rows = solve(no, *draw)
        assert rows == solve(no, *draw, "--cold")
        assert all(r.startswith("1") for r in rows)
        assert sorted(r.split(") ", 1)[1] for r in rows) == expected

    # Y = k ± X for odd k. Sums and differences are odd and products
    # are even. On the live branch, both exclusions survive the link.
    for k in (63, -7, 2**300+3, -(2**320+5)):
        for reflected in (True, False):
            lo = k-63 if reflected else k
            relation = f"sub {number(k)} X" if reflected else f"int_add {number(k)} X"
            for op, evaluate, parity in [("int_add", add, 1), ("sub", sub, 1), ("int_mul", mul, 0)]:
                case = f"""
                    %rule tied : between 0 63 X -> between {number(lo)} {number(lo+63)} Y ->
                        X != 11 -> Y != {number(lo+9)} -> Y={relation} ->
                        S={op} X Y -> S=int_add (int_mul 2 Z) {{}} -> tied X Y Z.
                    %query all tied _ _ _.
                """
                source.write_text(case.format(1-parity))
                assert solve(no, "--steps", "128") == ["no_answer"]
                assert "need_bit" in solve(no, "--bits", "-")[0]
                source.write_text(case.format(parity))
                expected = []
                for x in range(64):
                    y = k-x if reflected else k+x
                    if x != 11 and y != lo+9:
                        z = (evaluate(x, y)-parity)//2
                        expected.append(f"tied {x} {number(y)} {number(z)}")
                assert sorted(solve(no)) == sorted(expected), (k, reflected, op)

    # A literal scaling joins two input roots without identifying
    # them. The odd residues flip between k=3 and k=5. The even k
    # also determines Y from X, though it has no inverse modulo 64.
    for k, offset, shift, reverse in [
        (3, 0, 2, False), (5, 0, 2, False), (2, 0, 2, False),
        (-(2**320+3), 2**278+5, -(2**300+1), False),
        (-3, 0, -(2**300+2), True),
    ]:
        left = f"(sub {offset} X)" if offset else "X"
        right = "sub" if reverse else "int_add"
        for rem in range(4):
            source.write_text(f"""
                %rule via : between 0 63 X -> X != 11 ->
                    Y={right} {number(shift)} (int_mul {left} {number(k)}) ->
                    S=int_mul Y X -> S=int_add (int_mul 4 Z) {rem} -> p X Y Z.
                %query all p _ _ _.
            """)
            expected = []
            for x in range(64):
                u = k*(offset-x if offset else x)
                y = shift-u if reverse else shift+u
                if x != 11 and x*y % 4 == rem:
                    expected.append(f"p {x} {number(y)} {number((x*y-rem)//4)}")
            if expected:
                assert sorted(solve(no)) == sorted(expected)
            else:
                assert solve(no, "--steps", "128") == ["no_answer"]
                assert solve(no, "--bits", "-") == ["- [0/1, 1/1) need_bit 63"]

    # An unrelated product precedes the useful one in either pass.
    for order in permutations(["Y=3*X+2", "S=X*Y", "S=4*Z+3"]):
        for seed in ("", "between 0 63 H ->"):
            source.write_text(f"""
                %rule via : {seed} B=2*A+1 -> T=A*B -> T=2*U+1 ->
                    {" -> ".join(order)} -> p X Y Z.
                %query all p _ _ _.
            """)
            assert solve(no, "--steps", "128") == ["no_answer"]

    # Neither separate roots nor the map Y=2*X+1 implies an even product.
    for link, allows in [
        ("T=X+5 -> T<69 -> U=63-Y -> U<64", lambda x, y: True),
        ("Y=2*X+1", lambda x, y: y == 2*x+1),
    ]:
        source.write_text(f"""
            %rule separate : between 0 63 X -> between 0 63 Y -> between 0 63 Z ->
                {link} -> S=X*Y -> S=2*Z+1 -> separate X Y Z.
            %query all separate _ _ _.
        """)
        expected = [f"separate {x} {y} {x*y//2}" for x, y in product(range(64), repeat=2)
                    if x*y % 2 and x*y < 128 and allows(x, y)]
        assert expected and sorted(solve(no)) == sorted(expected)

    # Rejecting the first clause during ordinary DFS cannot remove
    # its paid decoder interval or constrain the second clause.
    source.write_text("""
        %rule odd : between 0 7 X -> between 0 7 Y -> between 0 7 Z ->
            Y=7-X -> S=X*Y -> S=2*Z+1 -> hit X Y Z.
        %rule even : between 0 7 X -> between 0 7 Y -> between 0 7 Z ->
            Y=7-X -> S=X*Y -> S=2*Z -> hit X Y Z.
        %query all hit _ _ _.
    """)
    assert solve(no, "--bits", "0") == ["0 [0/2, 1/2) need_bit 8"]
    expected = [f"hit {x} {7-x} {x*(7-x)//2}" for x in range(8)]
    assert sorted(solve(no)) == expected
    draws = solve(no, "--draw", "--seed", "101")
    assert draws == solve(no, "--cold", "--draw", "--seed", "101")
    assert all(r.startswith("1") for r in draws)
    assert sorted(r.split(") ", 1)[1] for r in draws) == expected

    # S and V have opposite parity, in either declaration order.
    # Interleave a second root with compatible product writers.
    # The unrelated narrow domain must not disable the root meet.
    facts = ["Y=X+1", "S=X*Y", "S=V+1", "V=2*Z"]
    other = ["B=A+1", "T=A*B", "T=R+2", "R=2*J"]
    for order in permutations(facts):
        for extra in ([], ["between 0 63 H"]):
            body = " -> ".join(extra + list(order[:2]) + other + list(order[2:]))
            source.write_text(f"%rule root : {body} -> p X Y Z. %query all p _ _ _.")
            assert solve(no, "--steps", "128") == ["no_answer"], body

    source.write_text("""
        %rule wide : between 0 4095 X -> between 0 4095 Y -> between 0 4095 Z ->
            Y=X+1 -> S=X*Y -> S=2*Z+1 -> p X Y Z.
        %query all p _ _ _.
    """)
    assert solve(no, "--steps", "128") == ["no_answer"]
    assert solve(no, "--bits", "-") == ["- [0/1, 1/1) need_bit 4096"]

    # A square requires no unit edge on its input. Reflect its output
    # through a negative pooled offset congruent to 2 modulo 4.
    for extra in ("", "between 0 63 H ->"):
        source.write_text(f"""
            %rule square : {extra} S=X*X -> S=sub (-{2**300+2}) V ->
                V=int_mul (-4) Z -> square X Z.
            %query all square _ _.
        """)
        assert solve(no, "--steps", "128") == ["no_answer"]

    # Opposite parities on DIFFERENT output roots are compatible.
    # Both products read the same X. Compare the original coordinates.
    for high in (31, 95):
        source.write_text(f"""
            %rule coexist : between 0 {high} X -> Y=X+1 -> S=X*Y -> S=V+2 ->
                T=X*X -> T=U+1 -> V=2*Z -> U=2*J -> both X Y Z J.
            %query all both _ _ _ _.
        """)
        expected = [f"both {x} {x+1} {(x*(x+1)-2)//2} {(x*x-1)//2}"
                    for x in range(1, high+1, 2)]
        assert sorted(solve(no)) == sorted(expected)

    # Keep a smaller period when the full residue rectangle is dense.
    # The shifted odd factors agree on parity but disagree modulo four.
    for x, y, target in [("2*I", "2*J", "2*K+1"), ("4*I+1", "4*J+3", "4*K+1")]:
        source.write_text(f"""
            %rule dense : between 0 15 I -> between 0 15 J -> X={x} ->
                          Y={y} -> X*Y=S -> between 0 12 K -> S={target} -> dense S.
            %query all dense _.
        """)
        assert solve(no, "--steps", "128") == ["no_answer"]
        assert "need_bit" in solve(no, "--bits", "-")[0]

    for base in (-33, 2**256-1, -(2**320+5)):
        translated(base, 0)
        translated(base, 1)

    for stride, width in [(3, 4), (5, 3), (8, 4)]:
        for holes in (False, True):
            overlap(stride, width, holes, shared=False)
    overlap(5, 3, holes=False, shared=True)

    # A hole outside an interval or in a different cycle cannot remove a
    # supported residue. Exercise wraparound and wide domains at both edges.
    for lo, hi, removed, wanted in [(0, 64, 0, 64), (62, 67, 1, 65), (62, 125, 126, 62)]:
        source.write_text(f"""
            %rule hit : between {lo} {hi} X -> X != {removed} ->
                        between 0 1 Y -> 2*X = {2*wanted}+Y -> hit X Y.
            %query all hit _ _.
        """)
        assert solve(no) == [f"hit {wanted} 0"]

    # No lower bound is implied by an upper bound. X is solved by inversion.
    source.write_text("""
        %rule neg : between 1 3 Y -> X < 20 -> X+Y=0 -> neg Y X.
        %query all neg _ _.
    """)
    assert sorted(solve(no)) == [f"neg {i} (-{i})" for i in range(1, 4)]

    # The projected factors must use their mathematical values, including
    # the inline escape pattern 2**256-1 and arbitrarily wide magnitudes.
    for scale in (-3, 2**80+1, 2**256-1, -(2**320+17)):
        source.write_text(f"""
            %rule scaled : between 0 3 X -> between 0 3 Y ->
                           {number(scale)}*X - {number(scale-1)}*Y = 1 -> scale X Y.
            %query all scale _ _.
        """)
        assert sorted(solve(no)) == [f"scale {i} {j}" for i, j in product(range(4), repeat=2)
                                     if scale*i - (scale-1)*j == 1]

    # Distinct squares can share a residue. Check the exact values too.
    for size in (7, 11):
        source.write_text(f"""
            %rule sq : between 0 {size} X -> between 0 {size} Y ->
                       X*X = Y*Y -> sq X Y.
            %query all sq _ _.
        """)
        assert sorted(solve(no)) == sorted(f"sq {i} {i}" for i in range(size+1))
print("Residues: exact answers across strides, shifts, exclusions, aliases and signed inversion")
