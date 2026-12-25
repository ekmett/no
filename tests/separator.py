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
    assert p.returncode == (2 if reject else 0), (args, p, source.read_text())
    if reject:
        assert not p.stdout and p.stderr, p
    return p


def separate(arg, *, bits=16, reject=False, options=()):
    p = run(no, *options, "--separator", str(bits), str(arg), source, reject=reject)
    if reject:
        return p.stderr
    stats = dict(item.split("=", 1) for item in p.stderr.split() if "=" in item)
    assert p.stdout, p
    rows = [] if p.stdout == "no_answer\n" else p.stdout.splitlines()
    assert all(row.startswith("$values ") for row in rows), p
    assert int(stats["witnesses"]) == len(rows) == len(set(rows)), p
    if rows and lean:
        plan.write_text(run(no, "--air", str(bits), source).stdout)
        answer.write_text(p.stdout)
        run(lean, plan, answer)
    return rows, {k: int(stats[k]) for k in ("interval", "residues", "exclusions")}


def tiled(pitch, width, shift, holes, *, origin=0, reverse=False, shared=False):
    # Derive the exact reference directly from the original relation.
    # Enumerate even the lane whose reversal determines its partner.
    assignments = [
        (shift, origin + pitch*i + u, i, u, j, v, w)
        for i, j in product(range(4), repeat=2)
        if not (holes and (i == 2 or j == 1) or shared and i != j)
        for u, v, w in product(range(width), repeat=3)
        if v+w == width-1 and pitch*i+u == pitch*j+w+shift
    ]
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
    if shared:
        # Removing S leaves a path through I. This is not a one-variable cut.
        separate(2, reject=True)
        return
    bits = 320 if origin.bit_length() > 16 else 16
    rows, counters = separate(2, bits=bits)
    assert len(rows) == len(assignments), (source.read_text(), assignments, rows)
    if lean and assignments:
        # Recover each record from its source-level tuple. This avoids
        # baking the compiler's order of auxiliary wires into the oracle.
        records = []
        for xs in assignments:
            answer.write_text("$values " + " ".join(map(str, xs)) + "\n")
            records.append(run(lean, "--relation-values", source, plan, answer).stdout.strip())
        assert sorted(rows) == sorted(records), (rows, records)
    b, m, e = (counters[k] for k in ("interval", "residues", "exclusions"))
    addresses = {row[1] for row in assignments}
    assert b >= m >= e >= len(addresses), (counters, assignments)
    # For disjoint tiles in one short span each address determines its
    # private coordinate pair. Dropping an excluded tile is then exact.
    if pitch >= width and 3*pitch+width <= 64:
        # Independent projections from the two sets of possible addresses.
        box = range(shift, 3*pitch+width)
        mask = [s for s in box if s%pitch < width and (s-shift)%pitch < width]
        assert (b, m, e) == (len(box), len(mask), len(addresses)), (shift, holes, counters)
    return b, m, e


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source, plan, answer = (root / name for name in ("case.no", "plan", "answer"))
    for holes in (False, True):
        totals = [sum(stage) for stage in zip(*(tiled(8, 4, k, holes) for k in range(32)))]
        print("Missing tiles" if holes else "Dense", *totals)
    for pitch, width in [(3, 4), (5, 3), (16, 2)]:
        for k in (0, 1, pitch, 3*pitch):
            tiled(pitch, width, k, True, origin=2**260+17, reverse=True)
    separate(1, reject=True)  # A public constant cannot serve as a choice.
    tiled(8, 4, 1, False, shared=True)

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
