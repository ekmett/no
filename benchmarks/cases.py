"""Each benchmark is a single query with a finite set of valid first answers."""
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
SOLUTION = "987654321246173985351928746128537694634892157795461832519286473472319568863745219"


@dataclass(frozen=True)
class Case:
    program: str
    query: str
    answers: tuple[str, ...]
    batch: int = 1
    path: Path | None = None
    validate: Callable[[str], bool] | None = None
    twelf: Path | None = None
    control: "Case | None" = None


def sudoku(form, count):
    source = "list-sudoku.no" if form == "list" else "sudoku.no"
    program, query = (EXAMPLES / source).read_text().split("%query")
    clues = "".join((EXAMPLES / "sudoku.clues").read_text().split())
    if "".join(re.findall("[_0-9]", query)).replace("_", "0") != clues:
        raise ValueError(f"{source} no longer matches sudoku.clues")
    if count != 17:
        values = iter("_" * (81 - count) + SOLUTION[81 - count:])
        query = re.sub("[_0-9]", lambda _: next(values), query)
    rows = [list(map(int, SOLUTION[i:i+9])) for i in range(0, 81, 9)]
    answer = "sudoku " + str(rows) if form == "list" else "puzzle " + " ".join(SOLUTION)
    return Case(program, "%query" + query, (answer,), path=EXAMPLES / source if count == 17 else None)


def diagonal_grid():
    # The row shifts run through every multiple of four within a band
    # and advance one place between bands. Each row has one forced gap.
    rows = [[1 + (4*(r % 4) + r//4 + c) % 16 for c in range(16)] for r in range(16)]
    clues = [[None if r == c else x for c, x in enumerate(row)] for r, row in enumerate(rows)]
    program = (EXAMPLES / "grid_layout.no").read_text() + """
%use constraints
sudoku : grid -> nat -> type
board : blocks B Rows Blocks -o columns Rows Cols -o
  each {row} Rows (permutation (mul B B)) -o
  each {row} Cols (permutation (mul B B)) -o
  each {row} Blocks (permutation (mul B B)) -o
  sudoku Rows B
"""
    query = f"%query sudoku {clues} 4\n".replace("None", "_")
    return Case(program, query, (f"sudoku {rows} 4",))


def sequence(numbers):
    tail = "nil"
    for n in reversed(numbers):
        head = "(s " * n + "z" + ")" * n
        tail = f"(cons {head} {tail})"
    return tail


def hoas_cases():
    program = Path(__file__).with_name("hoas.no").read_text()
    reference = Path(__file__).with_name("hoas.elf")
    literals = ("(lit z)", "(lit (s z))", "(lit (s (s z)))")
    cases = {}
    rotate, identity = "rotate", "id"
    for n in (1, 2, 4, 8, 16, 32):
        # Applying rotate to f maps (a,b,c) to f(b,c,a). The Church
        # selector first therefore picks argument n modulo three.
        term = f"(apply {rotate} first)"
        for literal in literals:
            term = f"(apply {term} {literal})"
        cases[f"hoas{n}"] = Case(
            program, f"%query eval {term} _\n", (f"eval {term} {literals[n % 3]}",),
            batch=4 if n <= 2 else 1, twelf=reference,
        )
        if n in (4, 8, 16, 32):
            cases[f"hoasfail{n}"] = Case(
                program, f"%query eval {term} {literals[0]}\n", ("no_answer",),
                twelf=reference, control=cases[f"hoas{n}"],
            )
        if n in (8, 16, 32):
            term = f"(apply {identity} {literals[1]})"
            cases[f"hoasid{n}"] = Case(
                program, f"%query eval {term} _\n", (f"eval {term} {literals[1]}",),
                twelf=reference,
            )
        rotate = f"(apply twice {rotate})"
        identity = f"(apply twice {identity})"
    return cases


def corpus(extended=False):
    cases = {form + str(n): sudoku(form, n)
             for form in ("scalar", "list") for n in (17, 80, 81)}
    fib = Path(__file__).with_name("legacy-recurrence.no").read_text().partition("%rule r1")[0]
    # Moving the two disjoint base clauses preserves the recurrence but
    # removes the ascending seed pair recognized by src/recurrence.rs.
    first, second, step = fib.split("\n", 2)
    for name, program, batch in (("fib12", fib, 1024),
                                 ("recursive12", f"{second}\n{first}\n{step}", 1)):
        cases[name] = Case(program, "%query fib 12 _\n", ("fib 12 144",), batch)

    lists = Path(__file__).with_name("lists.no").read_text()
    reference = Path(__file__).with_name("twelf.elf")
    for n in ([8, 32] if extended else [8]):
        xs = [0, 1, 2, 3] * (n // 4)
        ys = xs[::-1]
        suffix = "" if n == 8 else str(n)
        app = f"app {sequence(xs)} {sequence(ys)}"
        rev = f"rev {sequence(xs)}"
        cases["append" + suffix] = Case(lists, f"%query {app} _\n", (f"{app} {sequence(xs+ys)}",),
                                        twelf=reference)
        cases["reverse" + suffix] = Case(lists, f"%query {rev} _\n", (f"{rev} {sequence(ys)}",),
                                         twelf=reference)
        if n == 8:
            prefix = f"prefix {sequence(xs)} {sequence(xs[:7][::-1])}"
            cases["backtrack"] = Case(lists, f"%query {prefix} _\n",
                                      (f"{prefix} {sequence(xs[7:])}",), twelf=reference)
        else:
            cases["revfail32"] = Case(lists, f"%query {rev} {sequence(xs)}\n", ("no_answer",),
                                      twelf=reference)

    if extended:
        from dispatch import cases as dispatch_cases
        from reviewer import cases as reviewer_cases
        from round_robin import cases as round_robin_cases
        from scheduling import cases as schedule_cases
        from weighted import cases as weighted_cases

        # Use a linear reference calculation, independent of LF doubling.
        a, b = 0, 1
        for _ in range(10_000):
            a, b = b, a + b
        pairs = (EXAMPLES / "recurrence.no").read_text().partition("%query")[0]
        cases["doubling12"] = Case(pairs, "%query fib 12 _\n", ("fib 12 144",), 32)
        cases["doubling10000"] = Case(pairs, "%query fib 10000 _\n", (f"fib 10000 {a}",))
        cases["reduced10000"] = Case(pairs, "%query reduced 10000 _\n",
                                     (f"reduced 10000 {a % 7919}",), 2)
        cases["grid16"] = diagonal_grid()
        cases.update(dispatch_cases())
        cases.update(hoas_cases())
        cases.update(schedule_cases())
        cases.update(round_robin_cases())
        cases.update(reviewer_cases())
        cases.update(weighted_cases())
        rev = f"rev {sequence([0, 1, 2, 3] * 16)}"
        answer = sequence([3, 2, 1, 0] * 16)
        cases["reverse64"] = Case(lists, f"%query {rev} _\n", (f"{rev} {answer}",),
                                  twelf=reference)

    numerics = (EXAMPLES / "numerics.no").read_text()
    nums = list(range(1, 33))
    # Signed bracket elements retain their LF widening in the displayed answer.
    items = ", ".join(f"(of_nat {n})" for n in nums)
    cases["total32"] = Case(numerics, f"%query total {nums} _\n",
                            (f"total [{items}] {sum(nums)}",), 12)
    inverse = (EXAMPLES / "inverse.no").read_text().split("%query")[0]
    cases["square"] = Case(inverse, "%query square _ 144\n", ("square 12 144",), 256)
    cases["nonsquare"] = Case(inverse, "%query square _ 145\n", ("no_answer",), 1024)
    choices = (EXAMPLES / "choices.no").read_text().split("%query")[0]
    cases["choices"] = Case(choices, "%query r _ _ _ _\n",
                             ("r 1 2 3 4", "r 2 1 3 4", "r 3 1 2 4", "r 3 2 1 4"), 128)
    return cases
