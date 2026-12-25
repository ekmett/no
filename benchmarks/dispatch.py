"""One crew per job, with adjacent shifts sharing their handover job."""

from itertools import permutations

from cases import Case

QUOTES = [
    [8, 5, 5], [7, 2, 6], [6, 4, 8], [5, 8, 4], [3, 7, 5],
    [6, 5, 8], [8, 4, 7], [4, 7, 9], [8, 6, 3], [9, 4, 6],
    [6, 4, 7], [3, 7, 4], [8, 2, 5], [5, 4, 7], [6, 7, 4],
]


def schedules(quotes):
    # After the handover, the next two jobs must take the previous
    # shift's other two crews in either order.
    rows = list(permutations((1, 2, 3)))
    for _ in range(3, len(quotes), 2):
        rows = [row + (a, b) for row in rows for a, b in permutations(row[-3:-1])]
    return [(list(row), sum(q[i - 1] for q, i in zip(quotes, row))) for row in rows]


def requests():
    for n, early in ((9, False), (9, True), (15, False)):
        quotes = QUOTES[:n]
        best = min(cost for _, cost in schedules(quotes))
        suffix = str(n) + ("early" if early else "")
        yield "dispatch" + suffix, (quotes, best, early)
        yield "overbid" + suffix, (quotes, best - 1, early)


def total(xs):
    if len(xs) == 1:
        return xs[0]
    mid = len(xs) // 2
    return f"(add {total(xs[:mid])} {total(xs[mid:])})"


def program(quotes, early):
    crews = [f"W{i}" for i in range(len(quotes))]
    costs = [f"C{i}" for i in range(len(quotes))]
    checks, guards = [], []
    for i, row in enumerate(quotes):
        checks.append(f"element {{nat}} {crews[i]} {row} {costs[i]}")
        if i >= 2 and i % 2 == 0:
            group = "allDifferent [" + ",".join(crews[i - 2:i + 1]) + "]"
            (guards if early else checks).append(group)
    body = " -o\n  ".join(guards + checks)
    price = total(costs)
    return f"""%use relations.
%use constraints.
dispatch : nat -> list nat -> nat -> type.
assign :
  {body} -o
  not (lt Budget {price}) -o
  dispatch Budget [{','.join(crews)}] {price}.
"""


def cases():
    result = {}
    for name, (quotes, cap, early) in requests():
        answers = tuple(f"dispatch {cap} {row} {cost}"
                        for row, cost in schedules(quotes) if cost <= cap)
        control = None if answers else result[name.replace("overbid", "dispatch")]
        result[name] = Case(program(quotes, early), f"%query dispatch {cap} _ _.\n",
                            answers or ("no_answer",), control=control)
    return result
