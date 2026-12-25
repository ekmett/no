"""Two workers, heterogeneous job times and a due date every four jobs."""

import json
from pathlib import Path

from cases import Case


def jobs(n, first_due):
    return [[3 + (7*i + 1) % 11, 4 + (5*i + 3) % 9, first_due + 6*(i//4)]
            for i in range(n)]


def feasible(work):
    # For each reachable load on worker 1 keep the smallest load on worker 2.
    # Larger second loads at the same first load can only lose options.
    loads = {0: 0}
    for x, y, due in work:
        after = {}
        for a, b in loads.items():
            if a + x <= due:
                after[a+x] = min(after.get(a+x, due), b)
            if b + y <= due:
                after[a] = min(after.get(a, due), b + y)
        loads = after
    return bool(loads)


def instances():
    yield "easy20", jobs(20, 20*13)
    for n in (4, 8, 12, 16, 20):
        lo, hi = 0, n*13
        while hi - lo > 1:
            d = (lo + hi) // 2
            if feasible(jobs(n, d)):
                hi = d
            else:
                lo = d
        yield f"tight{n}", jobs(n, hi)
        yield f"late{n}", jobs(n, lo)


def valid(work, plan):
    if not isinstance(plan, list) or len(plan) != len(work):
        return False
    elapsed = [0, 0]
    for job, worker in zip(work, plan):
        if type(worker) is not int or worker not in (1, 2):
            return False
        elapsed[worker-1] += job[worker-1]
        if elapsed[worker-1] > job[2]:
            return False
    return True


def schedule(program, work):
    prefix = f"assign {work} 0 0 "
    possible = feasible(work)

    def validate(line):
        if not possible:
            return line == "no_answer"
        return line.startswith(prefix) and valid(work, json.loads(line[len(prefix):]))

    return Case(program, f"%query {prefix}_.\n", (), validate=validate)


def cases():
    program = Path(__file__).with_suffix(".no").read_text()
    return {name: schedule(program, work) for name, work in instances()}
