"""One lab appointment per day and a separate review after the demo."""

import json

from cases import Case


def availability(n):
    if n < 4 or n % 2:
        raise ValueError("use an even number of workers, at least four")
    # Day 2 is reserved for maintenance. Stagger the workers' windows
    # around the remaining regular days, wrapping at the end of the rota.
    regular = [1, *range(3, n + 2)]
    late = [n + 2, n + 3]
    half = n // 2
    rota = regular * 2
    windows = [rota[i:i+half] for i in range(n)]
    # The demo and test have shorter regular windows and two extra days.
    windows += [regular[i:i+half-2] + late for i in (0, half)]

    return regular, windows


def booking(n, overtime):
    regular, windows = availability(n)
    workers = [f"W{i}" for i in range(n)]
    lab = workers + ["Demo", "Test"]
    program = f"""%use constraints
review : nat -> type
regular : inDomain 1 {n+1} [D] -o review D
"""
    if overtime:
        program += f"overtime : inDomain {n+2} {n+3} [D] -o review D\n"
    appointments = ",".join(lab)
    goals = [f"allDifferent [2,{appointments}]",
             f"inDomain 1 {n+1} [{','.join(workers)}]",
             f"inDomain 1 {n+3} [Demo,Test]", "review R"]
    for name, days in zip(lab, windows):
        goals.extend(f"ne {name} {d}" for d in regular if d not in days)
    goals += ["lt Demo R", f"plan [{appointments},R]"]
    program += "plan : list nat -> type\nbook : " + " -o\n  ".join(goals) + "\n"

    def validate(line):
        # The workers fill every regular lab day, so no regular review
        # can follow the demo. The reviewer does not need the lab.
        if not overtime:
            return line == "no_answer"
        if not line.startswith("plan "):
            return False
        try:
            dates = json.loads(line[5:])
        except ValueError:
            return False
        if (not isinstance(dates, list) or len(dates) != n + 3
                or any(type(d) is not int for d in dates)):
            return False
        slots, review = dates[:-1], dates[-1]
        return (len(set(slots)) == len(slots)
                and all(d in days for d, days in zip(slots, windows))
                and slots[n] < review <= n + 3)

    return Case(program, "%query plan _\n", (), batch=8 if overtime else 64, validate=validate)


def cases():
    return {"regular12": booking(12, False), "overtime12": booking(12, True)}
