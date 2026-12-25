"""Partial single round robins. One date per unordered pair of teams."""

from collections import Counter
import json

from cases import Case, EXAMPLES


def triangle(n, date):
    return [[date(i, j) for j in range(i + 1, n)] for i in range(n - 1)]


def rotation(n):
    # Keep the last team fixed. Round r pairs it with r, then pairs
    # r-k with r+k modulo n-1. The inverse of 2 modulo n-1 is n/2.
    def date(i, j):
        r = i if j == n - 1 else (i + j) * (n // 2) % (n - 1)
        return r + 1
    return triangle(n, date)


def divisions(m, booked):
    def date(i, j):
        if i < m <= j:
            d = 1 + (j - i) % m
            if d <= booked:
                return d
        return None
    return triangle(2 * m, date)


def valid(pins, games):
    """Check each round as a matching, and honour the booked dates."""
    rounds = len(pins)
    if not isinstance(games, list) or len(games) != rounds:
        return False
    played = [set() for _ in range(rounds)]
    for i, row in enumerate(games):
        if not isinstance(row, list) or len(row) != rounds - i:
            return False
        for k, date in enumerate(row):
            if type(date) is not int or not 1 <= date <= rounds:
                return False
            if pins[i][k] is not None and pins[i][k] != date:
                return False
            teams = played[date - 1]
            j = i + 1 + k
            if i in teams or j in teams:
                return False
            teams.update((i, j))
    return all(len(teams) == rounds + 1 for teams in played)


def calendar(program, pins, possible, *, resources=()):
    prefix = f"calendar {len(pins)} "
    if resources:
        # Select game dates from the same triangle the teams use.
        def game(i, j):
            return f"G{i}x{j}"

        def bracket(items):
            return "[" + ", ".join(items) + "]"

        games = bracket(map(bracket, triangle(len(pins) + 1, game)))
        guards = []
        for capacity, matches in resources:
            dates = bracket(game(i, j) for i, j in matches)
            guards.append(f"atMost {capacity} {dates}")
        program += f"""
venue : fixtures -> type.
room : {" -o ".join(guards)} -o venue {games}.

hosted : fixtures -> type.
host : {prefix}Games -o venue Games -o hosted Games.
"""
        prefix = "hosted "
    query = "%query " + prefix + json.dumps(pins).replace("null", "_") + ".\n"

    def validate(line):
        if not possible:
            return line == "no_answer"
        if not line.startswith(prefix):
            return False
        try:
            games = json.loads(line[len(prefix):])
        except ValueError:
            return False
        if not valid(pins, games):
            return False
        for capacity, matches in resources:
            loads = Counter(games[i][j-i-1] for i, j in matches)
            if any(n > capacity for n in loads.values()):
                return False
        return True

    # Give the reader a block of answers for cheap checks and small leagues.
    batch = 8 if len(pins) < 6 or not possible else 1
    return Case(program, query, (), batch=batch, validate=validate)


def venue_cases(program):
    # All cross games are fixed. Book the first division's final round,
    # leaving four open dates there and five in the second division.
    pins = divisions(6, 6)
    rounds = [[] for _ in range(5)]
    for i, row in enumerate(rotation(6)):
        for j, date in enumerate(row, i + 1):
            rounds[date - 1].append((i, j))
            if date == 5:
                pins[i][j-i-1] = 11

    # Choose two games per open date from a feasible rotation.
    # Rotate the choice so different teams visit the venue.
    left = []
    for d, pairs in enumerate(rounds[:-1]):
        left.extend(pairs[(d + k) % len(pairs)] for k in range(2))
    right = [(i + 6, j + 6) for i, j in rounds[-1][:2]]
    return {
        "venue12": calendar(program, pins, True, resources=[(2, left + right)]),
        "overload12": calendar(program, pins, False, resources=[(2, left + [rounds[0][-1]] + right[:1])]),
        "conflict12": calendar(program, pins, False, resources=[(2, left + [(6, 7), (6, 8)])]),
    }


def crew_cases(program):
    # Team 6 uses the venue on every remaining date except its game
    # against 7. The televised game must occupy exactly that spare date.
    pins = divisions(6, 6)
    televised = (8, 10)
    venue = [(6, j) for j in range(8, 12)] + [televised]

    def request(other, possible):
        return calendar(program, pins, possible,
                        resources=[(1, venue), (1, [televised, other])])

    return {"crew12": request((1, 2), True), "clashCrew12": request((6, 7), False)}


def cases():
    source = (EXAMPLES / "round-robin.no").read_text()
    program, example = source.split("%query calendar 5 ")
    booked = json.loads(example.strip().removesuffix(".").replace("_", "null"))
    result = {"booked6": calendar(program, booked, True)}
    for n in (4, 6, 8, 10, 12, 14, 16):
        result[f"league{n}"] = calendar(program, triangle(n, lambda i, j: None), True)
    for m in (3, 4, 5, 7):
        # After all cross games the two divisions must each pair up.
        result[f"division{2*m}"] = calendar(program, divisions(m, m), m % 2 == 0)
        if m % 2:
            # Leave a matching unbooked. Rotate one bye per division
            # through the remaining rounds, pairing the two idle teams.
            result[f"flex{2*m}"] = calendar(program, divisions(m, m-1), True)

    # Preserve scattered dates from a valid draw, or nearly the whole draw.
    dates = rotation(10)
    reserved = {(0, 9), (1, 2), (2, 3), (2, 7), (3, 7), (5, 6), (7, 9)}
    sparse = triangle(10, lambda i, j: dates[i][j-i-1] if (i, j) in reserved else None)
    result["booked10"] = calendar(program, sparse, True)
    result["last10"] = calendar(program, [[d if d < 9 else None for d in row]
                                          for row in dates], True)
    result["complete10"] = calendar(program, dates, True)
    # Swapping two games preserves the first team's dates but double-books
    # both opponents. A validator that checks only printed rows misses this.
    clash = rotation(10)
    clash[0][0], clash[0][1] = clash[0][1], clash[0][0]
    result["clash10"] = calendar(program, clash, False)
    dates = rotation(16)
    result["last16"] = calendar(program, [[d if d < 15 else None for d in row]
                                          for row in dates], True)
    result["complete16"] = calendar(program, dates, True)
    result.update(venue_cases(program))
    result.update(crew_cases(program))
    return result
