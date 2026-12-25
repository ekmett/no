"""Construct small seasons one perfect matching at a time, independently of No."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from cases import EXAMPLES, ROOT
import round_robin as rr


def matchings(teams):
    if not teams:
        yield ()
        return
    for i in range(1, len(teams)):
        for pairs in matchings(teams[1:i] + teams[i+1:]):
            yield ((teams[0], teams[i]),) + pairs


def seasons(n):
    rounds = list(matchings(tuple(range(n))))

    def extend(played, date):
        if date == n:
            yield played
            return
        for games in rounds:
            if played.keys().isdisjoint(games):
                yield from extend(played | dict.fromkeys(games, date), date + 1)

    yield from extend({}, 1)


def answer(n, games):
    rows = [[games[i, j] for j in range(i+1, n)] for i in range(n-1)]
    return f"calendar {n-1} " + json.dumps(rows)


class RoundRobin(unittest.TestCase):
    def test_matchings(self):
        cases = rr.cases()
        # The example books three opening games and two final games.
        booked = {(0, 1): 1, (2, 3): 1, (4, 5): 1, (0, 5): 5, (1, 2): 5}
        cross = {(i, j): d for i, row in enumerate(rr.divisions(3, 3))
                 for j, d in enumerate(row, i+1) if d is not None}
        flexible = {pair: d for pair, d in cross.items() if d < 3}
        found = set()
        for games in seasons(6):
            for name, pins in (("booked6", booked), ("flex6", flexible)):
                fits = pins.items() <= games.items()
                if fits:
                    found.add(name)
                self.assertEqual(cases[name].validate(answer(6, games)), fits)
            self.assertFalse(cross.items() <= games.items())
        self.assertEqual(found, {"booked6", "flex6"})

    def test_controls(self):
        cases = rr.cases()
        for name in ("last10", "complete10", "booked10"):
            self.assertTrue(cases[name].validate("calendar 9 " + json.dumps(rr.rotation(10))))
        for line in ("no_answer", "calendar 3 []", "calendar 3 [[1,2,3],[3,2],[true]]",
                     "calendar 3 [[1,2,3],[2,3],[1]]", "calendar 3 ["):
            self.assertFalse(cases["league4"].validate(line))
        for name in ("division6", "division10", "clash10", "overload12", "conflict12"):
            self.assertTrue(cases[name].validate("no_answer"))
            for line in ("unresolved", "budget_exhausted", ""):
                self.assertFalse(cases[name].validate(line))

    def test_venue(self):
        case = rr.cases()["venue12"]
        # Fill the two divisions independently. Swapping rounds in the
        # second preserves every booking and every team's permutation.
        pins = rr.divisions(6, 6)
        dates = rr.rotation(6)
        for swap, fits in [({}, True), ({7: 8, 8: 7}, True), ({7: 11, 11: 7}, False)]:
            def date(i, j):
                if i < 6 <= j:
                    return pins[i][j-i-1]
                d = 6 + dates[i % 6][j-i-1]
                return d if i < 6 else swap.get(d, d)
            games = rr.triangle(12, date)
            self.assertTrue(rr.valid(pins, games))
            self.assertEqual(case.validate("hosted " + json.dumps(games)), fits)

    def test_crew(self):
        case = rr.cases()["crew12"]
        dates = rr.rotation(6)
        pins = rr.divisions(6, 6)
        # Keep the venue valid but move the other broadcast onto the
        # same day. Both divisions still play a legal round robin.
        for swap, fits in [({}, True), ({10: 11, 11: 10}, False)]:
            def date(i, j):
                if i < 6 <= j:
                    return pins[i][j-i-1]
                d = 6 + dates[i % 6][j-i-1]
                return swap.get(d, d) if i < 6 else d
            games = rr.triangle(12, date)
            self.assertTrue(rr.valid(pins, games))
            self.assertEqual(case.validate("hosted " + json.dumps(games)), fits)

    def test_graphs(self):
        no = os.environ.get("NO", ROOT / "target/release/no")
        checker = os.environ.get("NO_CHECK", ROOT / "target/release/no-check")
        cases = rr.cases()
        with TemporaryDirectory() as d:
            source = Path(d) / "games.no"
            proof = Path(d) / "games.graph"
            for name in ("complete16", "last16", "league16", "venue12"):
                case = cases[name]
                source.write_text(case.program + case.query)
                answer = subprocess.check_output([no, source], text=True, timeout=30)
                self.assertTrue(case.validate(answer.strip()), name)
                data = subprocess.check_output([no, "--proof-graph", source], timeout=30)
                proof.write_bytes(data)
                subprocess.check_output([checker, "--verify-proof", proof, source], timeout=30)
                replay = subprocess.check_output([checker, "--compile-proof", proof, source], timeout=30)
                self.assertEqual(data, replay)

    def test_program(self):
        no = os.environ.get("NO", ROOT / "target/release/no")
        checker = os.environ.get("NO_CHECK", ROOT / "target/release/no-check")
        cases = rr.cases()
        with TemporaryDirectory() as d:
            source = Path(d) / "games.no"
            case = cases["league4"]
            source.write_text(case.program + case.query.replace("%query ", "%query all "))
            answers = subprocess.check_output([no, source], text=True).splitlines()
            self.assertCountEqual(answers, [answer(4, g) for g in seasons(4)])
            for name in ("division6", "flex6", "division8", "clash10", "overload12", "conflict12"):
                case = cases[name]
                source.write_text(case.program + case.query)
                line = subprocess.check_output([no, source], text=True).strip()
                self.assertTrue(case.validate(line), (name, line))

            example = EXAMPLES / "round-robin.no"
            claim = Path(d) / "games.proof"
            claim.write_bytes(subprocess.check_output([no, "--proof", example]))
            subprocess.check_output([checker, "--verify-proof", claim, example])

            graph = Path(d) / "games.graph"
            data = subprocess.check_output([no, "--proof-graph", example])
            self.assertTrue(data.startswith(b"NO-LF-1\n"))
            graph.write_bytes(data)
            subprocess.check_output([checker, "--verify-proof", graph, example])
            replay = subprocess.check_output([checker, "--compile-proof", graph, example])
            self.assertEqual(replay, data)


if __name__ == "__main__":
    unittest.main()
