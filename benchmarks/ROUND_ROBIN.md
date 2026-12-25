# Round-robin calendars

Six teams need five rounds. They have booked the opening games AB, CD
and EF, and want AF and BC on the final day. Run the [LF program](../examples/round-robin.no)
from the checkout to fill the remaining dates and verify a calendar.

```sh
cargo build --locked --release --bin no --bin no-check
src=examples/round-robin.no
target/release/no "$src"
target/release/no --proof "$src" > calendar.proof
target/release/no-check --verify-proof calendar.proof "$src"
target/release/no --proof-graph "$src" > calendar.graph
target/release/no-check --verify-proof calendar.graph "$src"
target/release/no-check --compile-proof calendar.graph "$src" > replay.graph
target/release/no-check --verify-proof replay.graph "$src"
```

For the same query, build and search strategy, ordinary output,
`--proof`, `--proof-graph` and `--witness` select the same calendar.
Another build or strategy may find a different calendar first.
`--proof` writes an LF claim as text. `--proof-graph` writes the checked
graph directly, retaining shared terms. The representations may differ
after elaboration. Both formats can be verified and compiled against
the source.

One possible answer is

```
calendar 5 [[1, 2, 3, 4, 5], [5, 4, 2, 3], [1, 3, 4], [5, 2], [1]]
```

The first row gives A's dates against B through F, the next gives B's
dates against C through F, and so on. Reading by round gives

| Round | Games |
| --- | --- |
| 1 | AB, CD, EF |
| 2 | AC, BE, DF |
| 3 | AD, BF, CE |
| 4 | AE, BD, CF |
| 5 | AF, BC, DE |

The triangle contains one entry per unordered pair. The `shareCons`
constructor uses the same date for both teams. The resulting list
for each team must be a [permutation](../JIT.md#checked-list-constraints)
of the round numbers. Equivalently, each round is a perfect matching
of the teams. The [small-instance test](test_round_robin.py) constructs
seasons from disjoint perfect matchings and checks the bookings independently.

The checked premise `each Teams (permutation N)` applies the same
round constraint to every team. The type of `Teams` and the partially
applied predicate determine the element type `list nat`.
Revision `372afea` used a local `eachTeam` traversal. To compare with
a binary predating `%use relations.`, use the driver and example from
that revision for both binaries and check the input hashes.

## Opt-in workloads

The [generator](round_robin.py) reuses the calendar program. Each number
in a case name counts teams. The validator checks the shape, bookings
and every round, allowing any legal completion.

| Cases | Request |
| --- | --- |
| `league4`, `league6`, `league8`, `league10`, `league12`, `league14`, `league16` | Fill an empty calendar. |
| `booked6`, `booked10` | Honour the example bookings or seven scattered commitments. |
| `last10`, `last16`, `complete10`, `complete16` | Recover the final round or check a fully supplied rotation. |
| `clash10` | Two games exchange dates. Both opponents are double-booked. |
| `division6`, `division8`, `division10`, `division14` | Book all games between two equal divisions first. |
| `flex6`, `flex10`, `flex14` | Release the last round of cross-division bookings. |

With two divisions of size `m`, the first `m` rounds of `division`
exhaust all cross games. Every team has the same remaining dates.
For even `m` a rotating round robin in each division completes the season.
For odd `m` every remaining round would have to pair an odd number of
teams within each division. No such matching exists, even though each
team's own list can be completed.

In `flex`, the unbooked cross games form a matching. Run an odd-team
round robin in each division with a different idle team each round.
Order the rounds in the second division so that each idle team faces
its unbooked opponent. This fills all dates.

```sh
python3 benchmarks/test_round_robin.py
python3 benchmarks/solve.py --case booked6 --case league10 --case last10 \
  --case complete10 --case clash10 --case division10 --case flex10
```

For a larger contrast, run the two fourteen-team requests together.

```sh
python3 benchmarks/solve.py --case division14 --case flex14 --json fourteen.json
```

With seven teams per division, `division14` books all 49 cross games.
The solver returns `no_answer`. The 42 bookings in `flex14` leave seven
cross games for the seven remaining rounds. Each of these rounds must
have at least one cross game by parity, so each has exactly one. The
solver returns a checked calendar.

[First-answer time](README.md#reading-a-result) includes setup and, on
success, constructing and checking the LF answer. Warm queries share
the loaded program. Proof export and independent verification are
separate runs. At the default budgets, `league14` and `flex14` both
exported graphs that `no-check` verified and recompiled. Exporting text
hit the LF step limit on both. Even when text verifies, compiling it
can require more work, as on `league10`.

Compare `league16`, `last16` and `complete16` to separate search from
answer checking. They start with zero, 112 and 120 booked games.
All three produce independently verified graphs under the default budget.
Neither a checking limit nor a search limit establishes impossibility.
Only `no_answer` on a mathematically impossible request counts as a
successful negative measurement.

## Sharing a venue

Suppose AB, CD and EF share a venue that can host two games per day.
Replace the final query in [the six-team example](../examples/round-robin.no)
with these declarations and query.

```no
venue : fixtures -> type.
room : atMost 2 [AB,CD,EF] -o venue [[AB|As],Bs,[CD|Cs],Ds,[EF]].

hosted : fixtures -> type.
host : calendar 5 Games -o venue Games -o hosted Games.

%query hosted [[1,_,_,_,_],[_,_,_,_],[_,_,_],[_,_],[_]].
```

The list pattern picks dates directly from the calendar. No pitch names
are needed. Try booking CD for round 1 as well. Teams E and F must then
play each other, so all three games would need the venue.

The twelve-team cases book all games between two divisions of six in
rounds 1–6. They also book the first division's three games in round 11.
Ten designated games share the venue, with two places per round.

| Case | Why it works or fails |
| --- | --- |
| `venue12` | A rotation puts two designated first-division games in each round from 7 to 10. The two second-division games are disjoint and can play in round 11. |
| `overload12` | Nine first-division games need the venue in rounds 7–10. Only eight places exist. |
| `conflict12` | Eight first-division games fill rounds 7–10. The other two need round 11 but share a team. |

```sh
python3 benchmarks/solve.py --case venue12 --case overload12 --case conflict12
```

For paired timings, both builds must supply `atMost` through
`%use constraints.` The validator counts designated games by round
in addition to checking the calendar. The round-robin test verifies
the `venue12` proof graph with `no-check`. A budget limit leaves the
result open and appears as a [limited row](README.md#scaling-across-limits).

## Sharing a venue and a broadcast crew

In `crew12` and `clashCrew12`, teams 0–5 play teams 6–11 in rounds
1–6. The two divisions then play internally. One venue hosts team 6
against teams 8 through 11, plus the televised game between 8 and 10.
Each game needs one round at the venue. The televised game also needs
the broadcast crew, who cover just two games. Both requirements use
`atMost 1` on dates from the same calendar.

Team 6 plays every round. Its game against 7 leaves the only date
available at the venue for 8 against 10. In `clashCrew12` the crew
must cover both of these simultaneous games, which is impossible.
In `crew12` the other broadcast is team 1 against 2. A six-team
rotation in each division puts the broadcasts in rounds 10 and 11.
The validator accepts any legal calendar and checks both resources.

```sh
python3 benchmarks/solve.py --case crew12 --case clashCrew12
```
