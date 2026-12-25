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
```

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

## Opt-in workloads

The [generator](round_robin.py) changes only the query. Each number in a
case name counts teams. The validator checks every booked game, shape,
date and round, allowing any completion.

| Cases | Request |
| --- | --- |
| `league4`, `league6`, `league8`, `league10`, `league12`, `league14` | Fill an empty calendar. |
| `booked6`, `booked10` | Honour the example bookings or seven scattered commitments. |
| `last10`, `complete10`, `complete16` | Recover the final round or check a fully supplied rotation. |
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

Run the larger cases individually, for example
`python3 benchmarks/solve.py --case flex14 --json flex14.json`.
[First-answer time](README.md#reading-a-result) includes setup and, on
success, constructing and checking the LF answer. A complete input still
pays that cost. Warm queries share the loaded program. Exporting proof
text and checking it with `no-check` are separate operations.

The largest cases probe different limits. Search can run out of steps
on `division14`. LF answer checking can exhaust its own budget even on
`complete16`. A checked answer can also fit when replay of exported
proof text exceeds the LF budget. Only `no_answer` on a mathematically
impossible request counts as a successful negative measurement.
