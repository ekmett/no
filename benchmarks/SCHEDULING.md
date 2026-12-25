# Scheduling

## Two workers with deadlines

These synthetic instances exercise branching and backtracking in an ordinary
typed relation. Each job has a processing time for each worker and a deadline.
All jobs are available at time zero. Assign each job to exactly one worker,
without interruption. Each worker runs assigned jobs in input order. The
deadlines are nondecreasing, so moving earlier deadlines first cannot turn
an otherwise feasible assignment into a miss.

The first answer is a plan of worker numbers, one per job. The validator
replays any proposed plan and checks each completion time. Independently,
a dynamic program decides feasibility. After each job it retains, for every
reachable load on worker 1, the least load on worker 2. Larger second loads
for the same first load cannot improve any future assignment. This avoids
enumerating all valid plans or requiring the same tie-breaking on each solver.

Each successive block of four jobs is due six time units later. At each size
the generator finds the earliest feasible first deadline by binary search.
The `tight` instances use this deadline, and the `late` instances move every
deadline one unit earlier, making the batch impossible. The `easy20` control
allows enough time to assign everything to either worker. All cases use
prefixes of the same deterministic sequence of processing times.

These cases are opt-in. For the full sweep with one CPU for solvers and a
separate observer, run from the checkout with a release build of No available

```sh
python3 benchmarks/solve.py --cpu 4 --samples 3 --warmups 1 \
  --case easy20 --case tight4 --case late4 --case tight8 --case late8 \
  --case tight12 --case late12 --case tight16 --case late16 \
  --case tight20 --case late20 --json scheduling.json
```

Add `--compare zkfol` after configuring the [reference adapter](zkfol/README.md).
Both programs receive the identical ordered triples and zero starting loads.
No uses `scheduling.no`. The zkFOL adapter runs the corresponding two recursive
clauses and base case in `zkfol/solve.exs`. No's first time includes process
startup, parsing and compilation. Its warm time repeats the query in one
process after warmup. zkFOL's first time includes query installation in an
already running VM. Its warm time starts at the first call to `Query.next`
on each fresh query. Neither engine receives a known plan.

Only `no_answer` or zkFOL's `:exhausted` counts as a completed negative
result, and only if the dynamic program finds no feasible schedule. Timeouts,
budget or heap exhaustion, and unresolved branches fail the measurement.
The driver records errors separately from completed timings. Keep the JSON
when reporting such limits. The timeout applies per No process and to the
entire reference VM invocation, so isolate a case with `--case` if needed.

## A demonstration and an independent reviewer

Twelve workers each need a day in the lab. Day 2 is reserved for
maintenance, leaving twelve regular lab days from day 1 through day 13.
Each worker is available on six consecutive days of this rota, wrapping
around at the end. Successive workers start one place later.

A demonstration and a test each need a separate lab day. Both have four
regular options and can also use days 14 and 15. The reviewer must see
the results after the demonstration and can work off-site during the
test. The [two requests](reviewer.py) differ by one permission.

* In `regular12`, the reviewer works through day 13. The workers fill
  every regular lab day, so the demonstration must come too late.
* In `overtime12`, the reviewer can work on days 14 and 15 as well.
  Give each worker the first day of their window, run the demonstration
  on day 14 and hold the test and review on day 15.

The answer lists the workers' dates in order, then the demonstration,
test and review dates. The validator checks availability, exclusive use
of the lab and the review deadline for any proposed schedule.

Run the pair with a release build of No. The optional test also uses
`no-check` to verify the overtime plan in text and graph form.

```sh
python3 benchmarks/solve.py --case regular12 --case overtime12
python3 benchmarks/test_reviewer.py
```

## Crew dispatch

Three crews quote a price for each maintenance job. Jobs 1–3 share a
shift, then jobs 3–5, then 5–7 and so on. The handover job keeps its crew
in both shifts. Each shift needs three distinct crews. In the first row,
crews 2 and 3 both quote 5 and remain distinct choices.

The [generator](dispatch.py) scales the [five-job example](../examples/dispatch.no)
to a single typed clause. Both solvers receive the same ordered rows and
one budget. Neither receives a schedule. The answer includes the crew
indices and total cost. The oracle tries the six permutations in the first
shift and both orders for the other two crews at each handover. This gives
48 legal schedules at nine jobs and 384 at fifteen. A positive request
uses the cheapest price. A negative request subtracts one.

| Jobs | Within budget | Over budget | Order |
| --- | --- | --- | --- |
| 9 | `dispatch9` at 42 | `overbid9` at 41 | Check each shift as soon as its last quote is selected |
| 9 | `dispatch9early` at 42 | `overbid9early` at 41 | Post all shift constraints before selecting any quotes |
| 15 | `dispatch15` at 67 | `overbid15` at 66 | Check each completed shift |

Run both nine-job orders together. They have identical feasible sets and
expose the cost of posting constraints on unassigned variables. Add
`--compare zkfol` after configuring the [optional reference](zkfol/README.md).

```sh
python3 benchmarks/solve.py --case dispatch9 --case overbid9 \
  --case dispatch9early --case overbid9early \
  --case dispatch15 --case overbid15 --json dispatch.json
python3 benchmarks/test_dispatch.py
```

The No first measurement includes process launch and parsing. Its warm
measurement includes answer checking and output. zkFOL first spans
`Query.open` and `Query.next` in an existing VM, and warm covers only
`Query.next`. Both solvers must pass a positive control before a negative
case is scored. Resource limits leave the measurement incomplete.

### Two jobs per bay

The No-only capacity cases assign sixteen jobs to two service bays.
Each shift includes four jobs. The last job of one shift also occupies
a slot in the next shift. Each bay can take at most two jobs per
shift, so both must fill both slots. The oracle lists all six balanced
shifts and joins them by the handover bay. Five shifts give 486
schedules. The cheapest costs 72.

```sh
python3 benchmarks/solve.py --case bays16 --case baysOver16 \
  --case bays16early --case baysOver16early --json bays.json
```

The two orders check `atMost 2` after selecting each shift or post
every capacity before the first lookup. The overbid cases use 71 and
require a successful control at 72.
