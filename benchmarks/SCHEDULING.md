# Two workers with deadlines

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
