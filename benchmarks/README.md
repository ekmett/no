# Solver latency

Start with the time to a correct first answer. Run from the checkout with
Python 3.10 or later. The default suite uses only the standard library and No.

```sh
cargo build --locked --release --bin no
python3 benchmarks/solve.py --json timings.json
python3 benchmarks/test_solve.py
```

For a quick check, run

```sh
python3 benchmarks/solve.py --samples 3 --warmups 1 \
  --case scalar17 --case backtrack --case fib12 --case total32 --case nonsquare
```

For a paired comparison, keep both release executables unchanged and select
an available Linux CPU. Leave the reader a separate CPU if possible.

```sh
python3 benchmarks/solve.py --no target/release/no --baseline /path/to/earlier/no \
  --cpu 2 --samples 31 --warmups 3 --json pair.json --markdown pair.md
```

The driver gives both executables the current checkout’s source and
alternates their order each round. Choose a baseline that understands
every selected program, including its binder syntax. If the revisions
support different syntax, select compatible cases with repeated `--case`
flags or choose a newer baseline for the full suite.

Ratios divide the candidate median by the corresponding baseline median.
A value above one means the candidate took longer. Inspect raw samples for
outliers and repeat on a quiet machine before attributing a small difference
to a change. Use separate filenames for independent runs. Set `NO` to test
an executable outside the default build directory.

## Reading a result

The No driver records wall time with `perf_counter_ns`. Defaults are seven
measured rounds after two warmups. On Linux, the driver pins each No child
immediately after launch to the lowest available CPU unless given `--cpu`.
Startup can begin on the reader's CPU. On other systems omit `--cpu`.

* **First** runs from process launch through the read containing the first
  complete line. It includes loading the source, LF elaboration, JIT,
  solving and printing. The OS file cache may already be warm.
* **Total** extends that same measurement through successful exit.
* **Warm** measures another process with repeated queries. Parsing and JIT
  happen once. Each query starts a fresh search with its own budget and heap.
  The program, kernel and number pool are shared. Each sample times one
  block after the requested number of warmup blocks, divided by the number
  of observed answers. This includes rendering and pipe delivery.
  The cheap cases use blocks of multiple queries to reduce timing noise.

The driver checks every answer, including warmups. Wrong answers, extra
or truncated output, crashes and unknown errors stop the run. The default
timeout is 30 seconds per No invocation. If the reader receives some
measured lines with the last warmup, they still undergo validation but
only later answers contribute to the interval. A fully
coalesced block records `null` and suppresses the affected warm median and
ratio. JSON records the method, version, input and binary hashes, block
sizes, timed answer counts and individual times in milliseconds. The input
hash covers the UTF-8 program and one query. Changing the batch size or
solver leaves that hash unchanged.

## First checked LF graph

Time `%synth` with existing binaries. By default each sample runs
`no --proof-graph --steps 1000000 --synth-depth 4 SOURCE`, saves the
complete graph and requires `no-check --verify-proof GRAPH SOURCE`.

```sh
cargo build --locked --release --bin no --bin no-check
python3 benchmarks/test_synthesis.py
python3 benchmarks/synthesis.py --samples 5 --json synthesis.json
```

The suite reads [ledger.lno](../examples/ledger.lno) in place. At each
generated width (default 6 and 16), `pairs` supplies that many adjustments
and amounts, with a short subtotal operation before the full posting.
The routing cases must save every rare input for the final ports. Earlier
ports can use either kind. Only the order of adapters changes, plain first
in `easy` and rare first in `scarce`. Repeat `--size` and `--case` to select
widths and families.

The optional `roster` and `roster-early` pair has the same service
requests and facts. Only the on-duty technician's van carries the
serviceable instrument. `roster` chooses all three resources before
checking the certificates. `roster-early` checks each condition as
soon as its operands are available. Both use `--size` candidates per
resource and support independent Lean replay. Ordinary search can
[use earlier failures](../LF.md#following-a-path) to suggest compatible
choices. A baseline without those hints can exhaust the default budget
on the delayed order. For a larger allowance, run the pair together.

```sh
python3 benchmarks/synthesis.py --synth-depth ordinary --steps 100000000 \
  --case roster --case roster-early --size 4 --size 8 --size 16 \
  --lean formal/.lake/build/bin/no-lean --json roster.json
```

To compare each binary's ordinary search, pass `--synth-depth ordinary`
to the Python driver. It omits the depth flag on both producer commands
and records `"ordinary"` in `options.synth_depth`. Numeric depths from
0 through 256 still pass through explicitly and remain JSON numbers.

```sh
python3 benchmarks/synthesis.py --synth-depth ordinary --baseline /path/to/earlier/no \
  --case relays --case evidence --case transpose --json ordinary.json
```

These opt-in cases read the shipped [two-clock relay](../examples/relays.lno),
[refutations and proofs](../examples/evidence.no) and
[vector transpose](../examples/transpose.no) in place. `--size` affects
only generated inputs. Each graph is replayed against the complete source.
The driver's expected verdict counts the graph's `bind` lines and requires
`verified 1 LF obligation` or `verified N LF obligations` for a larger count.
The checker rejects missing or extra judgments. Omit `--lean` for these
examples because they exceed the relative checker's current fragment.

For a paired run, choose an available Linux CPU. Add `--lean` to require
`no-lean --verify-relative SOURCE GRAPH` on every produced graph. Repeat
at depth 1 to compare the same cases under a shallower search bound.

```sh
for depth in 4 1; do
  python3 benchmarks/synthesis.py --no target/release/no --baseline /path/to/earlier/no \
    --no-check target/release/no-check --lean formal/.lake/build/bin/no-lean \
    --cpu 2 --samples 6 --steps 1000000 --synth-depth "$depth" --json "paired-$depth.json"
done
```

Each invocation uses a fresh process. File caches can be warm. The
driver alternates paired order each round and reports median wall times.
`producer_ms` includes startup, parsing, search, kernel checking and graph
output through exit. Ordinary binaries expose no search-only timer.
`replay_ms` times the independent Rust checker. `checked_ms` runs from
producer launch through that replay, including the graph write. Optional
`lean_ms` is separate. Ratios divide candidate by baseline `checked_ms`.
JSON records the invocation, working directory, resolved binaries, input
and executable hashes and individual samples.

A step or synthesis bound, or a silent producer timeout (default 30 s),
leaves that whole series unscored and suppresses its ratio. Earlier
verified samples remain in JSON. The run continues and exits 1. This gives no evidence of impossibility. Malformed
output, unexpected diagnostics or failed verification stop the run
with exit 2.

## Experimental Goldilocks proof costs

Run this opt-in [`no-gold` benchmark](gold.py) from the checkout root.
It builds both release tools before timing. Supply `--no` and `--gold`
to use existing binaries.

```sh
python3 benchmarks/gold.py --json gold.json
```

Each sample uses fresh processes. `solve` runs No, `plan` exports
`--air` and `witness` solves again with `--air-witness`. These are
separate timings. `prove` starts with the exported files. The harness
removes the values file before `verify`. Both modes use identical inputs,
and the order alternates. Every proof must verify. Any refusal, including
a [digit expansion](../PROOFS.md#padded-proofs-for-wide-arithmetic) that
exceeds capacity, fails the benchmark.

The `packets` column and each JSON sample report the count for that
mode. The case-level JSON `packets` field retains the plain count.
[product256](product256.no) multiplies two large 128-bit factors in a
256-bit plan. Its plain proof needs multiple packets. Padded mode
uses one packet with the cost of lowering included in each timing.

`triangle`, `overlap128` and `overlap256` run repository sources.
`review12` and `review24` use generated scalar encodings of the
[overtime schedule](reviewer.py) and its answer validator. Counts
describe wires and gates before comparison lowering. The report gives
medians over five runs after one warmup, and JSON retains the individual
samples. Select cases with `--case` or change `--samples` and `--warmups`.

### Compare Rust and Lean Gold proofs

Build the [Lean prover and verifier](../proof/lean/README.md#experimental-goldilocks-proofs)
first. For a single round with no warmup, run

```sh
proof/lean/build.sh
python3 benchmarks/gold.py --lean-gold --case triangle --warmups 0 --samples 1 --json gold-lean.json
```

`--lean-gold` uses `proof/lean/.lake/build/bin/no-lean-projection`.
Supply `--lean-gold PATH` to select another build. Repeat `--case` for
a subset. The per-command timeout increases from 30 to 300 seconds
with this option. Use `--timeout SECONDS` for slower cases.

The Rust rows keep the names `plain` and `padded`. The Lean rows are
`lean-plain` and `lean-padded`. Both tools receive identical plan and
assignment bytes. Each draws fresh randomness, so proof lengths may
differ. Each row times its own writer and reader in separate processes,
including startup. After all timed work in a round, Lean verifies the
Rust files and Rust verifies the Lean files. These checks also run
during warmups. Any rejection fails the run.

The first round pairs the tools by mode, Rust first. Each subsequent
round reverses the order. JSON records the host, CPU selection, paths,
binary and input SHA-256 hashes, timings and proof sizes. Keep it with
the checkout revision and toolchain versions when comparing builds.
`--projection` can be combined with this option. Its `--lean` argument
still names the separate `no-lean` plan checker.

### Measure solutions of application sources

Build [no-lean](../formal/README.md) and
[no-lean-projection](../proof/lean/README.md) first. From the checkout root run

```sh
python3 benchmarks/gold.py --spine --json /tmp/no-spine.json
```

This opt-in suite reads `winch.lno`, `dispenser.lno`, `relays.lno` and
`purchase.no` in place. Select a subset with e.g. `--case winch`.
`--lean`, `--check` and `--gold` select existing `no-lean`, `no-check`
and `no-gold` binaries. Use `--spine PATH` to select the source verifier.
Add `--lean-gold` to compare both provers on the same plan and assignment.

Each column measures a fresh process including startup. Plan runs
`--spine-plan SOURCE`. Solve runs `--spine-values SOURCE` and already
includes planning. Readback is untimed. The driver displays the caller
from that record, compiles it with `no-check`, checks `--link-spine`
and requires the graph to reproduce the exact assignment.

`plan-ver` checks the arithmetic proof against the plan. For every Rust
proof, `src-ver` times Lean's `--verify-gold-spine` with just the original
source and that same proof file. Its verdict concerns existence under the
experimental assumptions. It leaves the particular caller open.
For built-in cases JSON includes the verdict, caller, raw timings and SHA-256 hashes.
A failure stops the run with the command and diagnostic. Unsupported
display, plan refusal and failed proof sampling do not establish
uninhabitability. Use public examples only. Proofs can disclose data.

### Benchmark a local LF source

Pass `--spine-source FILE` with `--spine` to measure a public example in
place, including any sibling imports. Repeat the option or combine it
with `--case`. Only the selected cases run. Each file's stem must be
unique among them. Local reports include the path and hashes of the
entry file, plan, record, graph and caller. They omit the caller text.
The usual display and replay checks still apply.

This pair of indexed signatures gives `use` a separate linear binder for
each argument of `f`. All have type `p 0`, so every permutation is legal.
The 120-argument case uses native padded verification. At 121, padded
issuance lowers the plan and narrows the internal arithmetic to 128 bits.
The public plan still has 256-bit words.

```sh
d=$(mktemp -d)
python3 - "$d" <<'PY'
from pathlib import Path
import sys
for n in (120, 121):
    signature = "p 0 -o " * n + "o"
    (Path(sys.argv[1]) / f"perm{n}.no").write_text(
        f"p : nat -> type\no : type\nf : {signature}\n%synth use : {signature}\n")
PY
python3 benchmarks/gold.py --spine --samples 1 --warmups 0 \
  --spine-source "$d/perm120.no" --spine-source "$d/perm121.no" \
  --json "$d/results.json"
```

For the optional [CUDA helper comparison](../proof/bench/README.md),
build the driver as described there. From the same shell, export the
larger input again and check the saved control against its LF source.

```sh
lean=formal/.lake/build/bin/no-lean
driver=${CARGO_TARGET_DIR:-proof/target}/release/bench-helpers
"$lean" --spine-plan "$d/perm121.no" > "$d/perm121.plan" &&
"$lean" --spine-values "$d/perm121.no" > "$d/perm121.values" &&
CUDA_VISIBLE_DEVICES=0 "$driver" --early "$d/perm121.plan" "$d/perm121.values" 7 \
  --save-control "$d/control.gold" &&
proof/lean/.lake/build/bin/no-lean-projection --verify-gold-spine padded \
  "$d/perm121.no" "$d/control.gold"
```

### Cost of fixing public arguments

Run [disclosure.py](disclosure.py) on POSIX to compare each original
assignment with projections of that same record. The benchmark fixes
the first 12 or all 24 worker dates in `review24`, the shared address
in `overlap256`, or the first factor in `product256`. The inputs are public
examples. Fixing fewer arguments gives no guarantee that the others
stay hidden.

```sh
proof/lean/build.sh
python3 benchmarks/disclosure.py --json disclosure.json
```

Select one workload with `--case product256`, `--case overlap256` or
`--case review24`.
`--no`, `--gold` and `--lean-gold PATH` select existing binaries.
Solving and exporting the original plan and record happen once outside
timing. Rows give median wall and child CPU milliseconds including
startup, with fresh proofs each round.

* `prep` times [specialization and assignment projection](../proof/lean/README.md#fixing-public-arguments).
  `publish` measures the whole interval through Rust proof generation.
* `rust-vfy` checks the prepared plan and proof. `total` measures the
  interval from the start of preparation through this check.
* `lean-src` separately checks the original source, plan and proof
  with any public claims. By default it checks the first measured
  proof in each row. Use `--source-checks N` up to `--samples N`.

Each variant's `cap` is its verified plain packet count minus one.
The `packets` column counts the packets in that mode's proof. The
`values` column counts fields in the assignment passed to the prover
before any internal digit expansion. JSON includes raw timings, byte
sizes and SHA-256 hashes of the tools, inputs and proofs. Neither reader receives the assignment.

### Compare the two-stage projection cost

On POSIX, build the Lean checker first. Use `--lean` and `--replay`
to select existing executables. The default builds `no-replay` in
release mode and uses `formal/.lake/build/bin/no-lean`.

```sh
(cd formal && lake build no-lean)
python3 benchmarks/gold.py --projection --samples 9 --json comparison.json
```

Lean checks the original and lowered assignments once outside timing.
Each disclosed row gets a fresh commitment. The source plan can use FRI
directly when it has an addition, multiplication or equality gate.

| Row | Public plan and record | Verification |
| --- | --- | --- |
| `exact`, `exact-compact` | Source plan with full or compact record | `--verify-exact` checks every integer gate and the pinned commitment. There is no proof file. |
| `fri-compact` | Source plan with compact record | `--verify-projection` checks the exact reconstruction and sampled FRI proof. |
| `ring`, `ring-compact` | Comparison-lowered plan with full or compact record | Linked FRI check. The full record relies on sampled checks for retained ring gates. Compact replay checks every gate exactly. |
| `plain`, `padded` | Source plan, no record at verification | Gold checks all packets for the existence of an assignment. |

`extract` times checked `--boundary` conversion from full values. Full
`--commit` checks spelling and width. Compact commitment also checks
the reconstructed assignment. `total` starts with the indicated record
and adds commitment and proving where applicable. `from-full` includes
extraction. Both are medians of paired sums. Side bytes count the record,
nonce, hex root and any statement, excluding the public plan.

The harness sets `NO_JOBS=1`, reverses the order each round and reports
median wall and child CPU milliseconds including startup. Child CPU is
user plus system time from `RUSAGE_CHILDREN`. JSON includes samples,
input sizes, hashes and ratios of Gold to full ring medians.

## Scaling across limits

You can mix larger cases and controls in a single comparison.

```sh
python3 benchmarks/solve.py --baseline /path/to/earlier/no --samples 3 --warmups 1 \
  --case complete16 --case reverse64 --case complete10 --case reverse \
  --json scaling.json --markdown scaling.md
```

If No exhausts its search or LF budget or reaches the process timeout,
the affected backend and case receive a `limit` entry in place of all
samples. The driver continues with the other revisions, cases and selected
references. A limit provides no evidence that the query has no answer.
Ratios require completed measurements on both sides.

A partial report has JSON status `limited`, a nonempty `error` and a
nonzero exit code. Status `failed` means a hard error stopped the run.
Only `complete` exits successfully. An explicit zkFOL reduction limit is
reported per query. An external VM timeout or ambiguous heap error still
stops the run.

## Search and checking

To isolate answer checking, run this optional diagnostic from the checkout.

```sh
cargo test --release --locked --features bench --bin no solver_phases::solve_cost -- --exact --ignored --nocapture
```

Each row reports median nanoseconds over eleven paired trials after two
warmups. Both paths start with a fresh search on one prepared signature
and must return the same expected answer. The checked path also records
the derivation, reconstructs the claim and verifies it in the LF kernel.
The difference includes all three costs.

## Workloads

| Cases | Task |
| --- | --- |
| `scalar17`, `list17` | Recover 64 digits of the same Sudoku using scalar or nested list judgments. |
| `scalar80`, `list80` | Recover only the first digit. |
| `scalar81`, `list81` | Check the complete supplied board. |
| `append`, `reverse`, `backtrack` | Append two eight-element lists, reverse one through repeated append, or search for the prefix whose reverse matches seven supplied elements. |
| `square`, `nonsquare` | Find the natural square root of 144 or establish that 145 has none. |
| `fib12`, `recursive12` | Compute 144 using the same recurrence. Reversing two disjoint base clauses currently skips the matrix-power optimization. |
| `total32`, `choices` | Sum 1 through 32 recursively or return any valid first permutation under constraints. |

Only the two Fibonacci controls use legacy `%rule` queries. The other
workloads use typed LF judgments. Successful answers include reconstruction
and checking in the normal No executable. No timing includes proof export
or independent replay. The [recursive total](../examples/numerics.no)
sums signed integers. The benchmark reads this module directly. The
[basics example](../examples/basics.no) imports it, so its answers
display the qualified names `numerics::total`, `numerics::fact` and
`numerics::triples`. Both displays widen nonnegative list elements with
`of_nat`. For `total32`, a warm block uses 12 queries so that fast replies
can be timed even when the reader receives several lines together. First
and total still use one query. The [choices query](../examples/choices.no)
accepts any of the four checked tuples regardless of discovery order.

The `square` and `nonsquare` cases use all declarations from the
[inverse example](../examples/inverse.no), including the signed affine
and Euclidean division definitions. Their setup is part of the first
answer time. Before comparing reports, match the program and query
hash in `config.cases.square.sha256` and the warm block size in
`config.cases.square.batch`, substituting the relevant case name.
Use one driver and checkout with `--no` and `--baseline` to run both
executables on the same source.

Request `--case append32`, `--case reverse32`, `--case revfail32` or
`--case reverse64` explicitly for larger lists. The failure control asks
whether a non-palindrome reverses to itself.

See [scheduling](SCHEDULING.md) for two-worker deadlines, a lab
demonstration with a separate reviewer and [crew dispatch](SCHEDULING.md#crew-dispatch).
[Round-robin calendars](ROUND_ROBIN.md) use the checked permutation library
to schedule a league with fixed games and test cross-division conflicts.

### Rectangular blocks

```sh
python3 benchmarks/solve.py --case weighted5 --case weighted6 --case weighted8
```

Each block has 8–12 rows of 10–14 seats. The query fixes the total
at 120 times the number of blocks. The driver checks each pair of
dimensions and recomputes the total. In a [paired run](#scaling-across-limits),
if either solver exhausts its budget, the report keeps the other
solver’s measurements and omits both speed ratios.

### Checked grids

Use `--case grid16` to recover the missing diagonal of a 16×16 grid.
The driver combines the [typed layout](../examples/grid_layout.no) with
48 permutation judgments. Each row has one gap, so the expected board
is unique. Run `python3 benchmarks/test_solve.py Latency.test_grid16`
to verify the explicit graph and reject it against an altered clue.

The [runnable example](../examples/grids.no) checks permutations on
rows and distinctness on columns and boxes. Replace its final query
with `%query all sudoku _ 2` to enumerate all 288 boards.
`python3 benchmarks/test_solve.py Latency.test_grid4` compares that
multiset with the [native decoder control](../tests/fixtures/native-grids.no).
The full CI run includes this comparison.

With the release binary at `6a5a655` on one pinned CPU, five alternating
runs gave median times of 418 ms for the checked enumeration and 8.3 ms
for the native search. The former reconstructs and checks an LF proof
for each answer. For the 16×16 diagonal the example’s graph replayed
at the default allowance while expanded text exceeded it. A 25×25
diagonal exhausted the LF answer allowance even with graph output.

## Fibonacci controls

`fib12` and `recursive12` retain the original [search clauses](legacy-recurrence.no)
and batch sizes. Switching to layout changed the source hashes.
The first uses No's matrix-power optimization.
The second reverses the base clauses, leaving ordinary recursive search.
Both still map to the same zkFOL relation.

Three opt-in cases use [typed doubling](../RELATIONS.md#fibonacci-by-doubling).
They change the algorithm and include LF answer checking. Keep them separate
from the legacy comparison. The reduced query checks two remainders per step.
The driver computes the expected answers by linear iteration before timing.

```sh
python3 benchmarks/solve.py --samples 11 --warmups 2 --case fib12 --case recursive12 \
  --case doubling12 --case doubling10000 --case reduced10000 --json fibonacci.json
```

For example, a release build at `2c9bee1` with the earlier syntax on one
Core i9-12900K logical CPU gave these median wall times in milliseconds.

| Case | First | Warm |
| --- | ---: | ---: |
| `fib12` | 0.720 | 0.00146 |
| `recursive12` | 0.849 | 0.186 |
| `doubling12` | 0.915 | 0.0283 |
| `doubling10000` | 3.473 | 2.492 |
| `reduced10000` | 1.588 | 0.618 |

## Higher-order evaluation

The [No program](hoas.no) and [Twelf signature](hoas.elf) implement the same
call-by-value evaluator. A lambda body is an LF function. The application
rule evaluates the function and argument, substitutes the argument by LF
application, then evaluates the body.

```sh
TWELF_SERVER=/path/to/twelf-server python3 benchmarks/solve.py \
  --compare twelf --case hoas1 --case hoas2 --case hoas4 --case hoasfail4 \
  --case hoas8 --case hoasfail8 --case hoas16 --case hoasfail16 --case hoas32 --case hoasfail32 \
  --case hoas64 --case hoasfail64 --case hoas128 --case hoasfail128 \
  --case hoasid8 --case hoasid16 --case hoasid32 --case hoasid64 --case hoasid128 \
  --json evaluation.json
```

In `hoasN`, `rotate` maps a selector `f` to one that calls `f b c a` on
arguments `a b c`. Repeated applications of `twice` perform N rotations
of the first selector. The three arguments are unary literals 0, 1 and 2,
so the expected result is the literal N modulo 3. The `hoasidN` controls
apply identity N times to 1. At 32 and 64 applications the rotation must
return `lit (s (s z))` and `lit (s z)` respectively. A resource limit leaves
that case unscored and the run exits nonzero. Other completed rows remain
in the report.

The `hoasfailN` cases require the wrong result, 0. Before timing each
miss, the driver checks the corresponding open query on that backend.
A limit on this control leaves the miss unscored. An incorrect
`no_answer` on the open query is a hard error. Only a successful control
followed by a verified rejection of 0 counts as a timed miss. To replay the
positive derivations through 128 applications independently and reject
them against the changed goals, build `no-check` and run
`python3 benchmarks/test_hoas.py`. This checks both the text and the
[explicit graph](../LF.md#replaying-compiled-lf-evidence) and compares the
graph byte for byte with independent compilation of the text.

## Optional references

With [Twelf](twelf.elf) installed, use

```sh
TWELF_SERVER=/path/to/twelf-server python3 benchmarks/solve.py \
  --compare twelf --case append --case reverse --case backtrack --json twelf.json
```

Twelf measures startup, signature loading and the first verified reply
on each fresh server. A separate server per case handles the entire warm
series. After warmups, every request counts, including those that trigger
garbage collection. Times include query parsing, solving, printing the
substitution and the pipe round trip. Earlier reports took the same
numbered reply from each new server. Those samples could repeatedly
include one startup collection, so remeasure before comparing warm times.

See [the zkFOL adapter](zkfol/README.md) for its prebuilt environment and
`--compare zkfol`. Its first time covers opening a query and obtaining an
answer inside an existing VM. Its warm time covers the first answer on an
already opened query. Both adapters run separately from the No pairs.
Consult their JSON metadata before comparing these different boundaries.
