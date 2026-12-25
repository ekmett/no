# Runtime specialization

[perm9](examples/sudoku.no) is an ordinary type family. It uses 18
strict bounds and 36 disequalities. Rename the family consistently and
it still gets the same propagation.

```sh
no --anf examples/sudoku.no
no --jit-proof examples/sudoku.no > law.no
no --proof examples/sudoku.no > solution.no
```

The first command shows the selected search plan. The second prints a
checked law for all arguments. The third prints the proof for this puzzle.
Both proofs can be replayed after the original declarations. For example,

```sh
sed '/^%query/,$d' examples/sudoku.no > replay.no
cat law.no solution.no >> replay.no
no replay.no
```

## Checked list constraints

`%use constraints.` supplies ordinary LF constructors. With specialization
enabled, a known list spine can suspend as one `allDifferent`, `atMost`
or `permutation` goal. The selector starts at the checked declaration and
follows its premise families through the projected library clauses. An
extra user clause for any reachable family disables that plan. A named
proof of the entire interval condition in `domainCons` can also extend
`inDomain`, so it disables the permutation plan. An unrelated
declaration with the same spelling in another signature
selects no plan.

For a closed spine `Xs`, `permutation N Xs` requires `N = length Xs`,
every element in `1..N` and pairwise distinct entries. `allDifferent Xs`
requires distinct natural numbers and gives no upper bound. Both tests
reject aliases of the same free cell and exclude occupied values from
the other cells.

If the remaining domains of an `allDifferent` goal lie in an interval
of at most 64 consecutive machine naturals, the solver can count the
union exactly after removing holes. Fewer values than cells rule out a
solution. Equal counts require each available value to occur, so a
unique possible location forces that cell. This works with separate
`inDomain` guards, shifted intervals and nonconsecutive values.
Before scanning more than 64 exclusions per cell on average, the
solver checks that the remaining endpoints fit. Successful indexed
scans still account for every exclusion.

A sufficient total count can still hide a shortage among a subset of
cells. The solver looks for a matching from the remaining cells to
their allowed values. A cell can take a vacant value or displace its
owner along a path ending at a vacancy. A failed attempt returns a
set of visited values. The solver independently scans all original
domains, counting cells whose entire domain lies in that set. It
rejects the branch only if those cells outnumber the visited values.
Otherwise the attempted matching is inconclusive. Checking a shortage
takes one linear scan and needs no owner identities.

For `n` free cells, a cell with at least `n` choices can wait until
all others are matched. Each insertion tracks visited values in a
fresh mask shared across every retry. At most `n-1` occupied values
can be visited, even on an unsuccessful path. The matching work per
group per propagation pass is therefore quadratic in `n`, with at
most 64 cells. A 65th cell restricted to the same 64 values already
proves a shortage. Each wakeup reads the current domains again.

Ordinary depth-first search also checks the remaining wires of each
permutation for a matching. It does this only when the cheaper support
checks find no missing value or forced placement and exact cover has
returned no proposal. The check uses the same finite domains whether
the group came from the library, a specialized comparison family or
a search primitive. Decoder walks keep their original permutation
choices and cached support dependencies.

For `atMost K Xs`, ordinary depth-first search can suspend a closed list
of at most 64 numbers or free wires with a known machine-sized capacity.
More than `K` copies of a fixed number or of the same free wire already
contradict the bound. Other repeats consume separate positions. No
range is inferred beyond the natural lower bound.

When the free domains fit in one window of 64 machine naturals, the
usual candidate sets are the distinct domains and their union.
A fixed number inside the window contributes a singleton domain.
Count every position whose original domain lies entirely within a
set of `d` values. More than `K*d` positions prove a shortage. Exactly
`K*d` fill those values, so other positions must use values outside
the set. The resulting exclusions also reach other constraints on
the same wires. This single pass can miss other tight sets. It scans
at most 64 exclusions per free position on average and skips the
indexed test if the window or scan would be larger. Decoder walks
use the original clauses throughout.

When the indexed window does not fit, ordinary search can still use
the same checks for `allDifferent` and `atMost` on up to 64 positions.
For example, a window from day 1 to day 65 with day 2 unavailable
has only 64 possible dates. Translating every date by a large integer
leaves these choices intact. Each distinct available value has one
column, even where intervals overlap. Repeated positions retain
separate rows. A fixed value consumes capacity exactly where it
occurs in the free domains.

Any solution for the full list also works on a sublist. The solver
can therefore check a shortage or a tight set among bounded positions
even when another position has no upper bound. Each included position
keeps its whole domain. Positions with a missing bound or more than
64 choices are left out of this check and keep all their original
constraints. For instance, three bookings restricted to Monday
and Tuesday cannot fit in one room with one slot per day, even
when a fourth booking has no deadline. Conversely, finding room
for three bookings still leaves the fourth to be scheduled.

The pass scans at most 64 recorded exclusions per free position on
average. It counts choices after removing duplicate and exterior
exclusions. Disjoint ranges use independent tables, skipping the
gaps between them. Each position contributes at most 64 choices.
A table whose union exceeds 64 values is discarded in full.
Validated deletions apply only to the included wires at their
original values. Decoder walks retain their existing choices.

For `allDifferent` and `atMost 1`, ordinary search can also find tight
sets that span several different domains. It tries this when another
group, a comparison between wires or an equation is present. Starting
at a shared matched value, follow the choices of its owner and then
the owners of those choices. Reaching a vacancy leaves a way to move
the starting owner. Otherwise the reached values suggest a cut.
Only the [independent count](formal/Capacity.lean) on the original
masks authorizes a deletion. The matching supplies no answer.

A cut that can remove an option has fewer than `n` values for `n`
positions. It cannot confine a deferred row with at least `n` options.
Each start visits at most `n` matched values. Checking the resulting
cuts costs at most quadratic work in total. A single group with only
unary bounds skips the pass. So does a graph where every row and
value has degree two, since every edge lies on an alternating cycle.
Permutation feasibility checks and decoder walks omit this filtering.

Open lists still use the generating LF clauses. When
propagation stalls without a finite choice, unfolding exposes scalar
guards again.

For a successful row the solver runs the original constructors on the
assigned arguments. The proof contains ordinary premises such as
`apartCons` and `domainCons`. The independent checker receives no
propagation rule. Use `--no-jit` to search directly with the constructors.
The two paths may differ in first answer and branch order, as in the
scalar example below. The `--jit-proof` equivalence maps apply to
transparent arithmetic families.

## What gets checked

1. [Lowering](src/jit.rs) builds an ordinary search clause from the body
   of a transparent family over natural arguments. The scalar pass handles
   conjunctions of `lt`, `ne` and atomic refutations over parameters,
   literals, addition and multiplication. It shares repeated applications
   and joins adjacent inclusive constant bounds into a range. Only direct
   positive comparisons enter the permutation recognizer.
2. The specializer looks for one lower bound of zero and one strict upper
   bound of N+1 per argument, plus each unordered pair exactly once in an
   `ne`. Extra guards, duplicates, missing comparisons and multiple clauses
   of the same name and arity keep the scalar plan. Candidates are limited
   to 16 parameters to bound the generated proof size.
3. The compiler emits two linear maps between the original family and the
   specification in the plan's slot order. For an already ordered formula
   these are identities after unfolding. Reordered conjunctions use
   projections and additive pairing. The checker validates both directions
   for arbitrary natural arguments before installing the plan.
4. Search dispatches to a precompiled permutation propagator. If N distinct
   values come from 1 through N, every value occurs exactly once. Thus a
   value with a single possible position forces that assignment. A missing
   position fails the branch. This inference is stronger than independently
   propagating pairs.

The LF law establishes equivalence of the predicates. The implementation
of domain filtering, completeness of search and the CPU execution of the
propagator remain outside that proof. The independent ground check uses
the original definition. This is load-time selection of a compiled routine.
The [stack compiler](LF.md#compiler-experiment) separately checks which
observations its evaluator preserves. Extending this argument to the
propagator and generating native code remain open.

## What can change

[This four-variable example](examples/choices.no) has four solutions.
Only `d` can be 4. The guard `ne (add b 1) d` also rules out `b = 3`.
The checked constructor takes the permutation proof and four arithmetic
proofs, so each returned tuple can be checked against that declaration.

Inspect the temporary for `add b 1` with `no --anf`. The permutation
propagator can fix `d = 4` before branching. Excluding 4 from the
temporary excludes 3 from `b` through the
[affine class](RELATIONS.md#sharing-integer-coordinates). Ordinary
search compares this smaller domain against the other choices.
Writing the guard as `ne b (sub d 1)` instead puts the same exclusion
directly on `b` once `d` is known.

In a run with either guard, specialization returned `2 1 3 4` first.
With `--no-jit`, separate comparisons returned `1 2 3 4` first.
Both enumerated the same four tuples.

The law concerns truth for each tuple. Order, search effort and first answer
are separate observations. Replaying choices by branch number would require
a stable decision order and partitioning policy. An LF answer can be replayed
against its signature independently of the search path.

## Cost

[The benchmark](tests/bench_permutation.py) compares the built-in from
`39cae96` with `431e752` using the same Rattle toolchain on one pinned
i9-12900K core. Both runs solve the same 17 clues and return identical
answers. Results below are medians of 12 timed runs after a warm-up,
with interleaved ordering. Single runs include process launch, parsing,
checking, plan selection and search. Incremental time is the difference
between 64 queries in one file and a single query, divided by 63.

| Puzzle and implementation | Minimum solver steps | Single run | Incremental |
| --- | ---: | ---: | ---: |
| Scalar, built-in | 10,914 | 2.071 ms | 1.440 ms |
| Scalar, specialized | 10,914 | 2.316 ms | 1.479 ms |
| Vector, built-in | 10,951 | 2.066 ms | 1.470 ms |
| Vector, specialized | 10,951 | 2.353 ms | 1.508 ms |

The step budget for search excludes LF checking. The timings cover these
examples on one machine. With `--no-jit` the interpreter exhausted the
default million steps on both examples. The test suite compares all 24
answers for a four-place definition with specialization enabled and disabled.

To reproduce, place the Rattle binary named `no` and the two Sudoku
sources from `39cae96` in a baseline directory. Run from the repository root.

```sh
taskset -c 2 python3 tests/bench_permutation.py /path/to/baseline bazel-bin/no
```
