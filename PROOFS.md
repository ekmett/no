# What a Clank proof establishes

| Input | Artifact | What the verifier checks |
| --- | --- | --- |
| `%synth` | LF term | A supplied term inhabits the requested type and obeys its quantities. |
| `%find` | LF counterexample | The selected natural is within the requested bound and the evidence refutes that instance. |
| `%contra` | Linear map | The term has the dual arrow type and satisfies the cut equation. |
| A single typed `%query` | Ground derivation | The conclusion instantiates the query, preserving fixed values and shared variables. |
| `--certify` | LF check commands | Each proposed term has the accompanying type in the given signature. Check that the displayed goal is the one you intended. |
| `--jit-proof` | Pair of linear maps | The source family and the propagation plan's logical specification imply each other. |
| Bounded arithmetic | Winterfell proof | There is an assignment of bounded naturals satisfying the compiled constraints. |
| Sudoku | Winterfell proof | A grid satisfies the public puzzle and Sudoku rules. |
| Inhabitation | Winterfell proof | Some linear application tree has the goal type in the supplied simple signature. |
| Ordered synthesis | Winterfell proof | Every earlier short candidate fails and the indicated candidate succeeds. |
| Sudoku uniqueness | Exact-cover tree | All completions agree, all are impossible, or two explicit grids differ. |
| Forced-move Sudoku uniqueness | Winterfell proof | The published grid is valid and every blank follows from the clues by forcing alone. |

## Replaying a synthesis result

```sh
clank --proof examples/transpose.clank > transpose.proof
clank --verify-proof transpose.proof examples/transpose.clank
```

The verifier reads the original file, builds a fresh signature, and consumes
one assignment for each generated definition. It checks the supplied
right-hand side in place of searching. The proof cannot introduce a new
assumption or change the requested type. The same commands work with
`examples/hypothetical.clank`, `examples/refute.clank`,
`examples/contra.clank`, `examples/sudoku.clank` and
`examples/vector-sudoku.clank`.

The result is relative to all assumptions in the original file. In the
transpose example those include the vector constructors and the library
operations. The types constrain shapes and uses. Giving the operations
their usual meanings is a separate step.

A certificate may contain another valid inhabitant, or another valid
counterexample within the bound. Replay makes no claim about the algorithm
that produced it, the first answer, search exhaustion or execution time.
The [replay tests](tests/replay.py) use an LF budget that allows checking
the transpose proof but runs out during synthesis.

Each single-answer query needs one `%check` after the assignments.
Replay currently supports constructor patterns, literals and variables.
Query-side arithmetic that needs auxiliary equations, list search and
`%query all` are outside this replay fragment.

## Three choices for a synthesis goal

Use `--proof` for replay of a full LF result, including transpose.
For a signature of atomic types and simple linear or unrestricted arrows,
there are also two STARK statements. Both use the same optional proof
executable. Set `c` to the Clank executable and run from the repository root.

```sh
set -o pipefail
cargo build --locked --release --manifest-path proof/Cargo.toml
d=proof/target/release/clank-grid
goal=examples/apply.clank
```

### Inhabitation

```sh
"$c" --term-air "$goal" > term.air
"$c" --proof "$goal" > witness
"$c" --term-witness witness "$goal" | "$d" prove-term term.air term.stark
"$d" verify-term term.air term.stark
```

The `witness` assignment can come from a different procedure or a person.
The public compiler reads only the signature and goal. The verifier should
generate its own `term.air` from those inputs. The STARK establishes existence
of a term. It does not bind a specific surface spelling or even a specific
winner. A separate check of a particular term uses `--verify-proof`.

For example, let the [weighted search](RELATIONS.md#weighted-choices-and-restarts)
choose an argument order for [exchange](examples/exchange.clank).

```sh
s=examples/exchange.clank
"$c" --term-air "$s" > exchange.air
for seed in 0 1; do
  "$c" --proof --luby 32 --weight y=3 --seed "$seed" "$s" > "$seed.proof"
  "$c" --verify-proof "$seed.proof" "$s"
  "$c" --term-witness "$seed.proof" "$s" |
    "$d" prove-term exchange.air "$seed.stark"
  "$d" verify-term exchange.air "$seed.stark"
done
```

Seed 0 gives `f y x` and seed 1 gives `f x y`. Both proofs use the same
public statement. The seeds, weights, restart limits and failed attempts
are outside the verifier. A claim about the search order requires a
separate relation.

[The stack checker](proof/src/search/term.rs) opens the outer binders and
checks a postfix body with a fixed stack depth of 12. It tracks the type of
each entry and whether it depends on linear variables. An unrestricted
argument must have no linear dependencies. The final stack contains one
entry at the goal type with all linear inputs accounted for.

For arrow-only signatures each linear variable is pushed exactly once.
An [additive signature](examples/additive.clank) also admits `pair`, `fst`
and `snd`. Here `fn x => <f x, g x>` pushes `x` once on each side. The AIR
tracks one membership bit per linear input per stack slot. Application
requires disjoint sets and takes their union. Pairing requires equal sets
and keeps that set. Either projection preserves the set. Two branches that
consume different variables fail even if their usage counts agree.

The type algebra and variable inventory are public. Every intermediate
type must be present in that algebra. There are at most 65,535 instructions
and fewer than 255 trace columns. The width is 25 plus one per atom, one
per arrow type, three per additive type and one per linear binder (twelve
per binder when the signature contains an additive type). Nested lambda
introductions inside the body and dependent types are outside this AIR.
The ordered short-search AIR below still requires arrow-only signatures.

### Ordered short search

```sh
"$c" --synth-air "$goal" > search.air
"$c" --synth-trace "$goal" | "$d" prove-search search.air search.stark
"$d" verify-search search.air search.stark > winner
"$c" --verify-proof winner "$goal"
```

[The short-search AIR](proof/src/search.rs) checks the enumeration used
by the first synthesis pass. It orders locals from innermost out, followed
by declared objects in source order. It tries atoms, one argument and two
arguments in order. One-hot selectors determine each candidate's rank.
The rank starts at zero and advances by one on rejection. Acceptance holds
the rank fixed through padding. The public winning rank selects the term
printed after verification. The type transition table and the linear
usage constraints determine whether a candidate succeeds.

This is a proof about the specified enumeration, not a CPU instruction
trace of the Clank executable. It supports up to 4,095 candidates examined.
Both synthesis backends accept at most 48 available atoms and 1,024
interned simple types. The application example takes five attempts.
The tactic that discovers an indexed fold for transpose is outside the
short-search relation. Neither first success nor existence proves uniqueness.

### Fixed-signature scaling

The following run keeps the signature and goal fixed and increases the size
of an externally supplied witness `f (f (... x))`. These are release
measurements from one pinned i9-12900K core. Verification includes parsing
the public IR, decoding the proof and checking it, with files already in
memory. Times are medians of 21 verifier calls. Each proof was made once.

| Rows | Applications | Bytes | Prove, ms | Verify, ms |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 3 | 44,936 | 0.505 | 0.333 |
| 32 | 15 | 83,302 | 1.669 | 0.705 |
| 128 | 63 | 129,218 | 6.848 | 1.123 |
| 512 | 255 | 186,470 | 29.774 | 1.597 |
| 2,048 | 1,023 | 248,215 | 131.921 | 2.065 |
| 8,192 | 4,095 | 323,935 | 573.899 | 2.597 |

This measures dependence on witness length with one fixed checker.
Processing a growing public signature has its own cost. The measurements
do not establish an asymptotic complexity bound.

```sh
taskset -c 2 cargo test --release --locked --manifest-path proof/Cargo.toml scaling -- --ignored --nocapture
```

## Is the synthesized term unique?

```sh
clank --unique-term examples/apply.clank > apply.tree
clank --verify-unique-term apply.tree examples/apply.clank
clank --unique-term examples/exchange.clank
```

For a closed formula built only from fresh atomic sorts and linear arrows,
[the term checker](src/linear.rs) counts β-normal, η-long inhabitants up
to renaming, stopping at two. It requires a single synthesis goal, no
object constants, no built-in natural or void types, and at most 256
atomic occurrences. It does not assign this interpretation to dependent
goals or unrestricted functions.

Every arrow on the right introduces a binder. Every atomic goal has to
be headed by an unused local of that result sort, fully applied to its
own subgoals. Each step therefore pairs a positive occurrence in the
type with a distinct negative occurrence. The checker visits arguments
in order, extending lexical scope and consuming each binder once. An
unmatched binder invalidates the candidate. The finite certificate
records forced heads and both successful and failed branches at choices.
Replaying a rival pair needs only two paths and the index where they
disagree. Each resulting term goes through the LF type checker.

Linear application has one inhabitant in this fragment. In
[exchange](examples/exchange.clank), both `f x y` and `f y x` work.
The two syntactic terms could agree for some interpretations of `f`.
This is not a proof of inequality under an arbitrary behavioral quotient.
The [independent tests](tests/linear.py) count by partitioning the
context among premises instead. A search budget error is inconclusive.

## Positive uniqueness and constructive rivals

[The LF example](examples/unique.clank) separates existence from
`Only x`, which maps any valid `y` to `Not (Apart x y)`. A second
solution together with distinguishing evidence constructs a first-class
refutation using two `counter` introductions. Interpreting agreement as
equality requires that apartness be tight, or a separate conversion proof.
This concerns solutions modulo the chosen equality. Different derivation
trees can yield the same solution.

[The Sudoku checker](src/unique.rs) uses that distinction at the level
of filled cells. It is a separate native checker for 9×9 exact cover.
The LF example specifies the idea, and the Sudoku evidence has its own
format.

```sh
"$c" --unique examples/sudoku.clues > unique.cert
"$c" --verify-unique unique.cert examples/sudoku.clues
"$d" prove-unique examples/sudoku.clues unique.stark < unique.cert
"$d" verify-unique examples/sudoku.clues unique.stark
```

An exact-cover slot names a cell, row-digit, column-digit or box-digit.
A `force` command cites a slot with one remaining candidate. Every
completion has to choose that candidate. A `closed` command cites a slot
with none. A `split` requires one child proof for each remaining candidate
in canonical order. A `done` leaf contributes one complete grid. A `rival`
certificate instead gives two valid completions and a distinguishing cell.
Conflicting givens are rejected as invalid input. Exhausting the generation
budget yields no certificate.

The supplied 17 clues admit 64 forced steps, of which 40 are cell singles,
19 row singles and 5 column singles. The direct certificate is 684 bytes.
The optional [uniqueness AIR](proof/src/uniqueness.rs) handles branch-free
certificates only. It publishes the 81-byte solution, checks its validity,
starts with just the given cells marked, and proves each additional
mark forced by previously marked cells. Its proof including the public grid
is 242,637 bytes for this puzzle. Direct replay is smaller here. For other
puzzles an explicit tree can be exponential in the problem size.

## Bounded arithmetic STARK

Use public data. The STARK backends expose witness information.
Build the optional proof executable with Cargo, and choose a Clank
executable built by Rattle or Cargo.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml
bridge=proof/target/release/clank-grid
src=examples/pythagoras.clank
clank --air 32 "$src" > triangle.air
clank --air-witness 32 "$src" | "$bridge" prove-air triangle.air triangle.stark
"$bridge" verify-air triangle.air triangle.stark
```

The verifier should generate `triangle.air` from its own intended source
and bit bound. The proof binds the entire public IR, including literals
and wiring. Source parsing and lowering are trusted. Verification takes
only that public statement and the proof. The assignment need not be
retained. Keep pipelines under `set -o pipefail` in automation.

The [example](examples/pythagoras.clank) asks for `1 ≤ a < b ≤ 24`
and `a² + b² = 25²`. The current solver finds 7 and 24. The claim
allows every satisfying pair. It also allows equivalent source files that
produce identical public constraints.

### Supported arithmetic

The [frontend](src/air.rs) expands an acyclic chain of single-clause
`%rule` definitions, or transparent arithmetic families over `LT` and `NE`.
It accepts one existential query. It handles equality, disequality,
order comparisons, `between`, natural checks, addition, multiplication,
exact nonnegative subtraction and squaring. Every input and intermediate
must fit the chosen unsigned width. Widths are multiples of 16 from 16 to
512 subject to the column budget. This defines a bounded fragment of
ordinary Clank arithmetic. Failure to find a bounded assignment is
inconclusive.

The [backend](proof/src/natural.rs) allocates a 32-row trace over the
Goldilocks field. Each 16-bit digit, one-bit addition carry and 24-bit
multiplication carry uses a bit column and an accumulator. The initial
accumulator is zero. The recurrence doubles and adds the next bit.
Periodic selectors force leading bits to zero. The last transition checks
the wiring and final digit equations. A multiple of `s(s−1)` for the
public final selector `s` vanishes on all trace rows and fixes the leading
degree even for all-zero limbs.

With `B = 65536` and up to 32 digits per word, the low multiplication
diagonals obey

```
carry[k] + sum(x[i] * y[k-i]) = z[k] + B * carry[k+1]
```

Both endpoint carries are zero. Products above the highest output
diagonal must sum to zero. They are nonnegative, and even 1024 products
of 16-bit digits sum to less than 2^42. Each side of a low diagonal is
also below the field modulus. Thus the digit equations check exact
bounded products. A comparison uses a nonnegative slack. Disequality
uses the inverse of a sum of squared digit differences.

The implementation rejects traces reaching 255 columns. A larger
computation may require splitting, a different layout, or a smaller bit
bound. The proof executable and extended LF kernel are experimental and
have not been formally verified or independently audited.

Run `python3 tests/air.py /path/to/clank /path/to/clank-grid` for positive
and negative cases. These include a changed public bound that still
permits the same witness, arithmetic overflow, and attempts to supply
a modular result where an integer result is required.
