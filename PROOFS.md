# What a No proof establishes

| Input | Artifact | What the verifier checks |
| --- | --- | --- |
| `%synth` | LF term | A supplied term inhabits the requested type and obeys its quantities. |
| `%find` | LF counterexample | The selected natural is within the requested bound and the evidence refutes that instance. |
| `%contra` | Linear map | The term has the dual arrow type and satisfies the cut equation. |
| A single typed `%query` | Ground derivation | The conclusion instantiates the query, preserving fixed values and shared variables. |
| `--certify` | LF check commands | Each proposed term has the accompanying type in the given signature. Check that the displayed goal is the one you intended. |
| `--jit-proof` | Pair of linear maps | The source family and the propagation plan's logical specification imply each other. |
| Bounded arithmetic | Winterfell proof | There is an assignment of bounded naturals satisfying the compiled constraints. |
| [`no-lean --verify-relative`](LF.md#checking-a-proof-relative-to-declarations) | Explicit signature and its LF graph with bindings, typed query answers or both | Bindings check in their declaration prefixes and answers check in the completed signature. Each respects the binder grades. |
| `no-lean --sudoku` | Public 9×9 clues and solution | Every clue agrees and all 27 groups are permutations. |
| `no-lean --board` | LF certificate | The supplied grid satisfies the list-based Sudoku judgment and agrees with the clues. |
| Inhabitation | Winterfell proof | An application and additive tree has the goal type in the supplied simple signature. |
| [`no-lean --relation`](formal/README.md#checking-a-source-relation) | Scalar LF family, exported plan and full integer record | The checked plan and exact assignment establish the printed instance of the original decoded formula. |
| [`no-lean --link-ring`](formal/README.md#compiling-comparisons-into-equations) | Explicit LF graph, source, original and ring plans, full or compact ring record | The decoded ring plan is the specified expansion and the recovered assignment establishes the supplied ground judgment. |
| [`no-lean --answer-support`](formal/README.md#enumerating-bounded-scalar-answers) | One supported scalar definition and query | On success the displayed tuples are exactly those with a completion over the decoded integers and naturals. |
| [`no-lean --link-signed`](#signed-arithmetic) | Width, typed source, ring plan and opening | The recovered signed answer meets the query, exact comparisons and original bounds. The emitted LF certificate can be checked against the source. |
| [`no-lean`](formal/README.md#natural-quantification) | Explicit natural `%find` claim and counterexample | The named natural is in range and its comparison is false. |
| [`no-lean`](formal/README.md#executable-term-checker) | Postfix body | The body has the public goal type relative to the signature, with a balanced linear residual. |
| [`no-lean`](formal/README.md#executable-integer-checker) | Full integer record | Every decoded assignment respects the plan constants, width and all six arithmetic gate kinds. |
| `no-replay` | Full integer record | All natural gates agree with the supplied assignment, and ring operations agree under a late test prime. |
| [`no-replay --audit-delta`](#checking-changes-across-products) | Two or more full revisions | Pulling the change back through shared sums and products gives the same fingerprint difference as evaluating both assignments. |
| `no-replay --verify-exact` | Root, plan, full or compact opening and nonce | The disclosed assignment matches the pinned commitment and satisfies every integer gate. |
| `no-replay --verify-fri` | Root, FRI statement and proof | Transcript only. Authenticated samples agree with the quotient composition, folds and terminal value. The plan and integer opening are unchecked. |
| `no-replay --verify-link` | Full or compact opening and canonical wire column | The externally pinned root matches this plan, nonce and assignment. Every field cell is its prescribed reduction and all integer gates hold. |
| `no-replay --verify-projection` | Plan, full or compact opening, nonce, root, FRI statement and proof | The opening matches the pinned root. The five outside evaluations match the projected rows and the sampled FRI checks pass. Side comparisons and omitted definitions are exact. Compact decoding checks every integer gate. |
| [`no-gold verify`](#experimental-assignment-proofs-with-no-gold) or [`no-lean-projection --verify-gold`](proof/lean/README.md#experimental-goldilocks-proofs) | Public plan, mode and proof | Under the experimental binding and sampling assumptions, a bounded assignment satisfies the plan. |
| [`no-lean-projection --verify-gold-events`](proof/lean/README.md#checking-a-public-lf-graph) | Mode, public LF graph, source and proof | Under the [Gold assumptions](SOUNDNESS.md#lf-typing-for-a-public-graph), the graph is well typed and respects linear usage relative to the declared globals. The proof covers the supplied bindings and each closed answer to a supported query, including repeated variable constraints. The public event plan determines the integer record. |
| [`no-lean-projection --verify-gold-spine`](proof/lean/README.md#lf-proofs-from-public-sources) | Mode, LF source with its imports, and proof | Under the [Gold assumptions](SOUNDNESS.md#lf-inhabitation-from-the-source-alone), the supported goals have a solution. For a sequence, one choice of terms and closed query answers satisfies every goal and pattern under the declared assumptions. The verdict leaves the terms and answers open. |
| `prove-tiles` | Bundle of Winterfell proofs | The arithmetic relation holds with one public integer per shared variable. |
| Ordered synthesis | Winterfell proof | Every earlier short candidate fails and the indicated candidate succeeds. |
| Sudoku uniqueness | Exact-cover tree | All completions agree, all are impossible, or two explicit grids differ. |

## Checking a Sudoku grid

The independent checker reads the scalar, vector or list solution of
the 9×9 example. To check one grid in Lean and replay its certificate
against the original LF query, run

```sh
cargo build --release --locked
(cd formal && lake build no-lean)
d=$(mktemp -d)
target/release/no examples/list-sudoku.no > "$d/grid"
formal/.lake/build/bin/no-lean --sudoku examples/sudoku.clues "$d/grid"
formal/.lake/build/bin/no-lean --board examples/sudoku.clues "$d/grid" > "$d/board.proof"
target/release/no-check --verify-proof "$d/board.proof" examples/list-sudoku.no
```

`--board` emits one compact LF certificate for the list signature.
Only the conclusion mentions the digits. The structure of the proof is
fixed for a 9×9 solution. No infers the indices, checks every application
and discharges all 27 arithmetic premises without running puzzle search.
The verifier supplies its own source and rechecks the clues in its query.

[Sudoku.lean](formal/Sudoku.lean) proves that the Boolean checker accepts
exactly the decoded grids that match every clue and have a permutation of
1 through 9 in every row, column and box. A zero in the clues denotes a
blank. This check establishes one solution.
[Uniqueness](#positive-uniqueness-and-constructive-rivals) requires
evidence covering every possible completion.

[Board.lean](formal/Board.lean) connects that same check to the five
premises of [`board`](examples/list-sudoku.no) and the separate public clues.
For 9×9 grids the equivalence holds in both directions. The list rules
determine the columns and boxes uniquely, with cells in row-major order
within each box.
`checkMatrix_iff` also covers arbitrary lists of rows. The Lean rules
model the signature by hand. The proof assumes the indicated constructor
set and does not verify the LF parser or extract these rules from the file.

[Perm9.lean](formal/Perm9.lean) connects all 27 rows, columns and boxes
to acceptance of `decide` by the quantitative object checker.
[BoardText.lean](formal/BoardText.lean) proves when the checker produces
the displayed certificate text. [Integration tests](tests/record.py)
compare all 54 comparisons and their order against the source, check the
clues and replay emitted proofs. The theorem assumes the decoded inputs
and leaves parsing and elaboration of the printed LF term to No.

## Kernel compatibility

Recheck LF certificates accepted by builds before
[ac3b4b3](https://github.com/ekmett/no/commit/ac3b4b34efd78de7c07aaa72f93fa23700158699).
Those builds allowed large elimination through `unpack` and `cases`.
That can invalidate the logical claim even if an earlier verifier accepted
the certificate. [Regression tests](tests/replay.py) check the boundary
in the verifier as well as in ordinary typechecking.

### Wire formats

The arithmetic, inhabitation and ordered-search plans start with
`NO-NAT-1`, `NO-TERM-1` and `NO-SEARCH-1`. The legacy column evaluator
uses `NO-COLUMNS-1`. Regenerate previous plans **and their proofs** from
the original source. The header is part of the public transcript, so
editing a header alone cannot migrate a proof. Source-level LF
certificates use the same [layout](LF.md#layout) as the source. Convert
both files to that syntax before replaying older text certificates.

## Replaying a synthesis result

```sh
no --proof examples/transpose.no > transpose.proof
no-check --verify-proof transpose.proof examples/transpose.no
```

The [standalone checker](src/verify.rs) shares the LF parser, elaboration
and kernel with `no` and excludes proof search, the solver and prover.
`no --verify-proof` invokes the same replay code.
Supply the original source and imports independently of the certificate.
To replay explicit terms without repeating proof elaboration, use
[`no-check --compile-proof`](LF.md#replaying-compiled-lf-evidence).

The verifier reads the original file, builds a fresh signature, and consumes
one assignment for each generated definition. It checks the supplied
right-hand side in place of searching. The proof cannot introduce a new
assumption or change the requested type. The same commands work with
`examples/hypothetical.no`, `examples/refute.no`,
`examples/contra.no`, `examples/sudoku.no` and
`examples/vector-sudoku.no`.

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
Replay supports constructor and list patterns, literals, variables and
[computed arithmetic arguments](RELATIONS.md#checking-computed-arguments).
For a calculation with variables, a scoped `%inputs` record supplies
those operands immediately after its `%check`. Both text and explicit
graph replay recompute every result from the original source. A single
proof cannot establish `%query all`.

## Three choices for a synthesis goal

Use `--proof` for replay of a full LF result, including transpose.
For a signature of atomic types and simple linear or unrestricted arrows,
there are also two STARK statements. Both use the same optional proof
executable. Run from the repository root.

```sh
set -o pipefail
cargo build --locked --release --bin no
cargo build --locked --release --manifest-path proof/Cargo.toml --features comparison
c=target/release/no
prover=proof/target/release/no-proof
goal=examples/apply.no
```

### Inhabitation

```sh
"$c" --term-air "$goal" > term.air
"$c" --proof --bits 1 "$goal" > witness
"$c" --term-witness witness "$goal" | "$prover" prove-term term.air term.stark
"$prover" verify-term term.air term.stark
```

The `witness` assignment can come from a different procedure or a person.
The public compiler reads only the signature and goal. The verifier should
generate its own `term.air` from those inputs. The STARK establishes existence
of a term. It does not bind a specific surface spelling or even a specific
winner. A separate check of a particular term uses `--verify-proof`.

The [exchange caller](LF.md#addressing-synthesis-choices) has two
short forms that pass LF replay. The postfix reader needs all three
leading lambdas. With [weight `y=3`](RELATIONS.md#weighted-choices-and-restarts),
select the two fully expanded callers explicitly.

```sh
s=examples/exchange.no
"$c" --term-air "$s" > exchange.air
for bits in 110 1111; do
  "$c" --proof --bits "$bits" --weight y=3 "$s" > "$bits.proof"
  "$c" --verify-proof "$bits.proof" "$s"
  "$c" --term-witness "$bits.proof" "$s" |
    "$prover" prove-term exchange.air "$bits.stark"
  "$prover" verify-term exchange.air "$bits.stark"
done
```

For this source and these weights, `110` gives `f y x` and `1111` gives
`f x y`. Both proofs use the same public statement. The verifier needs
neither the weights nor the address. A claim about the search order
requires a separate relation.

To check the exposed witness directly with Lean, run these commands
from the checkout. The [theorem](formal/Postfix.lean) is about the
decoded instructions. Checking a Winterfell proof is separate.

```sh
(cd formal && lake build no-lean)
d=$(mktemp -d)
"$c" --term-air examples/swap.no > "$d/swap.air"
"$c" --proof examples/swap.no > "$d/swap.proof"
"$c" --term-witness "$d/swap.proof" examples/swap.no > "$d/swap.ops"
formal/.lake/build/bin/no-lean "$d/swap.air" "$d/swap.ops"
"$c" --core swap examples/swap.no > "$d/swap.core"
formal/.lake/build/bin/no-lean --link-term "$d/swap.core" "$d/swap.air" "$d/swap.ops"
```

The last command [links the exact disclosed term](formal/TermLink.lean)
to its postfix instructions. The checker restores the leading lambdas,
aligns atomic sorts by name, and compares the term with the explicit
graph. It requires a closed goal with no external object assumptions.
The [test](tests/core.py) uses two legal inhabitants of the same exchange
type. Both instruction streams check independently. Swapping their
graphs fails the link.

The STARK alone asserts the existence of an inhabitant. The graph
comparison requires the instruction stream. It does not identify the
term inside an independently supplied proof.

[The stack checker](proof/src/comparison/search/term.rs) opens the outer binders and
checks a postfix body with a fixed stack depth of 12. It tracks the type of
each entry and whether it depends on linear variables. An unrestricted
argument must have no linear dependencies. The final stack contains one
entry at the goal type with all linear inputs accounted for.

For arrow-only signatures each linear variable is pushed exactly once.
An [additive signature](examples/additive.no) also admits `pair`, `fst`
and `snd`. Here `x => <f x, g x>` pushes `x` once on each side. The AIR
tracks one membership bit per linear input per stack slot. Application
requires disjoint sets and takes their union. Pairing requires equal sets
and keeps that set. Either projection preserves the set. Two branches that
consume different variables fail even if their usage counts agree.
[The resource equivalence](formal/Footprint.lean) and [stack simulation](formal/Stack.lean)
explain why these rules suffice to reconstruct a quantitative derivation
from the decoded steps. For the additive layout, [the selector lemma](formal/Selector.lean)
and [field transition proof](formal/StackSignals.lean) recover those steps
from the Boolean opcode constraints, typed 12-slot updates and resource
bits. They assume a validated public signature and an injective embedding
of the small counts and type IDs. The theorem covers the modeled field
equations. Relating the actual Winterfell trace and serialized proof to
those equations is a separate step.

In the arrow-only case, the [counter simulation](formal/Compact.lean)
recovers disjoint masks from total push counts. Each distinct live
subterm contributes its own pushes, so a repeated linear variable
cannot disappear through later applications. [Counters.lean](formal/Counters.lean)
applies that result to the physical transition model under the additional
premise that counts through 65,535 are represented injectively.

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
"$c" --synth-trace "$goal" | "$prover" prove-search search.air search.stark
"$prover" verify-search search.air search.stark > winner
"$c" --verify-proof winner "$goal"
```

[The short-search AIR](proof/src/comparison/search.rs) checks the enumeration used
by the first synthesis pass. It orders locals from innermost out, followed
by declared objects in source order. It tries atoms, one argument and two
arguments in order. One-hot selectors determine each candidate's rank.
The rank starts at zero and advances by one on rejection. Acceptance holds
the rank fixed through padding. The public winning rank selects the term
printed after verification. The type transition table and the linear
usage constraints determine whether a candidate succeeds.

This is a proof about the specified enumeration, not a CPU instruction
trace of the No executable. It supports up to 4,095 candidates examined.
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
taskset -c 2 cargo test --release --locked --manifest-path proof/Cargo.toml --features comparison scaling -- --ignored --nocapture
```

## Is the synthesized term unique?

```sh
no --unique-term examples/apply.no > apply.tree
no --verify-unique-term apply.tree examples/apply.no
no --unique-term examples/exchange.no
```

For a closed formula built only from fresh atomic sorts and linear arrows,
[the term checker](src/linear.rs) counts β-normal, η-long inhabitants up
to renaming, stopping at two. It requires a single synthesis goal and
at most 256 atomic occurrences. The signature must be free of object
constants. Direct imports may supply only fresh atomic sorts, even if
the module is used exclusively through qualified names. Built-in
numbers, Church units, transparent definitions, dependent goals and
unrestricted functions fall outside the fragment.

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
[exchange](examples/exchange.no), both `f x y` and `f y x` work.
The two syntactic terms could agree for some interpretations of `f`.
This is not a proof of inequality under an arbitrary behavioral quotient.
The [independent tests](tests/linear.py) count by partitioning the
context among premises instead. A search budget error is inconclusive.

## Positive uniqueness and constructive rivals

[The LF example](examples/unique.no) separates existence from
`Only x`, which maps any valid `y` to `not (Apart x y)`. A second
solution together with distinguishing evidence constructs a first-class
refutation using two `counter` introductions. Interpreting agreement as
equality requires that apartness be tight, or a separate conversion proof.
This concerns solutions modulo the chosen equality. Different derivation
trees can yield the same solution.

[The Sudoku checker](src/unique.rs) uses that distinction at the level
of filled cells. It is a separate native checker for 9×9 exact cover.
The LF example specifies the idea, and the Sudoku evidence has its own
format. To generate and replay a certificate for the example puzzle, run

```sh
cargo build --release --locked --bin no
d=$(mktemp -d)
target/release/no --unique examples/sudoku.clues > "$d/unique.cert"
target/release/no --verify-unique "$d/unique.cert" examples/sudoku.clues
```

An exact-cover slot names a cell, row-digit, column-digit or box-digit.
A `force` command cites a slot with one remaining candidate. Every
completion has to choose that candidate. A `closed` command cites a slot
with none. A `split` requires one child proof for each remaining candidate
in canonical order. A `done` leaf contributes one complete grid. A `rival`
certificate instead gives two valid completions and a distinguishing cell.
Conflicting givens are rejected as invalid input. Exhausting the generation
budget yields no certificate.

The supplied 17 clues admit a proof using only forced steps. For other
puzzles an explicit tree can be exponential in the problem size.
[The replay tests](tests/unique.py) also cover splits, inconsistent clues
and pairs of distinct solutions.

## Parallel replay and narrow arithmetic proofs

```sh
c=target/release/no
r=proof/target/release/no-replay
d=proof/target/release/no-proof
s=examples/pythagoras.no
"$c" --air 256 "$s" > triangle.air
"$c" --air-witness 256 "$s" > triangle.values
NO_JOBS=4 "$r" triangle.air triangle.values
# Optional comparison with --features comparison
NO_JOBS=4 "$d" prove-tiles triangle.air triangle.tiles < triangle.values
"$d" verify-tiles triangle.air triangle.tiles
```

The [record runner](proof/src/record.rs) takes a public plan and one
`$values` line per revision. Each line is a complete proposed assignment
in wire order. An addition or multiplication can check its operands and
its recorded result without waiting for another gate. Every operation
must pass before a revision can supply reusable results. A gate can
reuse its previous exact check when every wire it observed agrees.
The comparison uses canonical integer limbs, including recorded outputs.

A BLAKE3 digest binds the public plan and the bounded integer values for
the test sampler. SHAKE256 deterministically generates candidates after
that digest. The first passing Proth certificate selects a 254-bit prime.
The [runtime field](proof/src/field.rs) uses four-limb Montgomery
arithmetic. The runner projects every wire and rechecks addition,
multiplication and equality. An FFT round trip checks a diagnostic vector
of wire values padded with zeros. Its reported first coefficient is
cross-checked by [direct interpolation](tests/late.py). This diagnostic
has no privacy role and is separate from the actual STARK traces.
The [column-link diagnostic](BACKEND.md#testing-the-link-between-commitments)
also checks the same data by multilinear folding and a Horner fingerprint. Order and disequality are checked on the exact inputs. This
command reads the whole record. It supplies a functional reference for
the [late-field experiment](BACKEND.md#late-choice-of-characteristic).

### Proving successive assignments

`let mut prover = plan.prover()?` compiles the [shared tape](proof/src/tape.rs)
once. Each call to `prover.prove(pin, nonce, layout, input)?` takes a
complete full or compact opening for that plan. For every history of
successes and failures the acceptance decision, statement and proof bytes
must agree with a fresh call to
`plan.record(input)?.prove_with_layout(pin, nonce, layout, Producer::Tape { stats: false })?`.

The [session](proof/src/tape/revisions.rs) keeps one successful exact
assignment. A wire index addresses contiguous, fixed-width limb slices.
The first compact opening can supply inputs in declaration order and
produce the remaining words in gate order. Later proposals have their
own indices. A proposal allocates its index only on the first numerical
change. Each lookup reads a public literal, a replacement value or the
previously checked value of that original wire.

Both private banks store one `u16` per base-65536 digit. The decimal
reader and bounded arithmetic reduce each digit modulo 65536 and
reject an overflowing word before it can enter either bank. Narrowing
an accepted result and widening its digits therefore recovers the
original word. Each private word takes exactly `bits / 8` initialized
limb bytes. A single 32-digit local buffer holds the narrowed word
during comparison and staging. Public literals and the ordinary tape
retain their existing `u64` cells. Exact checks, byte emission and
projection read the original slices directly, including gates with
one operand of each width.

A byte-identical token at the same wire can reuse its checked limbs.
Changed tokens must parse and fit. For example, replacing `09` by `9`
in a full opening changes the cached spelling on success while leaving
all arithmetic reads unchanged. Compact inputs still require canonical
spelling. The parser imports up to 14 decimal digits per block. A carry
below the block base `B` and a 16-bit limb give an accumulator at most
`65536*B−1`, which fits in 64 bits. Carry beyond the declared width
rejects the word. For a successful revision, [the fresh parse
count](formal/RevisionParsed.lean) is the number of supplied declarations
whose spellings changed. Omitted compact destinations consume no tokens.
[Ordered intake](formal/RevisionIntake.lean) records earlier decimal
reads even when a later field is missing, extra or malformed. These
reads leave the last successful parse count and assignment intact.
The sparse proposal appends changed numbers immediately and queues
spelling-only edits in input order. The [staging law](formal/RevisionChronology.lean)
recovers the consecutive numeric slots and the ordered retained
destinations. Each original wire occurs at most once, even in the
proposal preceding a rejection.

A warm proposal can keep a prefix of whole words in its first
allocation and append further words to a second. The [slot
law](formal/RevisionPressure.lean) shows that each read, including
a publication copy, retrieves the same contiguous word as a flat
array. Both allocations expire with the proposal. Only the first
successful assignment can transfer a whole limb vector to the session.

Every gate observes all its operands, including a supplied destination.
Only a compact opening can omit a fresh definition. If an operand
changed, recompute the omitted result and check for overflow. An equal
result leaves subsequent reads of that result valid. The [fused
walk](formal/RevisionFused.lean) checks ordinary gates and reconstructs
omitted results in gate order. Its failure trace ends at the first
failed check or overflow. For an accepted revision,
[`Session.reuse`](formal/RevisionReuse.lean) recovers the skip decisions
in order and their exact count from the prior and published words.
A cold call skips nothing. Repeated gates count separately.

Each call hashes every original wire in declaration order, including
unused inputs. The revision reader fills an 8 KiB stack buffer with
whole little-endian words. A six-byte word, for example, fits 1,365
times with two bytes left. Only the initialized word prefix goes to
the existing byte stream. No padding separates batches. The buffer
leaves scope before either field sweep.

After that commitment matches, both AD tape sweeps
[read the checked words](formal/RevisionTape.lean) directly. The prover
selects the field, builds the rows and derives fresh weights and
openings for this proof. Only a successful proof publishes replacement
limbs and takes ownership of changed token spellings. A new spelling
of the same byte length reuses the retained slice, preserving the exact
input bytes. A [length change](formal/RevisionPressure.lean) replaces
the slice. A failed proposal leaves the entire predecessor available
for retry. Changing layout or nonce is permitted. Changing the plan
requires a new session.

The [arena comparison](proof/src/tape/revision_tests.rs) alternates
16-bit and 512-bit plans with different initial slot orders. It checks
the source of each declaration against [Lean reconstruction](formal/RevisionArenaCases.lean)
and compares forward reads, slot values and reverse observations with
a fresh packed input in both layouts. An equal recomputed word keeps its
last supplied spelling. Failed proposals must preserve the original
slots, limbs, spellings and counters, even after the forward sweep.
[Physical publication](formal/RevisionPublish.lean) preserves the
retained slot map and writes exactly one complete limb block for each
changed word. Spelling-only updates follow these copies without touching
the limbs. The comparison observes the actual copy ranges in both
arrays and checks the copied blocks against the original and final words.
[Successive trials](formal/RevisionHistory.lean) read the resulting
arrays and the next proposal at independent [bounded addresses](formal/RevisionOffsets.lean).
These reads yield the same declaration bytes and tape sweeps as a fresh
reconstruction from the next record.

The [tests](proof/tests/revisions.rs) compare statements and proofs
against Horner and exercise rejected revisions. The [measurements](PERFORMANCE.md#successive-assignments)
separate retained bytes, additional peak heap and complete proof time.

### Checking changes across products

For two revisions, let `Δx = x₁ − x₀`. A product changes by
`Δ(xy) = y₀ Δx + x₁ Δy`. Using the new value of `x` in the second
term includes the change in both factors. A square therefore contributes
`(x₀ + x₁) Δx` even though both reads name the same wire.

The [audit](proof/src/field/link/delta.rs) checks each revision normally.
It then uses the **new** prime and evaluation point `z` for both records.
It starts with weight `zⁱ` at wire `i` and propagates weights backward through
first-use definitions, including products of two variables. The resulting
weighted change at the inputs must equal the difference of the two direct
Horner evaluations.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml
d=$(mktemp -d)
printf '%s\n' 'NO-NAT-1 16' v v v v 'mul 0 1 2' 'mul 2 2 3' > "$d/plan"
printf '%s\n' '$values 2 3 6 36' '$values 5 7 35 1225' > "$d/revisions"
proof/target/release/no-replay --audit-delta "$d/plan" "$d/revisions"
```

The second line reports two changed inputs and two product steps.
`delta_direct_reads` and `delta_pullback_reads` count projections of
changed old values, including repeated reads. Both methods still
inspect the record. The audit adds work and produces no proof file.
[DeltaTape.lean](formal/DeltaTape.lean) proves the identity for arbitrary
weights. It also explains why the prover keeps nonlinear rows. On four
roots of unity, `X³ · X³` agrees with `X²`, but away from those roots the
quotient `(X⁶ − X²)/(X⁴ − 1)` is `X²`. Agreement at rows alone would
lose that contribution.

For arbitrary columns `X` and `Y` of degree below `n`, let `P` interpolate
their pointwise products on the trace roots. [ProductCut.lean](formal/ProductCut.lean)
proves the following decomposition for `n ≥ 2`.

```
XY = P + (T^n − 1) D
A (X + Y − Z) + M (P − Z) = (T^n − 1) R
```

The first identity holds for any two columns. The second uses valid
trace rows with add selector `A` and multiply selector `M`. Both `D`
and `R` have degree at most `n−2`. The full quotient is `R + M D`.
The correction matters even for two rows. For the addition `3 + (−2) = 1`
at `T = 1` and the multiplication `1 · (−4) = −4` at `T = −1`, the
interpolants over the rationals give `D = 1`, `R = 3/2` and
`M = (1−T)/2`. At `T = 2` the full quotient is 1.

At two revisions the product rule above computes the change in `XY`.
To recover the change in the opening of `P`, subtract
`(T^n − 1) (D₁ − D₀)` at that same point. This calculation keeps
the existing nonlinear rows and introduces no new committed column.

### Producing a proof from two checked records

The library operation `current.prove_from(pin, nonce, layout, previous)`
uses the [two-endpoint sweep](proof/src/tape/changes.rs) for the column
openings. Both assignments undergo exact checking under the same plan.
Only the current assignment and nonce determine the integer commitment.
The prover builds the current trace, keeping every fresh witness product
in its original row. The verifier needs only the current opening.

For a product `z = x y`, the change is `y₀ Δx + x₁ Δy`. Use this identity
to open the current product in one reverse sweep. Let `a = y₀` and
`b = x₁`, setting either coefficient to zero if its corresponding input
did not change. In the current field,

```
c  = z₀ − a x₀ − b y₀
z₁ = c  + a x₁ + b y₁
```

After accumulating a row's own weight and contributions from later uses,
transfer the total product weight `w` to `x` and `y` with scales `a` and `b`.
Add `w c` to the opening. When both operands refer to the same wire, both
transfers reach that wire. An unchanged product stays an ordinary tape
input. Its operands can still change and have their own column weights.
The two public selectors receive their usual weights once.

The forward pass scans the old and new compact product slots. Until
the last different integer product it reconstructs old affine values in
the current tape's live slots using a separate scratch buffer. A shared
sum that agrees again can zero a slope. Only products whose field values
differ need coefficients. For example, the squares of `1` and `q−1`
are different integers with equal projections. That equality applies
only to this opening in this field. The prover releases the previous
integer buffer before extending the trace.

[DeltaSweep.lean](formal/DeltaSweep.lean) proves that opening the previous
columns and adding the weighted changes gives all five current residual
openings. The theorem assumes two accepted assignments, the current
field encoding and a common root domain and outside point.

[FusedSweep.lean](formal/FusedSweep.lean) proves that one reverse pass
returns the direct weighted current column in either layout. The same
timeline consumes weights at every ring row in expanded mode and only
at retained rows in residual mode. [SlotSweep.lean](formal/SlotSweep.lean)
proves the result for checked physical slot assignments and connects the
residual result to the two-pass theorem above.

[ChangeCount.lean](formal/ChangeCount.lean) proves that the compact
suffix in declaration order counts exactly the integer changes seen in
gate order. [SparseSweep.checked](formal/SparseSweep.lean) starts from
two accepted compact replays. It derives every old scratch write, the
earliest stopping point and the ordered list of product corrections.
One log suffices for all five columns in both layouts. The reverse
cursor exhausts that log, returns every slot to zero and gives the direct
weighted column.

[CurrentSweep.lean](formal/CurrentSweep.lean) supplies the current
values used by this proof from the second compact buffer. It projects
each boundary input at its first ring use and computes an affine result
after loading both operands. The same forward traversal exposes the
current row to the sparse update and to column extraction. The current
pass continues after the previous-value prefix ends. The proof assumes
the field encoding and checked slot assignments. [FieldAllocation.lean](formal/FieldAllocation.lean)
provides the latter for a decoded plan.

```sh
cargo test --release --locked --manifest-path proof/Cargo.toml --test nonlinear
cargo test --release --locked --manifest-path proof/Cargo.toml --lib transport_opens
cargo test --release --locked --manifest-path proof/Cargo.toml --lib --features bench transport_cost -- --ignored --nocapture
```

The [integration test](proof/tests/nonlinear.rs) checks proof bytes against
ordinary replay and Horner evaluation under both layouts. The second
test opens the four-root product above. In `prove_from` statistics,
`delta_products` counts products with changed projections and
`delta_bytes` measures the heap capacity retained for their coefficients
after the forward pass. It excludes the transient previous inputs and
scratch. `forward_elements` includes the second buffer if used.

The [benchmark](proof/bench/transport.rs) uses 512 groups, each with
a shared sum `s = x + y`, a product `p = s y`, its square, an addition
and a repeated product check. The current pair is always `(7,9)`. The
table reports milliseconds for building the current trace and opening
it at 3 from checked compact inputs. Each entry is the median of three
runs of 15 samples in rotating order on Linux CPU 18, i9-12900K,
Rust 1.91.0, release. The baseline at `c820290` uses two reverse sweeps.

| Previous pair | Two sweeps, residual | Fused, residual | Fused, expanded | Stored products |
| --- | ---: | ---: | ---: | ---: |
| Same throughout | 2.059 | 0.891 | 1.394 | 0 |
| First pair `(2,3)` | 2.060 | 0.896 | 1.439 | 2 |
| Last pair `(2,3)` | 2.065 | 0.936 | 1.479 | 2 |
| All `(8,8)`, same sum | 2.098 | 1.304 | 1.830 | 1,024 |
| All `(0,12)`, same product | 2.078 | 0.954 | 1.361 | 0 |
| All `(2,3)` | 2.099 | 1.416 | 1.927 | 1,024 |

Ordinary tape replay took 0.989 ms residual and 1.428 ms expanded.
With one edited pair the extra storage retained until opening fell
from 335,872 to 416 bytes. Changing every product retained 106,496 bytes.
During the forward pass these coefficients coexist with 262,144 bytes
of prior inputs, so dense changes can increase peak storage. The full
proof comparison on 16 groups still includes checking and proving.
For one first-pair edit, residual proof time was 5.677 ms with two
sweeps and 5.663 ms fused, close to ordinary replay at 5.641 ms.
Changing the previous assignment left all proof bytes unchanged.

### Checking saved product corrections

[CorrectionCheck.lean](formal/CorrectionCheck.lean) checks coefficients
during the current forward pass. The assignment must already pass exact
validation. Read saved lines in increasing gate order, matching each
one to a fresh nonlinear product. Check `z = offset + a*x + b*y` in
the current field, in the current operand order. For a square only
`a+b` matters. Reversing the operands calls for swapping the slopes
unless the slopes or the two projected values already agree.

An empty list is valid. Skipping a changed product simply leaves the
current product word in the ordinary opening calculation. A bad
equation, a repeated or out-of-order gate, or a gate without an
eligible product rejects the whole list. Successful validation lets
the reverse pass consume the stack for all five columns in either
layout. It says nothing about the identity of the earlier assignment.
Each statement still needs its own acceptance and pin checks.

A separate [repair scan](formal/CorrectionRepair.lean) handles partial
validity. It checks adjacent keys before pruning any equations. A
repeated key with identical coefficients is a duplicate, a repeated
key with different coefficients is a conflict, and a decreasing pair
is out of order. A key outside the current fresh product schedule also
fails. No failure releases a partial result.

For valid keys the scan preserves order and records the stale lines.
Every usable subsequence of the original list is a subsequence of what
it keeps. In the [test](proof/bench/transport.rs), changing the middle
sum invalidates a product correction while its square still checks.
Comparing every sublist on smaller tapes tests the same rule against
full assignments independently of slot reuse.

The [opt-in experiment](proof/bench/transport.rs) uses the same 512
groups and a preallocated row buffer. Times below are extra microseconds
over the ordinary forward pass, with entries in expanded / residual
order. Each is the median of three runs of 15 paired differences with
rotating execution order on Linux CPU 18, i9-12900K, Rust 1.91.0 release.
The preexisting checked words, input cloning and reverse comparisons
are outside the timed region.

| Edit | Lines checked | Nonzero slopes | Check (µs) | Regenerate (µs) |
| --- | ---: | ---: | ---: | ---: |
| First group | 2 | 4 | 0.8 / 1.2 | 12.3 / 15.2 |
| Last group | 2 | 4 | −0.5 / 1.4 | 65.0 / 62.6 |
| All, same sums | 1,024 | 1,536 | 53.1 / 59.5 | 312.1 / 316.7 |
| All, both operands changed | 1,024 | 2,048 | 72.9 / 73.3 | 321.6 / 302.3 |

The two-line differences are near timing noise. Regeneration can need
the old affine values up through the final changed cut. Checking uses
only the current values and at most two multiplications per line. The
dense check still adds work over ordinary replay and holds 106,496
bytes of lines. This experiment leaves production caching disabled.

```sh
cargo test --release --locked --manifest-path proof/Cargo.toml --lib --features bench \
  tape::transport::
cargo test --release --locked --manifest-path proof/Cargo.toml --lib --features bench \
  tape::transport::correction_cost -- --exact --ignored --nocapture
```

### Commit, project and verify one revision

After building `no` and the default proof crate, use a new directory for
each run. The complete example is also in [demo.sh](demo.sh).

```sh
d=$(mktemp -d)
replay=proof/target/release/no-replay
target/release/no --air 256 examples/pythagoras.no > "$d/plan"
target/release/no --air-witness 256 examples/pythagoras.no > "$d/record"
"$replay" --bounds "$d/plan" 1
root=$("$replay" --commit "$d/plan" "$d/record" "$d/nonce")
"$replay" --verify-exact "$root" "$d/plan" "$d/record" "$d/nonce"
"$replay" --trace "$d/plan" "$d/record" "$d/nonce" > "$d/column"
"$replay" --verify-link "$root" "$d/plan" "$d/record" "$d/nonce" "$d/column"
```

Keep the root from the commitment step. In a protocol the verifier
must pin it independently of the column. The [opening code](proof/src/opening.rs)
accepts one revision. It parses the supplied words, draws a fresh
32-byte nonce and hashes
`No/integer-opening/v1`, the BLAKE3 plan digest, nonce and all fixed-width
little-endian integers in wire order using BLAKE3. Encoding one wire
for the hash uses at most 64 bytes of scratch. Only after the opening
passes its checks does the command create the nonce file exclusively.
[Lean](formal/Encoding.lean) proves uniqueness of this encoding
for a fixed plan. The deterministic
multi-revision diagnostic uses a separate domain. Repeating a commitment
with a fresh nonce spends another trial.

`--verify-exact` checks one public assignment against the independently
pinned root and the supplied arithmetic plan. It accepts `$values` or
`$boundary` and checks every gate over the original integers. Both forms
disclose the full assignment. No field selection, trace or FRI proof is
needed. Checking the source LF judgment requires a separate source link.
The library entry point is `plan.opening(input)?.verify_exact(root, &nonce)?`.

For a [supported natural query](formal/README.md#checking-a-source-relation),
recover the answer from that same pinned opening and replay it against
the source. The LF certificate alone carries no commitment.

```sh
cargo build --release --locked --bin no-check
proof/lean/build.sh
proof/lean/.lake/build/bin/no-lean-projection --verify-exact-relation \
  "$root" examples/pythagoras.no "$d/plan" "$d/record" "$d/nonce" > "$d/answer.proof" &&
  target/release/no-check --verify-proof "$d/answer.proof" examples/pythagoras.no
```

To reuse public arithmetic across openings, choose supplied variables by
their original wire IDs. For example, with the query in
[pythagoras.no](examples/pythagoras.no) changed to `%query triple _ _ _`,
wire 2 is the hypotenuse.

```rust
let disclosure = plan.disclosure(&[2])?;
let public = disclosure.check(&["25"])?;
public.verify_exact(root, &nonce, input)?;
```

`check` evaluates only the public gates. The final call accepts exactly
when ordinary pinned verification succeeds and the selected inputs agree.
It compares every public word, including the computed square 625, during
hashing. Full openings then need only the remaining gates. Compact openings
still check every gate. For either pair of legs (7, 24) or (15, 20),
[the reverse tape](proof/src/tape/disclosure.rs) can fold the hypotenuse
and its square into the public offsets, leaving four of six retained words
in `residual_coefficients` requests. The four trace rows and proof size
are unchanged. Both opening forms still reveal all words.

`--trace` derives the prime and emits `NO-TRACE-1`, the root, modulus and
wire count, followed by one 64-digit lowercase hexadecimal residue per
line. The verifier recomputes the exact encoding, checks the entire
column byte for byte, checks both integer and projected gates and runs
the fingerprint diagnostic. This verifies every wire including constants.
It does not authenticate a separate STARK trace. Verification discloses
the nonce and all wire values. The root alone makes no assertion that
the gates hold.

`--bounds` reads only the public plan. The optional positive root budget
defaults to one. For this example it reports `B=512` and at most two bad
primes. See [the argument and its assumptions](SOUNDNESS.md) before
interpreting this projection-only term.

### Forward widths of exact expressions

`--magnitudes PLAN` reports a conservative exponent `bits` for each wire
in declaration order. It assumes each supplied input fits the header,
each first-use definition is evaluated exactly and each earlier literal
comparison holds. With those premises the natural is below `2^bits`.
This diagnostic cannot replace `--bounds`, which must also cover false
assignments.

```sh
printf '%s\n' 'NO-NAT-1 512' v v v v v 'k 256' v \
  'mul 0 1 2' 'mul 2 2 3' 'lt 2 5' 'mul 2 2 4' \
  'le 0 5' 'add 0 2 6' > "$d/widths"
"$replay" --magnitudes "$d/widths"
```

Two 512-bit inputs can require 1,024 bits for their product at wire 2.
For example, `(2^512 − 1)^2` has exactly that width. The affine tape
retains this product as a `ProductCut`. That alone gives no tighter
range, so its square at wire 3 gets 2,048 bits. Gate 2 (counting from
zero) checks the product against 256 with a strict inequality.
The report adds `limit_bits=8 limit_gate=2` to wire 2 and gives the
later square at wire 4 just 16 bits. The inclusive check on input 0
gives 9 bits, so the sum at wire 6 gets 10.

The [forward pass](proof/src/tape/magnitude.rs) tracks exponents without
constructing the integers. It fails if an exponent exceeds `u32`.
Replay still rejects any word exceeding the declared width, including
an omitted product. A large estimate alone never rejects a record.

### Compact integer openings

An opening can transmit just the inputs needed to reconstruct the integers.
Continue the preceding example to verify the same column against the
same pinned root using a shorter list of integers.

```sh
"$replay" --boundary "$d/plan" "$d/record" > "$d/boundary"
"$replay" --verify-link "$root" "$d/plan" "$d/boundary" "$d/nonce" "$d/column"
wc -c "$d/record" "$d/boundary"
```

`--boundary PLAN RECORD` takes one full `$values` line and checks every
gate and word bound. The public plan determines which values to send.
Scan the gates in order, counting comparisons as uses. Omit a variable
exactly when its first occurrence is the destination of an addition or
multiplication and it is distinct from both operands. Send every other
variable, including unused slots, in declaration order. Constants come
from the plan.

For example, if `x` and `y` first occur in `x * x = y`, the assignment
`$values 7 49` becomes `$boundary 7`. The decoder recomputes 49 and
rejects overflow. The square still gets a committed multiplication row.
If a comparison reads `y` before the multiplication, both values must
be sent and the multiplication checks the claimed result.

**Compatibility.** Earlier compact files supplied fresh products of two
witness values. For those plans the old line now has extra fields and
is rejected. Regenerate it with `--boundary` from the original full record.
The full format, commitment, statement and proof bytes are unchanged.

The line begins with `$boundary` followed by one ASCII space and one
unsigned decimal numeral per supplied variable. Zero is `0`. Other
numerals have no leading zeroes. With no supplied variables the line
is just `$boundary`. A single final LF is optional. Both readers reject
CRLF, repeated spaces, tabs and invalid UTF-8 in a compact record.
For a full `$values` opening, use single spaces and LF for portability.
Rust also accepts CRLF and separates full-record fields on Unicode
whitespace. Lean expects the canonical separators.

`--commit`, `--trace`, `--verify-link`, `--prove-fri`,
`--prove-fri-reference` and `--verify-projection` accept either line.
For a compact input the reader reconstructs every omitted word,
rejects overflow and checks every remaining constraint exactly. For a
full input, `--commit` permits in-range assignments with false equations
so the diagnostics can test their rejection.

For a valid record, [reconstruction](formal/BoundaryText.lean) recovers
every original word. With the same plan bytes and nonce, both encodings
therefore give identical integer commitments and fields. Within either
[trace layout](#standalone-fri-openings) they also give identical statements
and proof bytes. Measure the two **record files** separately. The header alone
can make the compact file larger when few slots are omitted. Verification
still processes the full plan and discloses the whole assignment.

The [compact reader](proof/src/tape/boundary.rs) keeps a reconstructed
word until both its last read and its turn in the commitment's declaration
order. It can then recycle the slot. The same boundary supports fresh
nonces by replaying the definitions for each digest. For a fresh compact
input, the CLI combines the initial validation and hashing walks. The
default prover also appends the reconstructed nonlinear products to the
supplied words during that walk, each group in declaration order. [BoundaryPlan.lean](formal/BoundaryPlan.lean)
proves that this buffer provides the original affine inputs and keeps every
nonlinear equation in order. The compact verifier replays exact operands
again in gate order. Explicit wire-column
commands and the Horner control still materialize the full assignment.

### Comparing narrow STARKs

The [tile compiler](proof/src/comparison/natural/tiles.rs) partitions the same plan in gate
order. A tile has at most 64 gates. For `n` sixteen-bit limbs, its conservative
column limit is `max(96, 8*n - 2)`. At the largest supported width of 512
bits this is 254 columns, enough for a three-word gate and its carries.
A shared variable becomes one canonical public integer in the bundle.
Every use of that variable in every touching tile is replaced by the
same public constant. Identical values at different addresses remain
distinct variables. Each child statement includes the digest of the
original plan and the interval of gates it covers.

The verifier derives the partition and ordering from its own public plan.
It reads one value per crossing wire, reconstructs every child statement,
checks every proof and rejects missing or trailing data. For an accepting
bundle the local assignments agree on their overlaps, so their union
satisfies every gate of the plan. [No.glue](formal/Replay.lean) proves this
implication assuming coverage, local validity and agreement.
The [negative controls](tests/tiles.py)
include splicing individual valid proofs from two different assignments.
The bundle publishes its links, which can include the entire witness.
Verification and proof size grow with the number of tiles. This prototype
uses Winterfell's fixed field. It does not authenticate a late projection.

`NO_JOBS` sets a worker cap from 1 through 64. A worker can handle several
tiles. The default is the smaller of available parallelism and eight.
Scheduling is independent of proof order and the verified statement.

### Padding experiment

```sh
"$r" --audit-padding 0 triangle.air triangle.values
"$r" --audit-padding 4 triangle.air triangle.values
```

The [padding diagnostic](proof/src/field/padding.rs) uses the expanded
layout, with one row per addition, multiplication or equality.
Each has three data cells and two
public selectors. The host checks order and disequality separately. If
there are `m` ring gates and `k` requested random rows, it chooses
`n = nextPowerOfTwo(max(2, m + k))`. Each random row receives independent
field samples from the operating system. The remaining alignment rows
contain zeroes. Both selectors vanish on all inactive rows.

For interpolants X, Y, Z, A and M, the arithmetic residual is
`A (X + Y - Z) + M (X Y - Z)`. A fourfold coset extension suffices to
check the degree of its quotient by `T^n - 1` directly. The degree bound
is `2n - 3`. Tests reject a bad active row or activating an invalid dummy
row. Reserving one random row for eight real rows increases the domain
from eight to sixteen. Repeating a fixed reservation gives the same
integer digest and projection field, with fresh random rows.

The [fold audit](proof/src/field/fold.rs) hashes the extended rows into a
binary Merkle tree. It binds the integer digest, field, shift, degree
bound and trace root. Each quotient layer is committed before drawing
its folding challenge. For opposite coset points it computes

```
next(x²) = (f(x) + f(-x))/2 + beta * (f(x) - f(-x))/(2x).
```

A separate path folds the interpolated coefficients with the corresponding
shift correction. Every evaluation must match after every fold, and the last
layer must be constant. This checks the [FRI folding identity](https://aszepieniec.github.io/stark-anatomy/fri.html)
using all points. [No.fold_pair](formal/Mask.lean) proves the two-point
formula over a field where two is invertible. The full audit serves as
a reference for the sampled component below.

[PaddingMask.lean](formal/PaddingMask.lean) models a limited observation
of this layout. For fixed public challenges and off-domain points, one
independent random row per distinct point suffices to simulate the
ordered five-column evaluations with zero active data. The theorem uses
the full product of uniform field choices. It preserves repeated reads
and leaves the public selectors unchanged.

[AdaptiveMask.lean](formal/AdaptiveMask.lean) also allows a bounded
sequence of points chosen from the earlier evaluations. A new point
requires a remaining reserved row. A repeated point costs none. The
observer sees no other function of the coins. Given public weights,
the same two observed rows at distinct points determine the quotient
and blended composition at the later one, using the earlier row as
the opening. No unobserved evaluations enter this calculation.

The command remains a full-data algebra test. The simulator excludes the
integer record, digest, public cut values, commitments, authentication
paths and further FRI layers. It proves no privacy property of the public
proof. The diagnostic row count is a test input.

The [internal residual audit](proof/src/field/padding/masked.rs) exercises
[MaskedWire](formal/MaskedWire.lean) and [MaskedMix](formal/MaskedMix.lean)
on disclosed records. Run it with

```sh
cargo test --release --locked --manifest-path proof/Cargo.toml --lib field::padding::masked
```

Before selecting the field the audit hashes a separate test tag, reserve
count, block length and the complete [byte frame](formal/PublicMatrix.lean).
The original header binds the plan digest and nonce. The body interleaves
declarations and reserve blocks with an independent odd lane. The audit
reduces the reserve bytes in the selected field and samples the polynomial
mask separately. This test digest has no role in the public proof format.

The [retained variant](proof/src/field/padding/masked/retained.rs)
checks the triangle and its compiled ring under a separate test tag.
Before selecting the field, it binds both plan digests, the nonce,
dimensions, retained widths and wire IDs, and residual gate IDs.
The body starts with the packed little-endian words and 64-byte coins
for the X, Y and Z reserves. Fresh odd-lane coins follow in retained
wire order for every positive width, even when the word is zero, then
in reserve order for every reserve position.
For the compiled triangle with 1,025 reserved rows, 3,075 reserve coins
and 3,083 odd-lane coins take 394,112 bytes alongside 10 retained bytes.
The rectangular view fills other positions with public zeroes after
field selection. The original audit retains its dense lanes as a
separate arithmetic control. The terminal oracle reads the disclosed
view and provides no authentication or privacy guarantee.

The [Goldilocks agreement proof](proof/src/field/gold/agreement.rs)
used by [`no-gold`](#experimental-assignment-proofs-with-no-gold)
commits to eight bit columns before prime selection. These encode the
retained payload and, in `padded` mode, three 64-byte reserve keys.
The late proof determines three requests. The prover then commits to
the carry and running-sum columns and any early composition mask before
drawing the early weights. The verifier checks sampled rows at both
signs and their rotations against the FRI values.

In `padded` mode each row of five [Merkle trees](proof/src/field/merkle.rs)
gets a fresh 32-byte salt. The first tree holds the input bits. Two late
trees hold the trace and the auxiliary table combining the mask with the
rotated columns. The last two trees hold the early helpers and early mask.
The public nonce, stage and role distinguish the trees. Each opened row
carries its salt once, even for repeated queries. FRI layer trees keep
their existing encoding.

The [quartic packet audit](proof/src/field/padding/masked/retained/prefix/rounds.rs)
uses one logical position per retained bit and one per projected coin.
After field selection it samples four fresh field coefficients per round
and hashes the entire tape with its shape and the table digest before
batching the three replies. Each mask polynomial sums to zero at the two
Boolean endpoints. [RoundMask](formal/RoundMask.lean) propagates the
earlier evaluations into the constant coefficient. Replay checks the
matrix scalar and the sum of mask evaluations on the same path against
the disclosed bytes and tape.

[RoundTransfer](formal/RoundTransfer.lean) requires a binding matrix
opening, one fixed mask tape behind all accepted openings, ordered
messages and fresh draws. [JointRounds](formal/JointRounds.lean) compares
the joint distribution of a prior view, the matrix scalar, the masked
chunks and the mask scalar on a fixed path. The prior view must leave
the last supported lane unused and its interpolation weight must be
nonzero. The selected-field comparison also assumes the stated joint
sampling law and independent uniform round masks. The observation
excludes commitments and opening evidence. The audit discloses both
inputs and makes no hiding claim for the hash transcript.

The reverse tape accumulates the reserved rows first. Its three sums
plus the public biases and selectors must agree with independent Horner
evaluation of the same padded trace. The audit binds the trace and a
fresh degree-below-`2n` mask before drawing the outside point and the
sixteen weights. It reweights the native quotient, runs the existing
FRI layer prover and verifier, and authenticates separate trace and mask
batches at the same sampled pairs. A direct evaluation checks each
mixed value. The public proof format and verifier remain unchanged.

An authenticated link would have to bind the integer record and reserve
before the challenge and verify each **combined** reply against them.
Releasing the private byte sum or its reserve correction separately
undoes the masking. Opening both the mask and mixed value reveals their
difference at every sampled point. A privacy argument must cover those
points, all other openings and the joint transcript, including the
integer commitment. The audit makes no hiding claim.

### Standalone FRI openings

Continue from [the integer commitment example](#commit-project-and-verify-one-revision).
The prover writes a new binary proof and prints one public statement.

```sh
public=$("$replay" --prove-fri "$root" "$d/plan" "$d/record" "$d/nonce" "$d/quotient.fri")
"$replay" --verify-fri "$root" "$public" "$d/quotient.fri"
"$replay" --verify-projection "$root" "$d/plan" "$d/record" "$d/nonce" "$public" "$d/quotient.fri"
```

Pin the integer root and the complete public statement independently.
The default **residual layout** skips just the affine subset of the
definitions that [compact integer replay](#compact-integer-openings)
reconstructs. These are fresh sums and products with a public literal.
For instance, in `x + x = y` followed by `y = 6`, a fresh `y` can be
replayed. The equality to 6 remains a row. An earlier read of `y`, even
in a comparison, prevents its omission. Repeated equations keep their
positions relative to other retained equations. Products of two witness
values always have rows.

Use `--expanded` on either prover for a control with every ring equation.

| Layout | Public statement |
| --- | --- |
| Residual (default) | `NO-FRI-5:active:size:512:table:initial` |
| Expanded | `NO-FRI-4:size:512:table:initial` |

Here `active` counts committed ring rows before padding.
Set `n = nextPowerOfTwo(max(2, active))` and `size = 4n`. A plan must
have at least one ring gate. If all are fresh affine definitions, the residual layout
has zero active rows and two zero rows. The integer checks then carry
the entire arithmetic claim.

In the expanded layout, `table` is the Merkle root of the five-column
extension. In the residual layout, it is the BLAKE3 hash of the ASCII
tag `No/trace/residual/v1`, the 32-byte integer root, the active count as
a little-endian unsigned 64-bit integer and the raw 32-byte Merkle root,
in that order. This binds the chosen layout and count before the outside
challenge. Both statements include the composition root `initial`.
[Verification](proof/src/field/fri.rs) re-derives the characteristic from the
root and the coset shift from the field and length. `--verify-fri` receives only the
statement, integer root and proof. It reads no witness, plan or full
evaluation table. [Regression tests](tests/late.py) remove the prover
inputs before verification.

There are `4n` points for `n` trace rows. By default `--prove-fri` runs
the [shared AD tape](#affine-tape-experiment) forward to produce the rows.
Commit the five extended trace columns together. Draw an outside point
`u` excluding zero, the trace roots and the extension coset. Run the tape
backward to evaluate each interpolated column at `u`. The reference prover
uses Horner evaluation of the stored coefficients. Absorb the five values
`v_j` before drawing fifteen mixing challenges and constructing one
[composition column](proof/src/field/composition.rs).

```
D = A (x + y − z) + M (x y − z)
Q(X) = D(X) / (X^n − 1)
C(X) = Q(X) + Σ [(a_j + b_j X^n) T_j(X) + c_j (T_j(X) − v_j)/(X − u)]
```

The sum ranges over the three data columns and two selectors. All
evaluations lie on a coset disjoint from the trace subgroup. There are
only four distinct values of `X^n − 1`. The [outside-point code](proof/src/field/deep.rs)
uses a batch inversion for the other denominators. The verifier authenticates the five
cells for each sampled first-layer position and recomputes C there.
[Tests](proof/src/field/composition.rs) require rejection even when an unrelated
low-degree column and the table both have valid Merkle openings.

The sampled degree bound for C is
strictly below `2n`, with a power-of-two length at every fold. The
optional full coefficient audit additionally checks the tighter `2n−3` degree
limit. [The product decomposition](#checking-changes-across-products)
gives this bound because `M` has degree at most `n−1`.
[The Lean proof](formal/ProductCut.lean) derives both bounds and
[the field test](proof/src/field/composition.rs) checks the coefficients
after interpolation on the actual coset.
[The algebraic account](SOUNDNESS.md) explains both bounds.

Each layer root precedes its challenge. After the final constant the
transcript supplies 512 draws with replacement. Each draw follows a pair
of opposite points and checks that the folded value appears at the right
position in the next layer. [Batch Merkle openings](proof/src/field/merkle.rs)
share siblings, deduplicate positions and fix opening order from the
queries. Proof bytes contain five evaluations, intermediate roots, the terminal scalar and
the queried layer cells and siblings, followed by the five-column openings. The verifier rejects extra bytes.
Tiny domains may reveal every row.

[Lean](formal/Fri.lean) proves degree halving for every challenge and
a one-round bound on close folds, counting disagreement on opposite
pairs. [The many-round argument](SOUNDNESS.md#many-round-bound-for-inputs-far-from-the-code)
bounds acceptance for initial words that are far in this metric.
[The Merkle model](formal/Merkle.lean) verifies pruning and
disclosed-row agreement under local binding.

The prover keeps the original evaluation rows and caches digests starting
at groups of four rows. A missing sibling below the cut is rebuilt using
the original row indices. The final four-value FRI layer keeps just the
root. The two-value terminal contributes its constant separately.
The [batch model](formal/MerkleBatch.lean) proves the same
root and ordered opening bytes as retaining every level, given the same
rows, requests and encoders. The model consumes the sibling digests
exactly and leaves the following batch untouched. It treats the digest
functions abstractly and leaves Rust byte parsing separate.

[Composition.lean](formal/Composition.lean) proves exact degree properties
of the batching step. In particular, if both a column and its shift by
`X^n` fit below degree `2n` on at least `3n` distinct nonzero points, the
column fits below degree `n`.

### Checking the link to the plan

Choose the check according to the claim you need.

- `--verify-fri` checks the **FRI transcript only**. The supplied root
  selects the field and enters the transcript. The verifier authenticates
  the sampled cells and checks composition identities, folds and the
  terminal value. It has no plan or integer opening. Even the reported
  residual row count comes from the public statement.
- `--verify-projection` checks the **linked projection**. It also matches
  the plan, nonce and expanded assignment to the pinned root, checks side
  comparisons and omitted definitions exactly, and derives the projected
  rows from the plan. It matches the residual count when present and
  compares all five outside evaluations with those rows.
- `no-replay PLAN RECORD` performs **exact replay** of one or more full
  assignments. It checks the integer gates and their ring reductions
  without a prior commitment, nonce or FRI proof.

For an independent check of the same proof bytes, build
[`no-lean-projection`](proof/lean/README.md) and pass it the same
`--verify-projection` arguments. Lean derives the challenges and checks
the linked projection. The two executables share the pinned BLAKE3
and SHAKE256 implementations.

The library exposes the same choices through `verify_fri(..., None)`,
`verify_fri(..., Some((record, nonce)))` and `plan.replay(records, None)`,
respectively. A successful transcript check alone establishes no integer
equation. For example, a residual statement with zero active rows leaves
all the arithmetic to the integer checks.

The verifier interpolates five columns without an FFT. Each active row
contributes its Lagrange weight times its five entries. Padding contributes
zero. The full-record path adds weights at repeated addresses before
evaluating the three data columns against the projected wire vector.
The two selectors contribute public sums. With a
[compact record](#compact-integer-openings), the verifier instead projects
each exact row as it becomes available and accumulates all five sums
directly, computing weights in bounded batches. It uses neither the
prover's field replay nor its reverse pass. [Wiring.lean](formal/Wiring.lean)
proves the corresponding transposition identity. Both paths do linear work
in the number of wires and gates at fixed word width. The full path samples
the remaining ring checks. Compact decoding checks every integer gate.

[The Lean opening proof](formal/Opening.lean) covers this interpolation
formula and an exact agreement bound for the outside test. The sampled
path remains experimental. [The combined theorem](SOUNDNESS.md#composing-the-counts)
bounds passing paths under explicit assumptions on the field, commitments
and challenge order. A succinct integer opening and a concrete
Fiat–Shamir reduction remain open. The protocol makes no
claimed security level or privacy guarantee.

### Checking a fresh opening

`plan.opening(input)?` parses all supplied words and checks their widths.
It returns an [unvalidated opening](proof/src/opening/fresh.rs). Consume
it with `commitment`, `record_and_commitment`, `verify_exact`, `prove` or
`verify_projection`. For compact input, commitment and tape proving
check each gate and hash the declaration sequence in one walk. The
prover checks the root before choosing the field. The full and Horner
paths keep their existing checks.

Use `opening.record_and_commitment(&nonce)?` when the caller also needs
the decoded record, as in the [revision example](proof/examples/revision_cost.rs).
The returned pair contains the record and its root. The compact path
checks all omitted words and gates while hashing. A full record has only
passed the spelling and width checks at this point. Proving or verifying
still checks its gates.

For verification the caller must independently pin the integer root and
public statement. Both orders accept the same inputs as the existing
`verify_fri` call with a matching record and nonce.

- `VerificationOrder::DigestFirst` is the CLI order. On a compact input
  it checks every gate while hashing. Only after matching the root does
  it choose the field and replay definitions to project the active rows.
- `VerificationOrder::PinnedStream` is a library option for a complete
  immutable input. It derives the field and outside point from the
  supplied pin and statement before matching the digest. Each successful
  gate makes its active row available before scratch reuse. A field slot
  tagged with the same wire supplies its previous projection. Otherwise
  the verifier projects the exact word and replaces the slot.

The second order can spend time on field work before rejecting a wrong
nonce. The provisional sums cannot select any integer checks. A failed
gate, even after the last emitted declaration, or a digest mismatch
discards the entire observation before comparing openings or checking
sampled paths. Both orders release compact storage before checking FRI.
Neither skips any integer in the commitment. See the [timings and
rejection costs](PERFORMANCE.md#fresh-opening-costs).

[ForwardSweep.lean](formal/ForwardSweep.lean) proves that the tagged
slots project each active address once under checked schedules.
`barrier` requires complete exact replay and a successful pin comparison.
`streamed_opening` identifies the five sums with interpolation given
the field encoding, roots, padding and outside point. The digest and pin
test are parameters. This theorem does not verify the hash or derive
the concrete transcript. The [tests](proof/tests/fresh.rs) compare both
orders, full and compact records, stale nonces and late failures.

### Preparing a verifier for repeated checks

For several proof checks against one pinned opening, a library caller can
prepare the integer link once. The [prepared verifier](proof/src/opening/prepared.rs)
owns its row references and field values. Only the local checks can construct
it. For any statement of the selected layout the acceptance law is

```text
plan.prepare_projection(root, nonce, layout, input)?.verify(statement, proof)
    accepts iff
verify_fri(root, statement, proof, Some((plan.record(input)?, nonce))) accepts
```

Both paths hash every bounded word, including unused inputs. Both check
the same exact obligations for the selected input format. During compact
validation the verifier emits each available declaration prefix before any
of its completed words can be overwritten. For each distinct wire used
by active rows it copies the same little-endian block that enters the
hash. After matching the pinned root it selects the field and reduces
each saved block once. The prepared object keeps the projected
values and five slot numbers per active row. Two reserved slots supply
literal zero and one.

[ExactSweep.lean](formal/ExactSweep.lean) checks the integer scratch
schedule for compact inputs. It records the last writer at each address
and checks ownership on every gate read and declaration-order emission.
This catches reuse while a late comparison or a blocked emission still
needs the old word. Given a checked schedule, `replay_iff` proves that
live replay returns precisely the vector obtained by full reconstruction
and exact checking. An error after some words have been emitted invalidates
the entire observation.

[ExactPeak.lean](formal/ExactPeak.lean) certifies minimum scratch for the
same gate and declaration order. A reconstructed word occupies a slot
from its defining gate through both its last read and its emission into
the commitment. The overlap witness names a gate and distinct words
that must coexist there. Supplied words and literals have durable storage
and cannot contribute to this lower bound. A matching scratch assignment
has minimum size and gives the same replay result as every other checked
assignment, including rejection.

[ExactCursor.lean](formal/ExactCursor.lean) relates the two ways of
scheduling publication. The allocator advances one gate and releases
all declarations now available. The visitor works through declarations
in order and advances just far enough to supply the next word. Both
cross the first gate before publishing a leading durable word. Each
generated word waits for its own definition and every earlier
declaration. With no scratch slots, the visitor can publish all words
after the first gate.

Validation runs through all remaining gates even after emitting the final word.
A visit to an immutable checked boundary skips residual tests and stops
at that word. For any requested output prefix, `visit_prefix` proves that
skipping those tests preserves scratch ownership and returns the same
prefix. `visit_all` specializes this to the complete assignment. These
laws require a successful initial replay.

For each retained wire, `position` gives its slot as two plus the number
of retained predecessors. This supplies the address and literal
hypotheses of [Wiring.prepared](formal/Wiring.lean). `ExactSweep.prepared`
recovers the ordered rows, including repeated uses and both selectors.
[PreparedProjection.lean](formal/PreparedProjection.lean) recovers each
retained word from its original byte offset in the pinned message.
`active_address` identifies the same block at its packed offset, and
`storage` relates its size to the emitted 16-bit digits held in 64-bit cells.
Distinct wires have distinct addresses even when their projections
agree. `bytes_fold` starts at the compact file and computes both slot
allocations. For any row consumer chosen after preparation, the
retained rows give the same result as a fresh checked sweep. In either layout,
`openings` identifies all five column values for every later outside
point. In residual mode they also agree with the [three replies](BACKEND.md#three-requests-on-the-integer-opening)
when those replies are correct for this message.

For full records the verifier checks comparisons and any omitted affine
definitions exactly. Active equations still need verification. For
compact records the last integer gate must pass even if it follows
every active row. The model takes the plan digest, pin test and field
operations as parameters. It does not prove
the hash, transcript or Rust implementation correct.

Changing the plan bytes, opening, nonce, root or layout requires fresh
preparation. Every call to `verify` checks the statement, recomputes
interpolation at its own outside point and checks composition, paths and
proof length again. [Differential tests](proof/tests/prepared.rs) change
the table commitment between calls and check rejection before the path
checks. They also rewire a multiplication by zero. The integer words,
layout and row counts stay fixed while the retained addresses change.
The original prepared object still accepts its own proof and rejects
the new one. Preparation reads the entire public opening. [Reusing its
result](PERFORMANCE.md#repeated-projection-checks) still costs linear work
in the active rows and gives neither a succinct opening nor privacy.

## Comparisons as ring equations

The [Lean compiler](formal/Compare.lean) turns a bounded natural plan
into a plan containing only addition, multiplication and equality.
It keeps every original wire in order. [Comparison lowering](formal/CompareBasis.lean)
collects the order requirements on each pair of wire addresses.
The compiler emits each pair's equations and auxiliary values at its
first use in the public plan. The auxiliary values enter the integer
commitment before the transcript selects a prime.

For example, `x ≤ y` together with `y ≠ x` requires exactly `x < y`.
Weak orders in both directions require `x = y`. Adding disequality
to those orders leaves contradictory constraints, so no assignment
can pass. Repeated additions, multiplications and original equality
checks keep their order and multiplicity.

If only `add`, `mul` and `eq` remain, the compiled plan uses exactly the
original slots. This includes `le` in both directions and `le` on the
same wire when they reduce to equality. Any surviving `le`, `lt` or
`ne` keeps the shared constants `k 0` and `k 1` before the auxiliary
values.

| Source | Equations | Auxiliary values |
| --- | --- | ---: |
| `x ≤ y` | `x + s = y` | 1 |
| `x < y` | `x + d = y`, `1 + r = d` | 2 |
| `x ≠ y` | `x + s = h`, `y + t = h`, `s*t = 0`, `s + t = d`, `1 + r = d` | 5 |

All variables are bounded naturals. For disequality the zero product
forces the common endpoint `h` to be the maximum, and the final
successor forces a positive difference. Even when one operand is zero
and the other is the largest word, no auxiliary needs another bit.

The same plan compares signed inputs of a common width. For example,
in 16 bits store `−3` as 32765 and `5` as 32773. Strict comparison
uses 8 and 7 as the two unsigned auxiliary values. Disequality uses
0 and 8 in opposite orders depending on the order of the inputs. Their
sum is the absolute distance. [Signed.lean](formal/Signed.lean) proves
this interpretation of an existing comparison plan. The application
must specify the signed interpretation of the inputs. The plan format
does not distinguish it from an unsigned claim, and the ordinary
addition and multiplication gates still operate on natural numbers.

```sh
(cd formal && lake build no-lean)
cargo build --locked --release
cargo build --locked --release --manifest-path proof/Cargo.toml
d=$(mktemp -d)
c=target/release/no
k=formal/.lake/build/bin/no-lean
r=proof/target/release/no-replay
p=examples/pythagoras.no
"$c" --air 256 "$p" > "$d/plan"
echo '$values 7 24 25' > "$d/triangle"
"$k" --relation-values "$p" "$d/plan" "$d/triangle" > "$d/record"
"$k" --ring-plan "$d/plan" > "$d/ring"
"$k" --ring-values "$d/plan" "$d/record" > "$d/full"
"$r" --boundary "$d/ring" "$d/full" > "$d/boundary"
wc -c "$d/full" "$d/boundary"
sed '/^%query/,$d' "$p" > "$d/answer.no"
echo 'result : triple 7 24 25 = decide' >> "$d/answer.no"
"$c" --core result "$d/answer.no" > "$d/answer.core"
root=$("$r" --commit "$d/ring" "$d/full" "$d/nonce")
public=$("$r" --prove-fri --stats "$root" "$d/ring" "$d/boundary" "$d/nonce" "$d/proof")
"$k" --link-ring "$d/answer.core" "$p" "$d/plan" "$d/ring" "$d/boundary"
"$r" --verify-projection "$root" "$d/ring" "$d/boundary" "$d/nonce" "$public" "$d/proof"
```

After comparison lowering, the triangle has 12 private words and 11 ring
gates. The compact opening supplies six words. Integer replay reconstructs
the other six, including both witness squares. The field tape retains the
six supplied words and the two squares. Omitting the four affine definitions
leaves seven active rows in a domain of eight.

Both verification commands use only the boundary as their record input. Use the same
verifier-generated plan bytes for the commitment and verification.
`--link-ring` independently reconstructs the ring assignment in Lean,
checks the supplied plan against the canonical expansion by decoded
equality, and links the original LF judgment to that assignment.
The file limits of 4,096 wires, 16,384 operations and
256 KiB apply after expansion. The record command accepts one assignment.
Recompute the projection bound on the new plan.

### Updating proofs after comparison lowering

First check whether the original plan changed. For [class refinements](formal/README.md#class-functions-on-finite-data),
balancing a sum of four or more edge indicators changes `--spine-plan`
and can change intermediate words. Regenerate the plan, assignment and proof
from the same LF source and graph.

For an unchanged original plan, keep its exact bytes and `$values`
assignment. If `--ring-plan` previously appended `k 0` and `k 1` without
any auxiliary values, regenerate that ring plan for `--link-ring`.
The source digest and `--ring-values` output stay the same. The compiled
plan drops those two literal slots, changing its digest.

- **Gold proofs.** Update `no-gold` and `no-lean-projection` together.
  Regenerate plain proofs, including whole batches, and padded proofs
  for affected plans. The [transcript](proof/src/field/gold/layout.rs)
  binds both digests. This also applies to LF proofs such as
  [exchange](examples/exchange.no). Reuse the source and graph with
  `--prove-gold-spine`.
- **Explicit projections.** `no-replay` checks the exact plan supplied.
  Existing commitments and proofs still apply to those same bytes.
  If you switch to the new ring plan, create a new commitment and proof.

Plans with surviving comparisons keep their previous lowering.

### Retained integer payloads

For the [triangle with local definitions](tests/fixtures/triangle-locals.no),
pass the plan text from `no --air 256 tests/fixtures/triangle-locals.no`
to this `no-proof` example. The `$values` line supplies the full source
assignment for legs 7 and 24.

```rust
use no_proof::{Plan, RetainedWidths::Derived};

fn triangle(plan_text: &str) -> Result<Vec<u16>, String> {
    let plan = Plan::parse(plan_text)?;
    let values = "$values 7 24 625 49 576 625";
    assert_eq!(plan.retained(Derived)?.pack(values)?.len(), 6);

    let ring = plan.compile_ring()?;
    let payload = ring.pack(values)?;
    assert_eq!(payload.len(), 10);
    ring.retained()?.reconstruct(&payload)
}
```

The six source bytes store the legs (one byte each) and their squares
(two bytes each). The ten ring bytes store the same squares and six
one-byte comparison witnesses. The [compiler](proof/src/ring.rs)
transfers the source bounds through comparison lowering.
[CompareWidths.lean](formal/CompareWidths.lean) proves they fit every
satisfying compiled assignment. On this example, sizing the ring alone
with `ring.plan().retained(Derived)?` also takes ten bytes. Each leg
plus a nonnegative slack equals 24, so the sum bounds both operands.

The [width pass](proof/src/tape/magnitude/honest.rs) tracks an upper bit
width and known positivity for each wire. Equality transfers both facts.
A sum bounds each summand. A product bounds a factor when the other
factor is positive. For example, `mul x y k` with literal `k = 256`
requires two bytes per unconstrained factor, since either could be 256.
With `k = 0`, either factor could occupy the full record width.
Comparisons can supply missing facts later in the plan. Each improvement
revisits the gates using that wire until no gate can improve any bound.

These [facts](formal/HonestWidths.lean) size satisfying assignments.
For an arbitrary payload the verifier starts again from the rounded
byte capacities. The [first-failure bound](formal/FirstFailure.lean)
still uses only the exact prefix to bound the first false equation.

The verifier derives the [recipe](proof/src/tape/retained.rs) from its
own source plan. `ring.pack` checks the source assignment and its extension.
`reconstruct` checks the exact length, restores literals, recomputes affine
outputs that fit for every payload of those widths and checks every
remaining equation over the integers. It returns all wires as little-endian
16-bit limbs.

These sizes count only the headerless payload. It discloses the assignment.
Checking it against a pinned commitment requires a separate verification
step. The proof and opening formats are unchanged.

### Experimental assignment proofs with no-gold

Can a verifier check that the [triangle plan](tests/fixtures/triangle-locals.no)
has a solution without receiving a values file? The experimental
[`no-gold` verifier](proof/src/gold.rs) takes the exact public plan, a
mode chosen by the verifier and the proof. Its claim is that **some
bounded assignment satisfies the plan**. Either pair of legs, (7, 24)
or (15, 20), suffices. The Lean reader can also check the link to the
source query. To check a particular answer, use a
[separately pinned opening](#commit-project-and-verify-one-revision).

**Use public data.** Both modes can disclose witness information.
From the repository root, try the unmasked `plain` mode.

```sh
cargo build --release --locked --bin no
cargo build --release --locked --manifest-path proof/Cargo.toml \
  --features experimental-gold --bin no-gold
d=$(mktemp -d)
src=tests/fixtures/triangle-locals.no
gold=proof/target/release/no-gold
target/release/no --air 256 "$src" > "$d/plan"
target/release/no --air-witness 256 "$src" > "$d/values"
"$gold" prove plain "$d/plan" "$d/values" "$d/proof"
"$gold" verify plain "$d/plan" "$d/proof"
```

Check the same file with the [independent Lean reader](proof/lean/README.md#experimental-goldilocks-proofs).
Use the original plan bytes, including whitespace. In both modes the
prover stores each random 32-byte public nonce in the proof file.

```sh
proof/lean/build.sh
proof/lean/.lake/build/bin/no-lean-projection --verify-gold plain "$d/plan" "$d/proof"
```

For the [transparent natural fragment](formal/README.md#checking-a-source-relation),
add the source to check that some bounded assignment satisfies the query.
This uses the same proof. No values file or claimed answer is needed.

```sh
proof/lean/.lake/build/bin/no-lean-projection --verify-gold-relation plain "$src" "$d/plan" "$d/proof"
```

Both producers check a full `$values` record (up to 1 MiB) and require
a new output path. To try the other direction, produce a padded proof
in Lean and verify it in Rust.

```sh
proof/lean/.lake/build/bin/no-lean-projection --prove-gold padded "$d/plan" "$d/values" "$d/padded"
"$gold" verify padded "$d/plan" "$d/padded"
```

For each padded attempt Rust and Lean derive the same
[byte limit](formal/GoldPaddedStream.lean) from the plan after any
digit expansion. The [Rust writer](proof/src/field/entropy.rs) reads
fresh OS randomness in chunks of at most 1,024 words. Rejected field
candidates count toward the limit. If the next chunk would exceed it,
issuance stops before reading any part of that chunk. Neither producer
automatically retries the attempt.

The [padded layout](proof/src/field/gold/layout.rs) uses random spare
rows and polynomial masks. Lean compares adaptive
observations of [one padded proof or refusal](SOUNDNESS.md#padded-proof-observations)
with a witness-free model under finite ideal laws. The
[Lean streaming writer](formal/GoldWriterPrivacy.lean) has a bound for
one attempt with an independent uniform finite byte stream. It includes
refusal and byte exhaustion. The observer model excludes timing, the
number of bytes consumed and the unused suffix.

The [batch theorem](formal/BatchRelease.lean) uses fresh typed ideal
draws for a fixed list of checked assignments on one plan. All attempts
share the same ideal oracle. A [separate bound](formal/BatchPolicyBound.lean)
also permits stopping, interleaving oracle reads and privately choosing
the next checked assignment from public history. For that interaction,
[GoldWriterBatch.adaptive](formal/GoldWriterBatch.lean) uses an independent
uniform finite byte tape per writer attempt. With an attempt cap of `r`,
writer scan exhaustion adds at most `3r/2^256` to the event bound.
Comparison with the [adaptive byte simulator](SOUNDNESS.md#repeated-attempts-on-one-plan)
at scan allowance 256 adds at most `2r/2^256` for its own field scans.
The bound comparing two real policies is unchanged. These finite ideal
results give no concrete zero-knowledge guarantee for either mode
and leave OS randomness outside the model.

See [which plans need new proofs](#updating-proofs-after-comparison-lowering)
when updating the comparison compiler.

**Regenerate v1 and v2 padded proofs.** Rust and Lean accept only
`NO-GOLD-EXPERIMENT-3` for `padded`. Each `plain` packet uses
`NO-GOLD-EXPERIMENT-1`.

**Regenerate plain and padded proofs if width propagation changes the
retained layout.** The [early commitment](proof/src/field/gold/layout.rs)
binds the derived coordinates and widths. Both readers derive one layout
from the plan, with the existing version tags. A smaller layout can also
reduce the number of plain packets or make a plan eligible for padding.

Each [selected-prime challenge](proof/src/field/fold.rs) in a Goldilocks
proof has a fresh budget of 256 draws in Rust and Lean. Both reject on
exhaustion. An older Rust proof that needed a later draw now fails this
check. Successful draws within the budget give the same transcript bytes.

#### How many packets does a proof need?

Both readers derive the [retained divisor cap](proof/src/tape/retained.rs)
`C` from the public plan after comparison lowering. In Rust, use
`plan.compile_ring()?.retained()?.divisor_cap()?`. The plan must fit the
[compiler limits](#comparisons-as-ring-equations). The public layout
allows at most `2^15` late and `2^18` early rows.

| Mode | `C = 0` | `C > 0` |
| --- | --- | --- |
| `plain` | One v1 packet | Exactly `C + 1` length-prefixed v1 packets |
| `padded` | One v3 packet | One v3 packet if [digit expansion](#padded-proofs-for-wide-arithmetic) fits, otherwise refused |

The 256-bit triangle has cap zero. A multiplication with three unrestricted
256-bit wires has cap two, even for small values. Use the same commands
to produce and verify all three plain packets in one file.

```sh
printf '%s\n' 'NO-NAT-1 256' v v v 'mul 0 1 2' > "$d/product"
echo '$values 2 3 6' > "$d/factors"
"$gold" prove plain "$d/product" "$d/factors" "$d/product.proof"
"$gold" verify plain "$d/product" "$d/product.proof"
proof/lean/.lake/build/bin/no-lean-projection --verify-gold plain "$d/product" "$d/product.proof"
```

The [prover](proof/src/field/gold/agreement.rs) builds the input bit tree
once. Each packet repeats both sampled proofs with its own nonce. All
packets must have the same input root and distinct certified primes.
A repeated prime aborts generation.

The [reader](proof/src/field/gold/protocol.rs) limits each packet to
8 MiB. A single packet has no length prefix. In a batch of up to five
packets, each packet has a four-byte little-endian length prefix.
The plan fixes the count. Both readers reject trailing bytes.
See the [single-packet](SOUNDNESS.md#linked-goldilocks-trial) and
[batch](SOUNDNESS.md#plain-proofs-over-several-primes) assumptions.

#### Padded proofs for wide arithmetic

Keep the original plan and full `$values` file. If the original cap is
positive, both [Rust](proof/src/field/gold/admission.rs) and
[Lean](formal/GoldAdmission.lean) derive the same 240-bit plan before
opening a padded proof. The prover splits the checked ring assignment
into 117-bit digits and supplies the intermediate sums and carries.
The verifier needs only the public plan, mode and proof. Both use the
existing late-prime AD tape and a single padded v3 packet.

Here is a product that carries into both higher digits. With
`B = 2^117`, the factors `B − 1` and `B + 2` give `B² + B − 2`.
After building the [Rust and Lean tools](#experimental-assignment-proofs-with-no-gold),
run this from the repository root to produce in Rust and verify in Lean.

```sh
wide=$(mktemp -d)
printf '%s\n' 'NO-NAT-1 256' v v v 'mul 0 1 2' > "$wide/product"
python3 - <<'PY' > "$wide/factors"
b = 1 << 117
print("$values", b - 1, b + 2, (b - 1) * (b + 2))
PY
proof/target/release/no-gold prove padded \
  "$wide/product" "$wide/factors" "$wide/product.gold"
proof/lean/.lake/build/bin/no-lean-projection --verify-gold padded \
  "$wide/product" "$wide/product.gold"
```

Successful verification establishes existence of a satisfying assignment under the
usual [assumptions](SOUNDNESS.md#linked-goldilocks-trial). To make a
specific product part of the claim, fix its value in the public plan.
The [digit equations](formal/README.md#lowering-wide-arithmetic) enforce
the original width, including all high product terms and the final carry.
An overflowing product cannot pass by wrapping to a small result.

**Keep the exact input bytes.** Lowering binds the public plan text,
including the final newline when present. Both plans must fit the
existing admission limits. The digit expansion and its public text can
exceed those limits even when the original plan fits. In that case
padded issuance refuses. Select `plain` explicitly for a plain proof.

For [marked queries](proof/lean/README.md#proving-directly-from-a-marked-query),
the source, original plan and public case determine the residual plan
first. That plan determines admission and packet count. When specialization
leaves no equations, use the direct check. For an LF spine the original
source or module snapshot determines the plan. A supplied graph fixes
the assignment. For [single-file relative plans](LF.md#one-plan-for-both-receipt-proofs),
[dependent bindings and typed query patterns](proof/lean/README.md#open-query-patterns),
[checked class dispatch](proof/lean/README.md#checked-class-dispatch)
and [class-function refinements](proof/lean/README.md#checking-one-function-on-several-inputs),
the writer can also search for an assignment from the source alone.

This extension preserves existing `plain` and zero-cap `padded` proofs
on unchanged plans. Both tools must support the new admission step for
the additional positive-cap cases. The [comparison compiler compatibility
rules](#updating-proofs-after-comparison-lowering) still apply.

### Two witnesses for one displayed answer

The query below adds four private naturals in two expressions. It also
displays `X` directly. The goal `pair 1 2 0` has two solutions in source
order, `X Y J K = 0 1 2 0` and `0 1 0 1`. The plan allocates the product
`K*2` before reading `J`. Using the plan's wire order for `%inputs` would
therefore change the proof.

Use the same build as in the triangle example. Draw one answer and
compile its actual LF evidence. Give that graph directly to the natural
witness producer. The verifier can recover the same certificate from
the graph and compact opening.

```sh
d=$(mktemp -d)
p="$d/pair.no"
c=target/release/no
check=target/release/no-check
k=formal/.lake/build/bin/no-lean
r=proof/target/release/no-replay
cat > "$p" <<'EOF'
pair : nat -> nat -> nat -> type = s t x =>
  lt s 4 & lt t 4 & lt x 4 & not (ne (add s t) 3)
%query pair (X+Y) (J+(K*2)) X
EOF
"$c" --draw-answers --seed 3 --proof "$p" > "$d/claim"
"$check" --compile-proof "$d/claim" "$p" > "$d/graph"
"$c" --air 16 "$p" > "$d/plan"
"$k" --relation-values "$p" "$d/plan" "$d/graph" > "$d/record"
"$k" --ring-plan "$d/plan" > "$d/ring"
"$k" --ring-values "$d/plan" "$d/record" > "$d/full"
"$r" --boundary "$d/ring" "$d/full" > "$d/open"
root=$("$r" --commit "$d/ring" "$d/open" "$d/nonce")
statement=$("$r" --prove-fri "$root" "$d/ring" "$d/open" "$d/nonce" "$d/proof")
"$r" --verify-projection "$root" "$d/ring" "$d/open" "$d/nonce" "$statement" "$d/proof"
"$k" --link-ring "$d/graph" "$p" "$d/plan" "$d/ring" "$d/open" > "$d/recovered"
cmp "$d/claim" "$d/recovered"
"$check" --verify-proof "$d/recovered" "$p"
```

Here `--verify-projection` checks the commitment, opening and sampled
proof. `--link-ring` checks the natural plan and the source, including
the LF declaration, query definitions, public tuple and ordered hidden
inputs. Rust independently checks the recovered certificate against
that query. Keep the same ring bytes and opening across checks.

[The replay test](tests/judgment.py) also reads the other witness at
`--range --bits 00011`. It rejects crossing the two graphs or openings
even though their public tuples coincide. The expanded and residual
layouts have 11 and 7 rows respectively. Both recover the 14-word
integer record from 10 supplied words. These checks establish the
chosen witness. They make no claim about the draw probabilities.

### Signed arithmetic

The [signed example](examples/signed.no) scales `x` about a center by a
natural factor. With center −3 and factor 2, the input −5 gives −7.
Specify the width and source before selecting a witness. The plan is
identical for every valid answer to this query.

```sh
cargo build --release --locked
cargo build --release --locked --manifest-path proof/Cargo.toml
(cd formal && lake build no-lean)
d=$(mktemp -d)
k=formal/.lake/build/bin/no-lean
r=proof/target/release/no-replay
p=examples/signed.no
"$k" --signed-plan 8 "$p" > "$d/ring"
echo '$values -3 -5 2 -7' > "$d/answer"
"$k" --signed-values 8 "$p" "$d/answer" > "$d/full"
"$r" --boundary "$d/ring" "$d/full" > "$d/boundary"
root=$("$r" --commit "$d/ring" "$d/boundary" "$d/nonce")
public=$("$r" --prove-fri --stats "$root" "$d/ring" "$d/boundary" "$d/nonce" "$d/proof")
"$r" --verify-projection "$root" "$d/ring" "$d/boundary" "$d/nonce" "$public" "$d/proof"
"$k" --link-signed 8 "$p" "$d/ring" "$d/boundary" > "$d/claim"
target/release/no-check --verify-proof "$d/claim" "$p"
```

`--signed-values` takes every argument in source order, including constants
and repeats. Its output is an ordinary unsigned ring record. The
[signed compiler](formal/README.md#checking-a-signed-relation) checks every
source value and intermediate at the requested width. In this example,
signed values range from −128 to 127 and natural values from 0 to 127.
The wider 16-bit ring accommodates the compiler's scratch values. Rust's
`--air` continues to accept only the natural fragment.

The verifier supplies the width and source independently. Use the same
ring bytes and opening in both checks. `--link-signed` accepts either
`$values` or `$boundary` and emits `%check decide : (scale -3 -5 2 -7)`.
If the claim requires a particular answer, compare the recovered arguments
with that answer as well. [Tests](tests/signed.py) exercise two valid
answers to one query and reject mismatched openings and overflow.

### Two roots, one plan

With the [signed arithmetic build](#signed-arithmetic), compare an
ordinary proof and a [draw by rank](RELATIONS.md#independent-polynomial-components).
The squares restrict `a` to −1 through 1 and `b` to −2 through 2. Each of the 15
displayed pairs determines its original inputs `X = a−1` and `Y = 1−b`.

```sh
d=$(mktemp -d)
p="$d/p.no"
k=formal/.lake/build/bin/no-lean
r=proof/target/release/no-replay
c=target/release/no-check
cat > "$p" <<'EOF'
p : int -> int -> type = a b =>
  lt (int_mul a a) 2 & lt (int_mul b b) 5
%query p (int_add X 1) (sub 1 Y)
EOF
"$k" --answer-support "$p"
"$k" --signed-plan 8 "$p" > "$d/plan"
target/release/no --proof "$p" > "$d/ordinary"
target/release/no --draw-answers --seed 13 --proof "$p" > "$d/ranked"
for t in ordinary ranked; do
  "$c" --compile-proof "$d/$t" "$p" > "$d/$t.graph"
  "$k" --signed-values 8 "$p" "$d/$t.graph" > "$d/$t.full"
  "$r" --boundary "$d/plan" "$d/$t.full" > "$d/$t.open"
  "$k" --link-signed 8 "$p" "$d/plan" "$d/$t.open" "$d/$t.graph" > "$d/recovered"
  cmp "$d/$t" "$d/recovered"
  "$c" --verify-proof "$d/recovered" "$p"
done
cat "$d/ordinary.full" "$d/ranked.full" > "$d/both"
"$r" --audit-delta "$d/plan" "$d/both"
```

The [graph check](formal/README.md#checking-the-elaborated-signed-definition)
reads `a b` from the applied goal and `X Y` from the input rows. The
builder checks this tuple against the source and signed bounds. Proving that
Rust and Lean agree on every source in the fragment remains open.
The [delta audit](#checking-changes-across-products)
compares the reverse sweep with direct evaluation on the two full
records. It produces no proof file.

Now run [one retained prover](#proving-successive-assignments) on the
full record from ordinary search, the compact ranked witness and the
same compact witness again. Pass one opening per file.

```sh
cargo run --release --locked --manifest-path proof/Cargo.toml --example revision_cost -- \
  "$d/plan" "$d/ordinary.full" "$d/ranked.open" "$d/ranked.open"
```

Each line reports the [session](proof/examples/revision_cost.rs) counters
after its statement and proof bytes match fresh Horner evaluation and
both the transcript and linked projection checks succeed. The first call
reuses no gates. On the repeat, `parsed_words` is zero and `exact_reused` counts
every gate. The field sweeps run on every proof. The counters exclude
the reference and verification work. This example uses a fixed nonce
for local comparison and writes no proof files.

`--answer-support` has no word width. It prints `no_answer` for proven
empty support and fails if it cannot establish or materialize the set.
A single key need not have a unique witness. For instance, both signs
of 2 give the [same displayed square](formal/README.md#checking-a-signed-relation)
but require different `%inputs` and openings.

### Affine tape experiment

Run the [comparison](tests/judgment.py) from the repository root with
Cargo, Lean and Python.

```sh
cargo build --release --locked
cargo build --release --locked --manifest-path proof/Cargo.toml
(cd formal && lake build no-lean)
python3 tests/judgment.py target/release/no proof/target/release/no-replay formal/.lake/build/bin/no-lean target/release/no-check
```

The test compares enumeration with No search for the four shared addresses
in [overlap](examples/overlap.no) and the two triangles with hypotenuse
25 in [Pythagoras](examples/pythagoras.no). Each relation has one 16-bit
plan. For every answer, both Rust checkers replay the LF term and Lean
links the ground judgment to the expanded ring assignment. For each
layout and fixed integer commitment, the AD prover `--prove-fri` and the
Horner control `--prove-fri-reference` must produce identical statements
and proof bytes. After deleting the full record, the test requires both
the Lean link check and Rust projection verification to succeed from the
compact opening. It checks rejection of a proof under the other layout's
statement, mismatched judgments and altered data.

The [shared automatic differentiation tape](proof/src/tape.rs) records
how to replay an addition or multiplication by a public constant when
the destination is fresh. A product of two witness values delimits an
affine region. Its result remains available and its equation must hold.
Let `b` contain the retained values and public constants of the original
assignment `w`. The forward and reverse passes obey two laws.

```
valid(w) ⇔ w = replay(b) ∧ inBounds(w) ∧ residualGatesHold(w)
eval(pullback(a), b) = eval(a, replay(b))
```

The prover checks the full integer assignment, including bounds on
reconstructed wires, before keeping only the tape and its inputs.
The forward pass projects retained inputs into the selected field and
recomputes the omitted values. It emits only the rows of the chosen layout.
[AffineTape.lean](formal/AffineTape.lean) connects this replay to the
integer checks and proves the second law for any affine form `a`.

For a column opening at `z` on the `n` roots of unity,
row `i` has weight `(ωᵢ/n) ∏_{j≠i}(z−ωⱼ)`. The [prover](proof/src/field/deep.rs)
saves one prefix product per active row and folds the zero padding's
factors into the initial suffix. The reverse pass still visits omitted
definitions. It propagates accumulated weights through each such operation
without consuming a row weight. Contributions add at shared wires. At the
earliest ring use of an input, the prover pairs its weight with the
retained value and recycles the slot.

[Streaming.lean](formal/Streaming.lean) and [LiveTape.lean](formal/LiveTape.lean)
connect the scan and reverse sweep to interpolation. The proofs require
distinct roots, a degree-bounded column, correct field operations and a
valid schedule for releasing weights. [BoundaryPlan.lean](formal/BoundaryPlan.lean)
derives the ordered region and public scales from a plan with valid
addresses. [Residual.lean](formal/Residual.lean) accounts for the exact
definitions and the remaining rows in plan order. [ResidualSweep.lean](formal/ResidualSweep.lean)
proves that the reverse pass still opens the shorter column.

[SlotSweep.lean](formal/SlotSweep.lean) checks the field slot assignment
by tracking which wire owns each slot in reverse order. All operands
and the result must fit together before any are released. A shared
operand can appear twice, and an unused slot must contain zero. For
any assignment passing this check, the physical sweep gives the same
opening as the logical one and returns every slot to zero. This covers
ordinary, two-endpoint and fused passes. The fused pass covers both
layouts.

[SlotPeak.lean](formal/SlotPeak.lean) also checks whether the allocation
uses the fewest possible field slots for this row order. A witness names
one ring gate and distinct wires whose lifetimes include that gate, from
first read through last read. These lifetimes can overlap even when the
wires never occur together in a row. Equality reads both operands in the
field. The other comparisons contribute no field reads. The listed wires
must fit simultaneously under any valid coloring.
If their count matches the allocated peak, the witness proves minimality.
An empty field schedule uses zero slots. This bound allows renaming
colors and changing the free list. It assumes fixed wire lifetimes and
says nothing about reordering the gates, recomputing values or allocating
integer scratch.

The [allocator test](proof/src/tape/slot_tests.rs) sends Rust's actual
slot indices, peak, first uses and overlap witness to
[Lean](formal/SlotCases.lean). The [field allocator](formal/FieldAllocation.lean)
uses the same [free list](formal/FreeList.lean) as integer scratch.
Both reserve all new slots before retiring any old ones. Field lifetimes
are determined by arithmetic rows alone. The bridge checks every first
use and slot number as well as the peak. One plan needs four slots even though
each ring gate mentions a single distinct wire. Permuting those colors
preserves the certificate. Deliberately adding a fifth slot still
passes the safety check but loses the minimum claim. The witness is test
data only.

For [integer scratch](#preparing-a-verifier-for-repeated-checks),
[Lean](formal/ExactAllocation.lean) also constructs the allocation.
Its peak equals the largest overlap of generated words, including
gate endpoints and delayed publication. The test compares Rust's slot
vector with the generated one. A square exercises repeated reads,
and two operands retired at the same gate exercise the order of reuse.
The test compares the ordered reads, writes and gate position of every
publication during validation and a later visit. Dropping the output
callback must leave the full sequence of integer checks intact. For both
expanded and residual rows Lean checks the original gate positions,
physical field slots and cache hits and misses in column order. Both
allocators also report each release, even if the slot is never reused.
These observations belong only to the test harness.
[RecordLimbs.lean](formal/RecordLimbs.lean) runs the same schedule with
16-bit digits in 64-bit cells for both reconstructed and checked sums
and products. The comparison gates use inputs whose low and high digits
give opposite orders, plus ties. [RecordBytes.lean](formal/RecordBytes.lean)
parses the bounded decimal tokens and emits little-endian bytes after
replay. The test compares those bytes directly with `Plan::emit_word`
during Rust decoding. At width 512 the bridge accepts
`(2^256−1)(2^256+1) = 2^512−1`. It rejects adding one to that maximum,
and rejects `2^256 × 2^256` even though every retained digit is zero.
The flat replay also overwrites `2^512−1` with `2` in a recycled
slot. Its neighbor is still live, so a conflicting slot assignment fails
validation. A separate record fails at the last comparison after every
word has been emitted.

The test sends the buffer and starting limb of each retained wire to
[RecordInputs.lean](formal/RecordInputs.lean). A square and a product
with zero exercise a difference between gate order and declaration
order. The opening supplies `[3, 0]`. The affine tape holds
`[3, 0, 0, 9]` because the product is declared before the square.
Two declarations of the same literal also need distinct offsets in
their separate buffer. The same bridge rejects a missing or extra
limb and a limb equal to 65,536 before arithmetic runs. Both `0`
and `1` solve the test square, so rejecting `00` and `01` depends
on the compact spelling rule alone.

For two compact records it also sends the current operands and result in read order,
the gate, slot and value of each previous affine write and the index,
slopes and offset of each retained product. Lean compares these sequences
in the selected modulus. Cases include slot reuse, repeated operands,
omitted rows and distinct integer squares with equal projections.

```sh
(cd formal && lake build ForwardSweep CorrectionRepair ExactCursor RecordBytes)
cargo test --locked --release --manifest-path proof/Cargo.toml --lib \
  tape::slot_tests::check_physical_sweeps -- --exact --ignored --nocapture
```

Compare the sizes at three separate layers. Integer transmission depends
on `$values` versus `$boundary`. The number of committed table elements
depends on the selected rows and padding. Proof bytes depend on the
sampled openings and shared Merkle paths. For the two compiled ring plans
the element counts are `5 × 4n`, excluding composition and FRI.

| Example | Active rows, expanded → residual | Padded rows | Committed table elements |
| --- | ---: | ---: | ---: |
| Overlap | 19 → 8 | 32 → 8 | 640 → 160 |
| Pythagoras | 11 → 7 | 16 → 8 | 320 → 160 |

One run gave 28,896 → 7,328 proof bytes for overlap and
14,528 → 7,328 for Pythagoras. These sizes can vary with the transcript.
A fully determined sum went from two rows to one, but still required
two padded rows and 1,888 bytes for either proof.
[The demo](demo.sh) uses the triangle **before** comparison lowering.
It checks order on the host and leaves three ring rows out of five.
For `7² + 24² = 25²`, the six private words in
`$values 7 24 625 49 576 625` become `$boundary 7 24`.
The prover still retains four private tape inputs and commits both
witness squares and the equality.

The [public API test](proof/tests/roundtrip.rs) checks that replacing a
full record with its boundary preserves the root, statement and proof
bytes for the same nonce. The [scaling test](proof/src/opening.rs) fixes
the expanded layout to compare Horner evaluation, the tape and a direct
stream that weights the original rows using the same prefix products.
It checks that live weights stay bounded
as the example chains, fanouts and sequences of fresh inputs grow. It
also exercises scales wider than a field element.

```sh
cargo test --release --locked --manifest-path proof/Cargo.toml --lib tapes_open -- --nocapture
```

Run `--prove-fri --stats` as in the triangle example to print counts on
stderr while keeping the public statement on stdout. Compare
`expanded_rows` with the emitted `ring_rows` and the padded `domain`.
Removing `omitted_rows` saves extension work only when the padded
domain shrinks. The forward pass
uses one field element per live slot (`forward_elements`). The reverse
pass uses three weights per slot (`adjoint_elements`) at a later stage.
Count these separately. Each field element occupies 32 bytes.

| Method | Field elements | Opening buffers |
| --- | --- | --- |
| Horner | `horner_elements` | Five coefficient vectors |
| Dense transpose (modeled) | `lagrange_elements` | Prefixes and three weights per wire |
| Direct stream | `stream_elements` | Prefixes only |
| Live tape | `tape_elements` | Prefixes and three weights per live slot |

These statistics concern memory during the opening. `supplied_slots`
counts private words in the canonical compact file. `tape_slots` also
includes the reconstructed nonlinear cuts. `compact_bytes` measures the
latter buffer. For transmitted bytes use `wc -c` on the actual files. The direct stream retains
the full record in a single buffer
(`flat_full_bytes`). On full input the original nested vectors cost `full_bytes`.
The scaling test runs the stream directly, while the CLI models its
cost. Both the tape and the direct stream store the same prefixes, so compare
`compact_bytes + tape_bytes + 32 × adjoint_elements` with `flat_full_bytes`.
`tape_bytes` includes the recipe and public literals. The tape saves space
here when the omitted limbs pay for the recipe and live weights. Long
chains and wide words can do that. A fresh input per row can cost more
even when few weights are live. These counts exclude setup and compaction
scratch, the shared plan and trace, Merkle trees and FRI buffers. They
measure neither peak process memory nor elapsed time.

Measure exact integer scratch separately. On a compact input,
`full_bytes=0` means there is no dense assignment buffer. During replay
the omitted words need `exact_words × 8 × (plan width / 16)` bytes at
peak, plus `exact_index_bytes` for the slot map. This is in addition to
the supplied words and tape. When there are nonlinear cuts, the prover
also allocates the larger tape input buffer during the commitment walk.
The allocator also uses a temporary last-read array and free list.

In the allocator test, Lean certifies two scratch words for 64 additions
whose outputs are declared in dependency order. Reversing the declarations
of those outputs blocks the first emission until the final addition.
All 64 words must then coexist. Both plans need three field slots.
Changing the free list cannot improve either bound. Reordering declarations
changes the plan and commitment. Compare the same effect on a longer
chain with

```sh
cargo test --release --locked --manifest-path proof/Cargo.toml --lib exact_replay_frontier -- --nocapture
```

### Ordering destinations by definition

The [isolated benchmark](proof/bench/destinations.py) changes the order
in which reconstructed words enter the commitment. It pairs fresh
destinations in gate order with their existing IDs in increasing order,
then rewrites every use. This preserves all gate occurrences, public
literals and supplied addresses. It can release a computed integer
sooner when its only remaining use was a blocked declaration visit.

[DestinationOrder.lean](formal/DestinationOrder.lean) constructs both
directions of the renaming. [Relabel.lean](formal/Relabel.lean) proves
that the same compact words are accepted in both directions and produce
the same expanded and residual arithmetic rows in a common field.
The full record follows the new numbering. A changed plan needs its
own digest, commitment and proof, and may select a different field.
The driver inverts the reordering, recovers the exact original full
record and checks its signed tuple against the original source. It
also tests that the existing linker rejects a changed plan as a
substitute for that source's plan.

[SignedOpening.lean](formal/SignedOpening.lean) derives the candidate
from the signed source and width. A candidate that does not decode to
that exact plan fails the link, including a different legal permutation.
The ordinary `--link-signed` command still requires the source plan.
The [test driver](tests/signed_opening.py) checks `(X − 126)²` with
hidden input `124` or `128`, and a sum with the two inputs reversed.
All four witnesses display `4`. The driver verifies each plan
under its own commitment with full and compact openings, then rejects
crossed graphs, openings and proofs. The Lean link proves agreement of
the decoded opening and source graph. Verifying the proof against the
actual statement file is a separate step.

[OpeningRanks.lean](formal/OpeningRanks.lean) connects this link to
a successful bounded census. At 16 bits both square openings have
the same visible rank. Matching each opening against the eligible rows
selects exactly its own input. At 8 bits only `124` can supply the
answer. An accepted opening alone requires no finite census.

[ProbeOpening.lean](formal/ProbeOpening.lean) constructs the compact
file directly from a successful private probe. The driver suspends
before the first fitting row, resumes and compares its file with
`no-replay --boundary`. Reversing the private order selects the other
input for the same displayed square. The theorem applies when the
ordered statement fits the format. It issues no commitment or proof.

```sh
cargo build --release --locked --bin no-check
cargo build --release --locked --manifest-path proof/Cargo.toml --bin no-replay
(cd formal && lake build ProbeOpening no-lean)
NO_JOBS=1 python3 tests/signed_opening.py
```

The [field allocator](formal/FieldAllocation.lean) preserves each
corresponding wire's first arithmetic read and physical slot.
[SweepRelabel.lean](formal/SweepRelabel.lean) proves that the ordered
list of cache misses changes only by the wire map. With separate valid
pins and a common field, the two forward folds agree. On two accepted
assignments the fused reverse passes also agree on all five weighted
columns, cleared scratch and rejection of the wrong weight count.
The Rust comparison sends both layouts' actual projection logs to Lean.

For the same edit in one field, [SparseRelabel.lean](formal/SparseRelabel.lean)
also proves that the renamed tape can use the original correction
stack. The driver changes the [Pythagorean answer](examples/pythagoras.no)
from `(7, 24, 25)` to `(15, 20, 25)`, reverses the generated IDs and
checks the transferred corrections against a fresh sweep. It rejects
`(7, 20, 25)` and a partially applied record edit. A separate test
checks a third valid assignment that violates an old correction. The
prover continues to compute fresh corrections for each edit.

For **fixed gate order**, assigning increasing destination IDs in
definition order minimizes peak integer scratch over all permutations of
those IDs and all checked slot assignments.
[DestinationPeak.lean](formal/DestinationPeak.lean) proves that each
earlier result has been published before the next gate. The only
remaining lifetimes are imposed by gate reads, including comparisons.
At a new definition the operands and destination coexist, even on the
operands' last use. Every competing numbering has to accommodate those
same wires. The benchmark also checks an independent overlap witness.

The minimum applies to the decoded plan. Reparse the rewritten statement
before using it. Changing a frequent wire ID from `0` to `1000` can push
the text above the 256 KiB limit. In that case keep the original plan.
`DestinationOrder.same_opening` proves identical acceptance of compact
input bytes when both statements decode to the intended plans. The
expanded byte order and commitment can change.

```sh
cargo build --release --locked --bin no-check
cargo build --release --locked --manifest-path proof/Cargo.toml --bin no-replay
(cd formal && lake build DestinationOrder SparseRelabel no-lean)
NO_JOBS=1 python3 proof/bench/destinations.py
cargo test --release --locked --manifest-path proof/Cargo.toml --features bench --lib \
  tape::slot_tests::destinations::moved_products -- --exact
cargo test --release --locked --manifest-path proof/Cargo.toml --features bench --lib \
  tape::slot_tests::destinations::encoded_limit -- --exact --ignored
```

The [Rust test](proof/bench/destinations.rs) alternates the two orders
across nine paired nonces after warmup. It times the change of numbering
including serialization and parsing separately. Total time starts at
the compact record with the plan already parsed and ends with the
residual proof. Every proof is verified outside the timing interval.
On Linux with GNU time, the driver also measures peak resident memory
for nine separate prover processes per order using fresh commitments.

On one i9-12900K run with 96 guards and a shared square, peak integer
scratch fell from 197 words to three at 512 bits (50,432 to 768 bytes).
Median total time was 21.86 versus 21.91 ms, with 0.21 ms extra setup.
Median proof size was 383,168 versus 384,576 bytes. Peak resident memory
was about 4 MiB in both orders. The smaller examples varied in both
directions with field selection. Given the limited effect on overall
cost and the need to rebind the source and commitment, default plan
generation keeps its existing order.

## Bounded arithmetic STARK

Use public data. The STARK backends expose witness information.
Build the optional proof executable with Cargo, and choose a No
executable built by Rattle or Cargo.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison
bridge=proof/target/release/no-proof
src=examples/pythagoras.no
no --air 32 "$src" > triangle.air
no --air-witness 32 "$src" | "$bridge" prove-air triangle.air triangle.stark
"$bridge" verify-air triangle.air triangle.stark
```

The verifier should generate `triangle.air` from its own intended source
and bit bound. The proof binds the entire public IR, including literals
and wiring. Source parsing and lowering are trusted. Verification takes
only that public statement and the proof. The assignment need not be
retained. Keep pipelines under `set -o pipefail` in automation.

The [example](examples/pythagoras.no) asks for `1 ≤ a < b ≤ 24`
and `a² + b² = 25²`. Both (7, 24) and (15, 20) work. The claim
allows every satisfying pair. It also allows equivalent source files that
produce identical public constraints.

### Supported arithmetic

The [frontend](src/air.rs) expands an acyclic chain of single-clause
`%rule` definitions, or transparent arithmetic families over `lt`, `ne`
and their atomic refutations. A family may use `add` and `mul` under
either operand. The solver shares structurally identical applications
within a family.
It accepts one existential query. It handles equality, disequality,
order comparisons, `between`, natural checks, addition, multiplication,
exact nonnegative subtraction and squaring. Every input and intermediate
must fit the chosen unsigned width. Widths are multiples of 16 from 16 to
512 subject to the column budget. This defines a bounded fragment of
ordinary No arithmetic. Failure to find a bounded assignment is
inconclusive.

In a typed LF query, a visible definition of a closed natural can stand
for its value, directly or inside a supported calculation. For example,
with `n : nat = add 2 1`, the query argument `n` contributes the same
public constant as `3` in `--air`, `--air-witness` and `--separator`.
The numeric statement binds the value. LF replay separately checks the
source and import scope. Opaque names and signed values, even signed
zero, cannot supply natural literals this way.

The [Lean record checker](formal/Record.lean) can check the resulting
plan and assignment. Its separate [source reader](formal/SourceText.lean)
accepts one transparent family with natural numerals and variables in
the query. It rejects sources requiring additional declarations or
imports to interpret a name.

The [backend](proof/src/comparison/natural.rs) allocates a 32-row trace over the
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

Run `python3 tests/air.py /path/to/no /path/to/no-proof` for positive
and negative cases. These include a changed public bound that still
permits the same witness, arithmetic overflow, and attempts to supply
a modular result where an integer result is required.
