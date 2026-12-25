# No

*We must no. We will no.*

No is a language for writing relations and checking proofs. Its solver
searches for witnesses, including first-class refutations. Its quantitative
logical framework (LF) checks proof terms and tracks how often each bound
variable is used.

The [research goal](RESEARCH.md) is to produce a STARK-style proof of
the checked judgment from a shared automatic differentiation (AD) tape.
How little of the computation must the prover turn into a table? The
current arithmetic prover runs the tape forward to build trace rows and
backward to open the columns. A [compact opening](PROOFS.md#compact-integer-openings)
can omit integers the tape reconstructs. The trace commitment stays the
same and the verifier still learns every value.

```
square : nat -> nat -> type.
sq : pi (0 x : nat). square x (mul x x).
twelve = sq 12.
%check twelve : square 12 144.
%query square _ 144.
```

## Start here

Run `./demo.sh` from the checkout with Cargo, stable Rust and Bash.
It builds `no` and `no-replay`, checks a vector example, draws a proof term,
replays a changing arithmetic record and verifies [sampled quotient and FRI openings](PROOFS.md#standalone-fri-openings). A 254-bit prime is selected
after freezing each record. This is a public, full-data experiment.
The demo prints the location of its outputs. To use an existing Rattle
build, set `NO=bazel-bin/no`.

The [research program](RESEARCH.md) explains how these pieces connect,
which tradeoffs remain open and how to test them. The [proof guide](PROOFS.md)
specifies the statements established by each command. The proof systems
are experimental and expose witness information. Use public examples.

## Requirements

Choose either Cargo or Rattle to build No.

| Build | Requirements |
| --- | --- |
| Cargo | Stable Rust with Cargo on macOS or Linux |
| Rattle | x86-64 Linux, [Rattle](https://github.com/anthropics/rattle) and its toolchain, Bazelisk installed as `bazel` |
| Tests | Python 3.10 or later and either build |
| Late-field replay | Cargo and the dependencies in [proof/Cargo.lock](proof/Cargo.lock) |
| Optional fixed-field comparisons | Bash, Cargo, Winterfell 0.13.1 and the dependencies in [proof/Cargo.lock](proof/Cargo.lock) |

## Build

With Cargo, run the following from the repository root.

```sh
cargo build --release --locked
no=target/release/no
```

For Rattle, link the checkout once at `.rattle`. The tested revision is
[`3237c149`](https://github.com/anthropics/rattle/commit/3237c1496bb7566637d2bacf51c67d8c984d4e56).

```sh
ln -s /absolute/path/to/rattle .rattle
bazel build //:no
no=bazel-bin/no
```

## Run

```sh
"$no" examples/data.no
"$no" examples/induction.no
"$no" examples/imports.no
"$no" examples/inline.no
"$no" --draw --adaptive --trace-draws examples/bits.no
"$no" --proof examples/list-sudoku.no
"$no" examples/linear.no
"$no" examples/implicit.no
"$no" examples/transpose.no
"$no" examples/contra.no
"$no" examples/reflection.no
"$no" examples/refute.no
"$no" --proof examples/sudoku.no
"$no" --certify examples/compiler.no examples/certify.no
```

The last command compiles two expression trees and checks that the source
and stack machine produce the same natural number. It prints the checked
LF terms for replay.

- [Three Sudoku derivations](RELATIONS.md#sudoku-three-ways) use lists, scalars and length-indexed vectors.
- [Relational programs](RELATIONS.md) covers executable signatures, queries, arithmetic and sharing.
- [Runtime specialization](JIT.md) explains how the Sudoku example gets permutation propagation.
- [The structural compiler proof](examples/induction.no) uses the generated induction rule to lift compilation through equality of observations.
- [Behavioral quotients](LF.md#refinement-and-behavioral-quotients) includes a checked compiler law for all linear continuations.
- [Data and case analysis](LF.md#data-declarations-and-case-analysis) shows generated eliminators for recursive and indexed families.
- [Language semantics](TWELF.md) gives executable typing, evaluation and preservation judgments for ordinary and linear lambda calculi.
- [Quantitative LF](LF.md) covers implicit arguments, term synthesis, usage annotations and refutations.

## Editor integration

Run `no --lsp` over stdio for `.no` files. The [editor guide](EDITOR.md)
covers setup, checked code actions, navigation, formatting and protocol
tests. Try a quick fix on `identity : nat -o nat = _.` to synthesize a body.

## Test

[CI](.github/workflows/check.yml) runs the Cargo builds, Python suites,
comparison demo and Lean checks on Ubuntu. It also compares the Lean
resource model with both LF checking and proof replay. The Rattle build and GPU
benchmarks run separately. The [consistency suite](tests/consistency.py)
includes the full Hurkens regression and bounded attempts to construct `void`.

```sh
./test.sh "$no"
cargo build --release --locked --manifest-path proof/Cargo.toml
python3 tests/late.py "$no" proof/target/release/no-replay
# Optional fixed-field comparisons
cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison
./test.sh "$no" proof/target/release/no-proof
```

## Independent verification

With Cargo, `no-lf` builds separately from the solver. Try checking a
supplied [LF certificate](PROOFS.md#replaying-a-synthesis-result) with it.

```sh
cargo build --release --locked --bin no-lf
d=$(mktemp -d)
"$no" --proof examples/transpose.no > "$d/transpose.proof"
target/release/no-lf --verify-proof "$d/transpose.proof" examples/transpose.no
```

It shares source parsing, elaboration and the LF kernel with `no`.
Set `NO_LF=target/release/no-lf` when running `./test.sh "$no"` to compare
their replay decisions. The Rattle target is `//:no_lf`, producing
`bazel-bin/no_lf`.

To supply a triangle directly, give the
[Lean checker](formal/README.md#checking-a-source-relation) all three
side lengths. It reconstructs the intermediate values of the bounded
plan and checks the result against the source query.

```sh
(cd formal && lake build no-check)
d=$(mktemp -d)
"$no" --air 256 examples/pythagoras.no > "$d/plan"
echo '$values 7 24 25' > "$d/triangle"
formal/.lake/build/bin/no-check --relation-values examples/pythagoras.no "$d/plan" "$d/triangle" > "$d/record"
formal/.lake/build/bin/no-check --relation examples/pythagoras.no "$d/plan" "$d/record" > "$d/answer"
"$no" --verify-proof "$d/answer" examples/pythagoras.no
```

The [source reader](formal/README.md#checking-a-source-relation) accepts
one scalar definition and query. For a plan supplied independently,
`no-check PLAN RECORD` checks the decoded constraints alone.

For a direct [core check](formal/README.md#explicit-lf-graphs) of a
closed LF declaration, run

```sh
"$no" --core contradict examples/units.no > "$d/contradict.core"
formal/.lake/build/bin/no-check --core "$d/contradict.core"
```

To [link a ground declaration](formal/README.md#linking-a-particular-arithmetic-derivation)
to the Pythagorean example above, use the same plan and record.

```sh
sed '/^%query/,$d' examples/pythagoras.no > "$d/answer.no"
echo 'result : triple 7 24 25 = decide.' >> "$d/answer.no"
"$no" --core result "$d/answer.no" > "$d/answer.core"
formal/.lake/build/bin/no-check --link-relation "$d/answer.core" examples/pythagoras.no "$d/plan" "$d/record"
```

The same executable also checks [postfix proof bodies](formal/README.md#executable-term-checker)
exported from the simple linear and additive fragment, and [bounded
counterexamples](formal/README.md#natural-quantification) directly from a
single natural `%find` query.

## Checked specifications

[Lean specifications](formal/README.md) cover [eliminator result sorts](LF.md#eliminator-result-sorts),
[consistency of the propositional fragment](formal/Core.lean), replay, combining tiles
and the column-link identity. They use Lean 4.24.0 and its standard library.

## Proofs

The [affine tape experiment](PROOFS.md#affine-tape-experiment) follows
independently supplied and solver-generated answers through LF replay,
Lean checking and the late-prime prover. It compares the default tape
with a reference prover on the same statement and integer commitment.

See [what the verifier checks](PROOFS.md) for LF certificates, bounded
arithmetic, application-tree and short-search STARKs, and Sudoku uniqueness.
The [backend design](BACKEND.md), [late-prime soundness](SOUNDNESS.md)
and [benchmarks](PERFORMANCE.md) cover the remaining research questions.

## Optional fixed-field comparisons

Run `./demo.sh --comparison` to add the Winterfell proof of additive
inhabitation and the linked arithmetic tiles. These comparison proofs
use Goldilocks independently of the sampled replay prime.

### Sudoku STARK

Use public inputs. The fixed Sudoku AIR checks the clues and grid rules.
The proof exposes witness information. The script builds the Rust prover,
verifies a generated proof and checks that a changed clue causes rejection.

```sh
./prove-grid.sh "$no"
./prove-grid.sh "$no" artifacts/list examples/list-sudoku.no
./prove-grid.sh "$no" artifacts/vector examples/vector-sudoku.no
cargo run --release --locked --manifest-path proof/Cargo.toml --features comparison --bin no-proof -- verify examples/sudoku.clues artifacts/sudoku.stark
```

## Acknowledgments

[zkFOL](https://github.com/zkFOL/zkfol) and Murdoch J. Gabbay and Andrew
Mendelsohn’s [*Integer SNARKs for First-Order Logic*](https://github.com/zkFOL/zkfol/blob/base/paper/fol-zinc.pdf)
inspired No’s experiments with exact arithmetic and arithmetizing logical
judgments.

## License

Choose either [BSD-2-Clause or Apache-2.0](LICENSE.md).
