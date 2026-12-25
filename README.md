# No

*We must no. We will no.*

No is a language for writing relations and checking proofs. Its solver
searches for witnesses, including first-class refutations. Its quantitative
logical framework (LF) checks proof terms and tracks how often each bound
variable is used.

The [research goal](RESEARCH.md) is to produce a STARK-style proof of
the checked judgment from a shared automatic differentiation (AD) tape.
How little of the computation must the prover turn into a table? The
arithmetic prover replays affine definitions and commits rows only for
the remaining equations. The same tape runs backward to open the
columns. A [compact opening](PROOFS.md#compact-integer-openings) can
omit fresh sums and products in transit. The verifier recovers every
integer, and products of two witness values keep their proof rows.

```
square : nat -> nat -> type.
sq : pi (0 x : nat). square x (mul x x).
twelve = sq 12.
%check twelve : square 12 144.
%query square _ 144.
```

## Start here

Run `./demo.sh` from the checkout with Cargo, stable Rust and Bash.
It builds `no`, checks its proof terms with `no-check`, and uses
`no-replay` to compare [expanded and residual traces](PROOFS.md#affine-tape-experiment)
for the same integer commitment. A 254-bit prime is selected after
freezing each record. This experiment discloses the witness.
The demo prints the location of its outputs. To use an existing Rattle
build, set `NO=bazel-bin/no NO_CHECK=bazel-bin/no_check`.

With Lean 4.24.0, add the triangle's source check and follow two different
LF judgments through the AD tape.

```sh
(cd formal && lake build no-lean)
NO_LEAN=formal/.lake/build/bin/no-lean ./demo.sh
```

**[Exchange](examples/exchange.no) proves inhabitation.** The
[source alone](BACKEND.md#linear-applications-from-the-source-alone)
determines the plan. A function takes two arguments of the same type.
Either order works if both inputs are used exactly once. The compact
opening reveals the order and supplies four values. Lean checks two
factorizations and one sum. [Route](examples/route.no) adds indexed
types and two additive arms. Each arm orders three inputs independently,
giving 36 choices under one source plan.

**[Transpose](examples/transpose.no) checks one specific term.**
The source and `transpose.dag` together determine the plan.
`no-check` and Lean verify 128 [seven-field events](BACKEND.md#fixed-width-events).
The compact opening supplies 38 of 41 values. Lean reconstructs the
rest and checks all 61 equations against the same graph and source.
This establishes the [indexed type and linear usage](BACKEND.md#erased-motives)
under the declared vector operations. A [separate Lean theorem](formal/VectorLaw.lean)
proves [element order](LF.md#element-order-in-transpose) when the graph
projects to the specified fold and its five operations satisfy their list laws.

The [research program](RESEARCH.md) explains how these pieces connect,
which tradeoffs remain open and how to test them. The [proof guide](PROOFS.md)
specifies the statements established by each command. The proof systems
are experimental and expose witness information. Use public examples.

## Repository map

| Entry point | Responsibility |
| --- | --- |
| [`no`](src/main.rs) | Elaborate source, discover witnesses and export LF evidence or arithmetic plans. |
| [`no-check`](src/verify.rs) | Replay supplied evidence with the same [`no_core`](src/core/lib.rs) library and [exact arithmetic](numbers/src/lib.rs) as `no`, without linking search. |
| [`no_runtime`](runtime/src/lib.rs) | Compile [open expressions and resume their execution](LF.md#running-a-native-session) from Rust with optional callback observation. |
| [`no-lean`](formal/CheckRecord.lean) | Independently check the [formalized fragments](formal/README.md) and their links to the source judgment. |
| [`no-replay`](proof/src/replay.rs) | Use [`no_proof`](proof/src/lib.rs) to check bounded records and produce or verify late-prime proofs. |
| [`no-proof`](proof/src/main.rs) | Run the optional fixed-field comparison backend. |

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
check=target/release/no-check
```

For Rattle, link the checkout once at `.rattle`. The tested revision is
[`3237c149`](https://github.com/anthropics/rattle/commit/3237c1496bb7566637d2bacf51c67d8c984d4e56).

```sh
ln -s /absolute/path/to/rattle .rattle
bazel build //:no //:no_check
no=bazel-bin/no
check=bazel-bin/no_check
```

Cargo builds the session library as a workspace member. The standalone
Rattle target is `//runtime:no_runtime`. Its only project dependency is
`no_numbers`. The front end uses the session library only in tests.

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

The last command checks the [stack compiler](LF.md#compiler-experiment)
on two closed trees and one tree with variable reads. It prints replayable
LF claims about the emitted code, the result and the order of those reads.

Run the [Rust session example](runtime/examples/resume.rs) to see the
same shared expression pause on its second read and resume to 21 with
both the lazy compiler and a materialized program.

```sh
cargo run --release --locked -p no_runtime --example resume
```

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

[CI](.github/workflows/check.yml) checks code changes on pushes and pull requests.
These runs check every Lean specification with warnings fatal and compile the
generated C for `no-lean` with `-O0` to save build time. Lake can reuse
verified modules when their source, options and dependencies match.
Nightly and manual runs rebuild from source, audit the Lean axioms and
exercise the comparison backend. Only a successful full Lean job on `main`
can publish a module snapshot for later pushes and pull requests.
The snapshot key covers the platform, toolchain, dependency manifest,
Lean sources, Lake configuration and audit script. A full run with an
existing key still builds from source and skips publication. When the
exact key is missing, pushes and pull requests try the latest compatible
snapshot.
Local and full builds keep Lake's default optimization.
The Rattle build and GPU benchmarks run separately.
The [consistency suite](tests/consistency.py)
includes the full Hurkens regression and bounded attempts to construct `void`.

```sh
./test.sh "$no" "$check"
cargo build --release --locked --manifest-path proof/Cargo.toml
cargo test --release --locked --manifest-path proof/Cargo.toml --test roundtrip
python3 tests/late.py "$no" proof/target/release/no-replay
# Optional fixed-field comparisons
cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison
./test.sh "$no" "$check" proof/target/release/no-proof
```

## Independent verification

The standalone Rust checker `no-check` shares the
[LF kernel](src/core/lf.rs), parser and elaborator with `no`.
It builds separately from the solver with `cargo build --release --locked --bin no-check`.
Use the pair from [Build](#build) to replay an [LF certificate](PROOFS.md#replaying-a-synthesis-result).

```sh
d=$(mktemp -d)
"$no" --proof examples/transpose.no > "$d/transpose.proof"
"$check" --verify-proof "$d/transpose.proof" examples/transpose.no
```

The replay and consistency suites in `./test.sh` compare both tools on
the same supplied evidence. Without arguments the runner uses the Rattle pair.

To supply a triangle directly, give the
[Lean checker](formal/README.md#checking-a-source-relation) all three
side lengths. It reconstructs the intermediate values of the bounded
plan and checks the result against the source query.

```sh
(cd formal && lake build no-lean)
d=$(mktemp -d)
"$no" --air 256 examples/pythagoras.no > "$d/plan"
echo '$values 7 24 25' > "$d/triangle"
formal/.lake/build/bin/no-lean --relation-values examples/pythagoras.no "$d/plan" "$d/triangle" > "$d/record"
formal/.lake/build/bin/no-lean --relation examples/pythagoras.no "$d/plan" "$d/record" > "$d/answer"
"$check" --verify-proof "$d/answer" examples/pythagoras.no
```

The [natural source reader](formal/README.md#checking-a-source-relation)
accepts one scalar definition and query. For a plan supplied independently,
`no-lean PLAN RECORD` checks the decoded constraints alone.

To compare [ordinary search and a ranked draw](PROOFS.md#two-roots-one-plan),
use two independent signed variables. Lean enumerates the 15 distinct
answers, then links each chosen witness and its original arithmetic
inputs to the same plan. A prover that retains the AD tape reports
how many inputs it parses and how many exact gate checks it reuses.
Each proof must match a fresh direct evaluation byte for byte.

For a direct [core check](formal/README.md#explicit-lf-graphs) of a
closed LF declaration, run

```sh
"$no" --core contradict examples/units.no > "$d/contradict.core"
formal/.lake/build/bin/no-lean --core "$d/contradict.core"
```

To [link a ground declaration](formal/README.md#linking-a-particular-arithmetic-derivation)
to the Pythagorean example above, use the same plan and record.

```sh
sed '/^%query/,$d' examples/pythagoras.no > "$d/answer.no"
echo 'result : triple 7 24 25 = decide.' >> "$d/answer.no"
"$no" --core result "$d/answer.no" > "$d/answer.core"
formal/.lake/build/bin/no-lean --link-relation "$d/answer.core" examples/pythagoras.no "$d/plan" "$d/record"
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
Lean checking and the late-prime prover. For each trace layout,
the tape and an independent evaluation of the columns must agree
on every proof byte.

See [what the verifier checks](PROOFS.md) for LF certificates and STARKs
for bounded arithmetic, application trees and short searches. The Sudoku
example separates [checking one grid](PROOFS.md#checking-a-sudoku-grid)
from [proving uniqueness](PROOFS.md#positive-uniqueness-and-constructive-rivals).
The [backend design](BACKEND.md), [late-prime soundness](SOUNDNESS.md)
and [benchmarks](PERFORMANCE.md) cover the remaining research questions.

## Optional fixed-field comparisons

Run `./demo.sh --comparison` to add the Winterfell proof of additive
inhabitation and the linked arithmetic tiles. These comparison proofs
use Goldilocks independently of the sampled replay prime.

## Acknowledgments

[zkFOL](https://github.com/zkFOL/zkfol) and Murdoch J. Gabbay and Andrew
Mendelsohn’s [*Integer SNARKs for First-Order Logic*](https://github.com/zkFOL/zkfol/blob/base/paper/fol-zinc.pdf)
inspired No’s experiments with exact arithmetic and arithmetizing logical
judgments.

## License

Choose either [BSD-2-Clause or Apache-2.0](LICENSE.md).
