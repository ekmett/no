# Clank

Clank is a language for writing relations and checking proofs. Its solver
searches for witnesses, including first-class refutations. Its quantitative
logical framework (LF) checks proof terms and tracks how often each bound
variable is used.

```
square : Nat -> Nat -> type.
sq : pi (0 x : Nat). square x (mul x x).
twelve = sq 12.
%check twelve : square 12 144.
%query square _ 144.
```

## Requirements

Choose either Cargo or Rattle to build Clank.

| Build | Requirements |
| --- | --- |
| Cargo | Stable Rust with Cargo on macOS or Linux |
| Rattle | x86-64 Linux, [Rattle](https://github.com/anthropics/rattle) and its toolchain, Bazelisk installed as `bazel` |
| Tests | Python 3.10 or later and either build |
| Optional Sudoku STARK | Bash, Cargo, Winterfell 0.13.1 and the dependencies in [proof/Cargo.lock](proof/Cargo.lock) |

## Build

With Cargo, run the following from the repository root.

```sh
cargo build --release --locked
clank=target/release/clank
```

For Rattle, link the checkout once at `.rattle`. The tested revision is
[`3237c149`](https://github.com/anthropics/rattle/commit/3237c1496bb7566637d2bacf51c67d8c984d4e56).

```sh
ln -s /absolute/path/to/rattle .rattle
bazel build //:clank
clank=bazel-bin/clank
```

## Run

```sh
"$clank" examples/inline.clank
"$clank" examples/list-sudoku.clank
"$clank" examples/linear.clank
"$clank" examples/implicit.clank
"$clank" examples/transpose.clank
"$clank" examples/refute.clank
"$clank" --proof examples/sudoku.clank
"$clank" --certify examples/compiler.clank examples/certify.clank
```

The last command compiles two expression trees and checks that the source
and stack machine produce the same natural number. It prints the checked
LF terms for replay.

- [Relational programs](RELATIONS.md) covers executable signatures, queries, arithmetic and sharing.
- [Runtime specialization](JIT.md) explains how the Sudoku example gets permutation propagation.
- [Quantitative LF](LF.md) covers implicit arguments, term synthesis, usage annotations and refutations.

## Editor integration

Configure an LSP client to run `clank --lsp` over stdio for `.clank` files.
The server checks unsaved documents, publishes diagnostics and supports
hover, completion, document symbols, definitions and references. On a
`%synth` or `%find` command, request a code action to insert a checked
definition. Relational queries run from the CLI.

## Test

```sh
python3 tests/check.py "$clank"
python3 tests/lf.py "$clank"
python3 tests/lsp.py "$clank"
```

## Optional Sudoku STARK

Use public inputs. The fixed Sudoku AIR checks the clues and grid rules.
The proof exposes witness information. The script builds the Rust prover,
verifies a generated proof and checks that a changed clue causes rejection.

```sh
./prove-grid.sh "$clank"
./prove-grid.sh "$clank" artifacts/list examples/list-sudoku.clank
./prove-grid.sh "$clank" artifacts/vector examples/vector-sudoku.clank
cargo run --release --locked --manifest-path proof/Cargo.toml -- verify examples/sudoku.clues artifacts/sudoku.stark
```

## Acknowledgments

[zkFOL](https://github.com/zkFOL/zkfol) and Murdoch J. Gabbay and Andrew
Mendelsohn’s [*Integer SNARKs for First-Order Logic*](https://github.com/zkFOL/zkfol/blob/base/paper/fol-zinc.pdf)
inspired Clank’s experiments with exact arithmetic and arithmetizing logical
judgments.
