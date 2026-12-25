# No

*We must no. We will no.*

No is a language for writing relations and checking proofs. Describe
what counts as a solution, leave an argument blank and ask No to find
a value that fits. You can save the proof and check it independently.

No's quantitative type system checks how often each bound variable is
used. Refutations are first-class terms. The [research goal](RESEARCH.md)
is to build STARK proofs of checked judgments from a shared automatic
differentiation (AD) tape.

## Start here

### Build

From the repository root on macOS or Linux, use stable Rust and Cargo.
For a Linux build with Bazel, see [Rattle](#build-with-rattle).

```sh
cargo build --release --locked
no=target/release/no
check=target/release/no-check
```

### Run

What number has a square of 144? Save this program as `square.no`.

```
square : nat -> nat -> type.
sq : pi (0 x : nat). square x (mul x x).
%query square _ 144.
```

The rule `sq` says that for any natural number `x`, its square is
`x * x`. The `0` marks `x` as an [erased parameter](LF.md#terms-types-and-quantities).
The query puts `_` where the unknown goes.

```sh
"$no" square.no
```

No prints `square 12 144`. You can also run the relation forward with
`%query square 12 _.` or try `%query square _ 145.` to see `no_answer`.

To save and check the proof for the original query, run

```sh
"$no" --proof square.no > square.proof
"$check" --verify-proof square.proof square.no
```

The proof in `square.proof` applies your rule to 12.

```
%check (sq 12) : (square 12 144).
```

The standalone checker `no-check` shares No's [logical framework (LF)
kernel](src/core/lf.rs) and checks the proof without running the solver.

### Proofs

Run `./demo.sh` with Bash and Cargo to try larger examples. It builds
the tools, checks the proofs and prints the directory where it saved
them. **Use public data.** The experimental proof systems reveal witness
information.

With Lean 4.24.0 installed, you can also run the independent checker.

```sh
(cd formal && lake build no-lean)
NO_LEAN=formal/.lake/build/bin/no-lean ./demo.sh
```

The Lean demo illustrates three different claims.

- [Exchange](examples/exchange.no) asks whether **some program** can
  apply a function to two arguments, using each exactly once. The
  source alone determines the proof plan. Either order works, and the
  witness reveals which one No chose.
- [Transpose](examples/transpose.no) checks **the program No found**.
  The plan depends on its expression graph. Lean checks that the result
  type exchanges the row and column dimensions and that the program
  uses its input matrix exactly once. Proving [element order](LF.md#element-order-in-transpose)
  also requires the recognized fold and the laws of the vector operations.
- [Signed square](examples/signed-square.no) draws a square from 1, 4
  and 9. Both 2 and −2 give 4. Lean checks that the compact opening
  recovers **the root No used**, recorded publicly in `%inputs`.

The arithmetic prover `no-replay` can replay sums from the AD tape,
leaving fewer rows in the proof table. It runs the tape backward to
compute the column openings. The [proof guide](PROOFS.md) explains
what each verifier checks.

## Independent verification

You can supply your own solution. The [triangle query](examples/pythagoras.no)
asks for a right triangle with hypotenuse 25. After building `no-lean`
above, give it the sides 7, 24 and 25. Lean reconstructs the arithmetic,
checks the query and writes a certificate for `no-check`.

```sh
d=$(mktemp -d)
lean=formal/.lake/build/bin/no-lean
src=examples/pythagoras.no
"$no" --air 16 "$src" > "$d/plan"
echo '$values 7 24 25' > "$d/sides"
"$lean" --relation-values "$src" "$d/plan" "$d/sides" > "$d/record"
"$lean" --relation "$src" "$d/plan" "$d/record" > "$d/answer"
"$check" --verify-proof "$d/answer" "$src"
```

The [source checker](formal/README.md#checking-a-source-relation) also
handles queries where [different inputs give the same answer](PROOFS.md#two-witnesses-for-one-displayed-answer).

## Build with Rattle

On x86-64 Linux, install [Rattle](https://github.com/anthropics/rattle)
and its toolchain, with Bazelisk available as `bazel`. Link the Rattle
checkout once, then use these paths for the examples above.

```sh
ln -s /absolute/path/to/rattle .rattle
bazel build //:no //:no_check
no=bazel-bin/no
check=bazel-bin/no_check
```

Use `NO="$no" NO_CHECK="$check" ./demo.sh` to run the demo with this
pair. Cargo still builds the arithmetic replay tool.

## Test

The test suite uses Python 3.10 or later and either build.

```sh
./test.sh "$no" "$check"
```

For the arithmetic backend, run
`cargo build --release --locked --manifest-path proof/Cargo.toml`.
Run `./demo.sh --comparison` to include the optional fixed-field proofs.

## Explore

- [Search in No](RELATIONS.md) introduces queries, arithmetic and
  [Sudoku](RELATIONS.md#sudoku-three-ways).
- [Quantitative LF](LF.md) covers dependent types and program synthesis.
  [Language semantics](TWELF.md) shows how to write typing and evaluation
  rules.
- [Rust sessions](LF.md#running-a-native-session) cover pausing and
  resuming a computation. Run `cargo run --release --locked -p no_runtime --example resume`.
- [Editor setup](EDITOR.md) shows how to use `no --lsp` with `.no` files.
- [Lean specifications](formal/README.md) describe the checked
  fragments. See the [backend design](BACKEND.md) and
  [benchmarks](PERFORMANCE.md) for implementation details.

## Acknowledgments

[zkFOL](https://github.com/zkFOL/zkfol) and Murdoch J. Gabbay and Andrew
Mendelsohn’s [*Integer SNARKs for First-Order Logic*](https://github.com/zkFOL/zkfol/blob/base/paper/fol-zinc.pdf)
inspired No’s experiments with exact arithmetic and arithmetizing logical
judgments.

## License

Choose either [BSD-2-Clause or Apache-2.0](LICENSE.md).
