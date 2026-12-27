# No

*We must no. We will no.*

No is a quantitative logical framework (LF) for relational programming.
State a judgment, ask No for a derivation and check the evidence
separately. Types can say which inputs a program must use exactly once.

## Start here

**When can a compiler swap two reads in a sum?** Try it on a
[stack machine](examples/caller.no) where every memory cell holds 21.

From the repository root on macOS or Linux, build with stable Rust and
Cargo. For a Linux build with Bazel, see [Rattle](#build-with-rattle).

```sh
cargo build --release --locked
no=target/release/no
check=target/release/no-check
d=$(mktemp -d)

cat examples/caller.no - > "$d/reads.no" <<'NO'
%norm run (i => 21) (compile (twoReads 1 3) halt) empty start : state
%norm run (i => 21) (compile (twoReads 3 1) halt) empty start : state
NO
"$no" "$d/reads.no"
```

Both runs leave 42 on the stack. The final two lines show different
read histories, `[1, 3]` and `[3, 1]`. A caller who sees the history can
tell the programs apart.

No uses [indentation](LF.md#layout) to separate declarations. Start each
command in the same column, as with the two `%norm` lines above. Indent
continuation lines and leave off trailing periods.

For a [literate example](examples/ticket.lno), run
`"$no" --proof examples/ticket.lno`. Why does one linear ticket appear
twice in the answer? The file explains the choice between a seat and
a refund. In [the meter example](examples/drift.lno), the log has a
required order but the difference can use either sign convention.
[Literate No](LF.md#literate-source-files) accepts Bird-style `>` lines
and LaTeX code blocks.

Run `"$no" examples/action.no` to try [type classes](LF.md#type-classes).
The [example](examples/action.no) proves that two steps restore a barrier
and shows why they change a traffic signal. Both use the same function.

```no
twice : [action A]. A ⊸ A
twice x = step (step x)
```

No infers the state type `A` and supplies the same `action` instance to
both calls of `step`.

In [Reversing a winch](examples/winch.lno), one class reverses the
command and another reports the hook’s motion. Testing all three
settings catches a wiring error that a test in neutral would miss.

Check the proofs for two choices of observable behavior.

```sh
"$no" examples/compiler.no
"$no" examples/reflection.no
```

### What can a caller observe?

The [stack compiler](examples/compiler.no#L102-L126) preserves and
reflects behavior. Source expressions agree when they compute the same
value and extend the read history identically in every environment.
Compiled blocks agree when every caller sees the same final machine
state, including on stack underflow.

How can we recover source behavior from compiled code? Given agreement
for every caller, choose the empty stack and halt immediately. The
resulting state exposes both source observations.

```no
reflects : 1 x y : expr. equivalent (compile x) (compile y) -o same x y =
  x y proof rho h => distinguishes x y rho h (proof rho halt empty h)
```

Here `1 x y : expr` binds two linear expressions. The linear arrow
`-o` requires the proof to use its hypothesis once.
[`swapReads`](examples/compiler.no#L136-L144) uses this result to
show that exchanging two reads preserves behavior **exactly when the
addresses coincide**.

### Behavioral reflection

In [reflection.no](examples/reflection.no) expressions are folds over
literals and addition. Observe just the value, and `20 + 22` and `42`
belong to the same equivalence class.

```no
same : expr -> expr -> type = x y => eq nat (eval x) (eval y)
behavior = quot expr same

reflect : behavior -o nat =
  lift expr same nat eval (x y h => h)
reify : nat -o behavior = n => classOf expr same (num n)
```

To [lift a function](LF.md#quotients) to the quotient, prove that it
agrees on related expressions. For `eval`, the hypothesis `h` is exactly
that proof. Counting literals would give two different answers.
Reifying the result folds the expression to one literal. No checks
[`unchanged`](examples/reflection.no#L27-L35), the proof that this
preserves its class.

The [compiler](examples/reflection.no#L37-L81) in the same file
targets continuations. Its specification says that running the code
with any linear continuation agrees with handing it the value directly.

```no
correct : expr -> type = e =>
  0 r : type, 0 k : nat -o r.
    eq r (compile e r k) (k (eval e))
```

`compilerOK` proves this by induction for expressions built from the
two constructors. The [entry point](examples/reflection.no#L108-L119)
consumes an expression packed with erased evidence of its construction.
No checks the agreement theorem `executeOK` and the example result, 42.

## Run a preservation proof

What if the unknown in a query is itself a typing derivation?
[Linear call-by-value](examples/linear-stlc.no) asks No to type and
evaluate `(λf. f 0) (λx. x)`, then find a proof that the result has
the original type.

```no
%synth typed : of input base
%synth result : eval input (lit 0)
%query pres input (lit 0) base result typed _
```

The two bindings and the query form [one search path](LF.md#two-bindings-and-a-query).
If the query fails, No can revisit either binding.

The [application case](examples/linear-stlc.no#L37-L45) does substitution
by function application. In `db v dv`, the body derivation `db` receives
an [erased](LF.md#terms-types-and-quantities) value `v` of quantity `0`
and a linear typing proof `dv`.

```sh
d=$(mktemp -d)
src=examples/linear-stlc.no
"$no" --proof "$src" > "$d/pres.proof"
cat "$d/pres.proof"
"$check" --verify-proof "$d/pres.proof" "$src"
```

The last judgment fills `_` with `ofLit {0}`, the typing derivation
for zero. The [standalone checker](src/verify.rs) shares No's LF kernel
and checks all three obligations against the supplied source without
running search. This certifies one instance of
[preservation](TWELF.md#an-executable-preservation-relation).

## Send a refutation backward

No can [derive a refutation map](examples/contra.no) or check one you
supply. When both fields have the same type, which field should a
refutation of the result challenge?

```no
first : alpha & alpha -o alpha = x => fst x
%contra handmade = first by n => inl n
```

```sh
"$no" --proof examples/contra.no
```

Try changing `inl n` to `inr n` in [`handmade`](examples/contra.no#L30-L32).
Both have the required type. Only the left injection satisfies the
[cut equation](LF.md#structural-contraposition). Challenging the pair
must give the same contradiction as challenging its first projection.

## Proofs

How much of a STARK proof table do we need to build for a checked
judgment? The [research program](RESEARCH.md) uses a shared
[automatic differentiation tape](proof/src/tape.rs). The arithmetic
prover runs it forward to reconstruct sums and public scalings, then
backward to compute column openings. At a shared wire, interpolation
weights from all its uses add. Products of witness values delimit
the affine regions and keep their own equations.

Run `./demo.sh` with Bash and Cargo. It proves the same triangle
assignment with two [trace layouts](PROOFS.md#affine-tape-experiment)
and prints the directory of saved artifacts. The
[linked projection check](#independent-verification) reads a full or
compact opening and processes every integer.

**Does the plan have any solution?** Run `./demo.sh --gold` to add
[experimental assignment proofs](PROOFS.md#experimental-assignment-proofs-with-no-gold)
in `plain` and `padded` modes. The `no-gold` verifier needs only the mode,
public plan and proof. Under the [binding and sampling assumptions](SOUNDNESS.md#linked-goldilocks-trial),
acceptance supports the existence of a bounded solution. Either (7, 24)
or (15, 20) suffices. For each selected prime the verifier runs the
AD tape backward to derive [three requests](BACKEND.md#three-requests-on-the-integer-opening)
on the bytes committed before selection.
Set [`NO_LEAN_PROJECTION`](#independent-verification)
to check both proofs against the [original query](examples/pythagoras.no).
The [pinned source check](proof/lean/README.md#pinned-exact-replay)
recovers the particular answer from the opening.

**Use public data.** The demo prints the assignment and both modes can
reveal witness information. For `padded` proofs of one fixed statement,
Lean bounds what an adaptive observer can distinguish in a
[finite ideal model](SOUNDNESS.md#repeated-attempts-on-one-plan).
The result gives no concrete privacy guarantee.
The [proof benchmark](benchmarks/README.md#experimental-goldilocks-proof-costs)
times solving, proving and verification separately.

With Lean 4.24.0 installed, use `no-lean` to check the source statements.

```sh
(cd formal && lake build no-lean)
NO_LEAN=formal/.lake/build/bin/no-lean ./demo.sh
```

The [Lean Goldilocks tools](proof/lean/README.md#experimental-goldilocks-proofs)
can produce and verify both `plain` and `padded` proofs.
The [seating example](examples/seating.lno) uses a
[marked query](proof/lean/README.md#proving-directly-from-a-marked-query)
to publish `seats=72`. Six rows of twelve chairs and eight rows of nine
both work. The proof establishes that a layout fits under the stated
assumptions. The case gives only the total. Proofs can reveal more.

What determines the [statement being proved](PROOFS.md)? Under the
[Gold assumptions](SOUNDNESS.md#lf-typing-for-a-public-graph),
[`--verify-gold-events`](proof/lean/README.md#checking-a-public-lf-graph)
checks typing and linear usage for **the supplied LF graph**. Its public
plan determines the integer record even when you omit the record file.
For [exchange](examples/exchange.no), `--verify-gold-spine` uses the
source and proof alone to check that **some term** inhabits the type.
Either argument order works.

Try `no --proof examples/projector.lno` for [several linked choices](examples/projector.lno).
The attic needs a VGA adapter the speaker left at home. No can
revisit the room choice. The [walkthrough](proof/lean/README.md#an-adapter-for-the-talk)
shows how the hall and studio both satisfy one public plan.

In [Catching a connection](examples/connection.lno), the express
arrives too late. Try `no --proof examples/connection.lno` to find
two trains that run in the right order.

A [second seed tray](examples/trays.lno) tells No whether to double
the size or square it.

The [packing slips](examples/packing.lno) ask No to recover a box size
that appears nowhere in the declarations.

For [transpose](examples/transpose.no), the plan depends
on **the term No found**. Lean checks its dimensions and linear matrix
use. [Element order](LF.md#element-order-in-transpose) also requires
the recognized fold and the vector library laws.

Try [one function for both barrier positions](proof/lean/README.md#checking-one-function-on-several-inputs).
`--verify-closed` checks the supplied function. For this goal,
`--prove-gold-spine` without a graph searches for a shortest nonempty
chain of calls.
Under the [Gold assumptions](SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
`--verify-gold-spine` checks that **some** supported function restores
both positions. Lean checks the helper and instance bodies in this
example. In a declaration-only signature, the globals remain assumptions.

In the [relay puzzle](examples/relays.lno), one pulse advances two
clocks with three and five marks. The shortest chain of class calls
that puts both one mark before zero takes **14 pulses**. Verification
establishes that a solution exists. The cycle lengths give the minimum.

In the [ledger example](examples/ledger.lno), pair four adjustments
with four amounts. Use each exactly once. Run
`formal/.lake/build/bin/no-lean --spine-proof examples/ledger.lno`
to see one pairing. The example also shows how to prove from the
source alone that a pairing exists relative to the declared operations.

In the [switchboard puzzle](examples/switchboard.lno), pair four
transmitters with four receivers to open four different channels.
Run `formal/.lake/build/bin/no-lean --spine-proof examples/switchboard.lno`
to see the wiring. Changing just four pairings makes the puzzle
impossible even though each channel still has four options.

Even identical answers can have
[different witnesses](PROOFS.md#two-witnesses-for-one-displayed-answer).
Both 2 and −2 give 4. For a [signed square](examples/signed-square.no)
the compact opening recovers **which root** No used, recorded publicly
in `%inputs`.

## Independent verification

You can supply the answer yourself. The [triangle query](examples/pythagoras.no)
asks for `triple _ _ 25`. After building `no-lean` above, give it the
sides 15, 20 and 25.

```sh
d=$(mktemp -d)
lean=formal/.lake/build/bin/no-lean
src=examples/pythagoras.no
"$no" --air 16 "$src" > "$d/plan"
echo '$values 15 20 25' > "$d/sides"
"$lean" --relation-values "$src" "$d/plan" "$d/sides" > "$d/record"
"$lean" --relation "$src" "$d/plan" "$d/record" > "$d/answer"
cat "$d/answer"
"$check" --verify-proof "$d/answer" "$src"
```

Lean's [source checker](formal/README.md#checking-a-source-relation)
reconstructs the arithmetic and checks the plan against the query. The
result is an LF certificate that `no-check` can replay.

```no
%check decide : (triple 15 20 25)
```

The optional [Lean projection verifier](proof/lean/README.md) checks the
demo's STARK proof bytes against the public triangle plan and compact
opening for both layouts. See its [scope and assumptions](SOUNDNESS.md#false-acceptance-by-the-native-lean-verifier).

```sh
proof/lean/build.sh
k=proof/lean/.lake/build/bin/no-lean-projection
NO_LEAN_PROJECTION="$k" ./demo.sh
```

With both Lean tools, `--gold` also proves [exchange](examples/exchange.no)
in padded mode. Use the directory printed by the demo as `$out`.

```sh
NO_LEAN="$lean" NO_LEAN_PROJECTION="$k" ./demo.sh --gold
"$k" --verify-gold-spine padded examples/exchange.no "$out/exchange.padded.gold"
```

A recipient needs only the exact source and the proof. Under the
[Gold assumptions](SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
acceptance supports the existence of a term meeting the declared goal
and using each linear input exactly once. Either argument order suffices.
If you saved [permutation plans](BACKEND.md#permutations-within-a-type)
using the old fixed product, regenerate the plans, records and proofs together.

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
