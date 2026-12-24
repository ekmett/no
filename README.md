# Clank

Clank is a language experiment in quantitative logical frameworks, relational programming and proof checking. The Rattle and stable Rust builds use the same source.

See [Quantitative LF](LF.md) for the checker, linear HOAS and the [stack compiler example](examples/compiler.lf).

Clank reads relational source, finds answers and prints ground witnesses. The executable contains its own lexer, parser, clause instantiation, unification, arithmetic, finite-domain propagation, and search. Its core has no third-party packages. It works without Elixir, AL, a zkFOL checkout, generated predicates or a precomputed solution.

## Try it

On x86-64 Linux with Bazelisk installed as `bazel`, link a local [Rattle](https://github.com/anthropics/rattle) checkout once. Tested with Rattle commit `3237c1496bb7566637d2bacf51c67d8c984d4e56` and its toolchain installed.

```sh
ln -s /absolute/path/to/rattle .rattle
bazel build //:clank
bazel-bin/clank --anf examples/inline.clank
bazel-bin/clank examples/inline.clank
bazel-bin/clank examples/sudoku.clank
bazel-bin/clank --witness examples/inverse.clank
bazel-bin/clank examples/compiler.lf
python3 tests/check.py bazel-bin/clank
python3 tests/lf.py bazel-bin/clank
```

The same sources compile with stable Rust. On a Mac or Linux machine with Cargo:

```sh
cargo build --release --locked --offline
target/release/clank --anf examples/inline.clank
target/release/clank examples/inline.clank
target/release/clank examples/compiler.lf
python3 tests/check.py target/release/clank
python3 tests/lf.py target/release/clank
```

The target uses Rattle's Rust dialect. The tests invoke the executable from fresh directories with an empty home and no other programs on PATH.

## Source

```
defrel square(x, y) do
  y = x * x
end

query square(12, _)
query square(_, 144)
query square(_, 145)
```

The first two queries yield `square(12, 144)`. The last returns `no_answer`. For an unbound variable, the square inverse uses the nonnegative root. Expressions can use signed intermediates.

```
defrel pair(a,b) do
  between(1,4,a)
  between(1,4,b)
  a + b = 5
  a < b
end
query all pair(_, _)
```

This prints `pair(1, 4)` and `pair(2, 3)`. Names in a clause denote logic variables. Each bare underscore is fresh. Repeated names share a binding. Facts and multiple clauses use `defrel`. Goals inside a body are conjoined and separated by whitespace, commas or semicolons. Use `#` for comments. The source format is a standalone DSL, with no host-language evaluation.

- `query` requests the first ground solution. `query all` enumerates derivations in depth-first order. The solver may use a smallest-domain-first ordering. It does not deduplicate different derivations of the same answer.
- Lists support nested patterns and `[head | tail]`. Strings are lists of Unicode scalar values, with no escape syntax. `?a` denotes an ASCII code. The prelude supplies each, map, append, concat, split, chunk and absent. Calls in argument position can represent partially applied relations.
- Primitive constraints include natural, comparisons, between, label, mod, one-based nth, length, array, column, boxes, all_distinct and permutation. The solver can infer rectangular dimensions from a supplied array, excludes used values from finite domains and propagates hidden singles in permutation groups.
- Arithmetic supports signed addition, subtraction, multiplication, Euclidean quotient and remainder, nonnegative powers, and reified numeric equality. The solver can invert sums, differences, products with a known factor and repeated-variable squares. It accelerates the exact guarded two-base additive recurrence and its modular variant by matrix powering. This rewrite is structural and independent of the relation name.
- `--witness` prints ground user-relation calls and their source lines for the selected derivation. These are diagnostic facts, not a checkable proof of the source program. For accelerated calls the output shows the resulting fact and the recursive rule, without expanding all intermediate calls.
- `--steps N` sets the search budget per query (default one million steps). `no_answer` indicates exhausted failed branches. `unresolved` indicates a nonground answer or residual constraints the solver could not discharge. `budget_exhausted` indicates a stopped search. Parse errors and missing relations exit with status 2. Use trusted programs, as the step count does not bound the cost of arbitrary arithmetic or memory allocations.

## Inline arithmetic and sharing

Arithmetic in arguments, patterns, lists, callback captures and queries is lowered to local equations in A-normal form. A temporary can receive a finite domain or be solved backwards. For example:

```
defrel shifted(x) do between(2,4,x+1) end
defrel square_after_shift(x) do (x+1)*(x+1) = 9 end

query all shifted(_)
query square_after_shift(_)
```

The answers are 1, 2 and 3 for the first query and 2 for the second. With `--anf`, Clank prints the templates and stops before solving. The square template contains one addition used twice:

```
square_after_shift(%0)
  %2 := +(%0, 1)
  %5 := *(%2, %2)
  =(%5, 9)
```

`:=` names a computed value. `=` at goal level unifies its arguments. IDs are local to a clause or query and can change after edits. Hash-consing uses the operator and ordered operand IDs, interning constants by value. It does not rewrite algebraically equivalent expressions, merge relation calls, identify different anonymous variables, or share mutable bindings between invocations. A temporary adds a solver slot, with no automatic commitment to an extra proof column.

Computed values can be negative. For a bounded input, the solver can enumerate that domain before applying the principal square inverse to a computed operand. In particular, both 2 and 8 solve `between(0,10,x) (x-5)**2 = 9`. Without a finite input domain, the square inverse still chooses the nonnegative root. This is not a general polynomial solver. Extra normalization steps may affect a very tight step budget.

## Code and tests

| Source | Role |
|---|---|
| src/frontend.rs | Tokenization, precedence parsing, scoped IDs and clause templates |
| src/anf.rs | Arithmetic normalization, per-scope hash-consing and template display |
| src/solver.rs | Fresh frames, structural unification with occurs check, delayed goals, backtracking, finite domains |
| src/prelude.rs | List and callback relations in Clank's own syntax |
| src/recurrence.rs | Guarded recognition and evaluation of additive order-two recurrences |
| src/nat.rs and src/number.rs | Arbitrary integer magnitudes with 256-bit inline storage and signed interned spills |
| src/tape.rs | Previous numeric tape evaluator, available only for inputs beginning with CLANK1 |
| tests/check.py | End-to-end source tests, independent arithmetic and grid oracles |

The tests generate new queries at runtime. They check inline and named arithmetic with and without recurrence acceleration, inspect the shared IDs, and exercise signed values in bounded search. They cover hidden callback constraints, search order, incompatible answers, wide signed arithmetic, alternate recurrence seeds and guards, structural recursion, SK-style terms, a contradictory puzzle, the 17-clue puzzle, all 288 order-two Sudoku grids and a 16×16 grid missing its diagonal.

## Optional Sudoku STARK

```sh
./prove-grid.sh bazel-bin/clank
# Or after building with Cargo
./prove-grid.sh target/release/clank
```

The script runs Clank on the 17 clues and pipes its answer to an optional, separate Rust/Winterfell prover. The verifier checks that the completed grid satisfies the public clues in examples/sudoku.clues and every Sudoku rule. The script also checks rejection with a changed clue. The standalone verifier needs only the public puzzle and proof:

```sh
cargo run --release --locked --manifest-path proof/Cargo.toml -- verify examples/sudoku.clues artifacts/sudoku.stark
```

The proof target is a fixed Sudoku AIR, not arbitrary Clank execution. It has no zero-knowledge masking. Do not use it with secret inputs. Only the optional proof target requires fetching Winterfell dependencies.

## Limits

This is an independent implementation of a subset. It does not yet compile arbitrary relations to a proof circuit or provide complete constraint propagation, a resumable query protocol, fair search, general tabling, or all host-language constructs. Numeric enumeration works on finite nonnegative machine-sized domains (interval width at most 100,000), while exact values use growable limbs. Some reverse modes of list and arithmetic primitives can remain unresolved. Deep or unbounded recursion may exhaust resources. The solver is tested against examples, with no claim of full equivalence or formal correctness.
