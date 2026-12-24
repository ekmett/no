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

## Bounded arithmetic STARK

Use public data. Both STARK backends expose witness information.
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
