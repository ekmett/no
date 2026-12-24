# Search in Clank

## Executable signatures

A `.clank` file can mix LF declarations, definitions and commands.

```
square : Nat -> Nat -> type.
sq : pi (0 n : Nat). square n (mul n n).
twelve = sq 12.
%check twelve : square 12 144.
%query square _ 144.
```

The query prints `square 12 144`. Run with `--proof` to reconstruct and
check evidence. A successful run prints a command you can replay after the
declarations.

```
%check (sq 12) : (square 12 144).
```

The solver indexes first-order constructor types by their conclusion. A
named `pi` binder supplies a fresh parameter. Each arrow adds a premise to
solve from left to right. When used as a search parameter, a `Nat` must
resolve to a nonnegative integer. The solver can invert multiplication by
a known factor and find a nonnegative square root. The checker validates
the result against the declared type. Higher-order LF terms remain
available for explicit checking.

## Sudoku three ways

Each example solves the same 17-clue puzzle.

| Example | Representation | Run |
| --- | --- | --- |
| [Lists](examples/list-sudoku.clank) | Nested literals and a shared constraint on every row, column and box | `clank examples/list-sudoku.clank` |
| [Scalars](examples/sudoku.clank) | One LF judgment with 81 natural arguments | `clank --proof examples/sudoku.clank` |
| [Vectors](examples/vector-sudoku.clank) | One board of type `vec 9 (vec 9 Nat)` | `clank --proof examples/vector-sudoku.clank` |

The list version uses a search rule and returns a nested list. The scalar
and vector versions use checked constructors and can emit replayable LF
certificates.

[Layout relations](examples/layout.clank) implements the same grouping in
Clank. `peel` collects the first cell of every row and the remaining rows.
`columns` repeats that step. `blocks` splits the grid into bands and
transposes chunks inside each band. The example uses distinct names so
the tests can compare these definitions with the native `column` and
`boxes` operations.

## Scalar Sudoku

[The 17-clue example](examples/sudoku.clank) defines `Perm9` in Clank.
Every argument has a strict lower and upper bound. The remaining
36 comparisons exclude equality for each pair. The same construction
works for a smaller row.

```
triple : Nat -> Nat -> Nat -> type = fn a b c =>
  LT 0 a & LT a 4 & LT 0 b & LT b 4 & LT 0 c & LT c 4 &
  NE a b & NE a c & NE b c.
%query triple 1 _ 3.
```

The solver returns `triple 1 2 3`. The LF checker unfolds the definition
and checks the arithmetic when given `decide`. At load time the
[specializer](JIT.md) can replace this collection of constraints with
a single propagator for search.

The grid constructor binds 81 naturals. Each cell occurs in three premises,
one for its row, one for its column and one for its box. The output order
is row-major. Run `clank --proof examples/sudoku.clank` to check the grid
derivation with all 27 premises.

## Constraint rules

`%rule` adds a search clause. It has a label, zero or more premises, and a
conclusion. `?x` is a named logic variable. Each `_` is fresh. Plain names
refer to constants or predicates. Use parentheses for nested applications
and arithmetic arguments. `#` starts a comment.

```
%rule bounds :
  between 1 4 ?a -> between 1 4 ?b ->
  ?a + ?b = 5 -> ?a < ?b -> pair ?a ?b.
%query all pair _ _.
```

This yields `pair 1 4` and `pair 2 3`. Search clauses have no authority to
introduce LF assumptions. Use `--certify` with a trusted signature to check
[evidence produced by rules](LF.md#producing-certificates).

- `%query` requests one ground answer. `%query all` enumerates derivations
  depth first. Distinct derivations can produce identical answers.
  [Propagation can change the first answer](JIT.md#what-can-change).
- Lists support nested patterns and `[?head | ?tail]`. Double-quoted strings
  are lists of Unicode scalar values. The [prelude](src/prelude.rs) defines
  `each`, `map`, `append`, `concat`, `split`, `chunk` and `absent`.
- [Structured queries](examples/structured.clank) use list and tree patterns.
  [Generic grids](examples/grids.clank) use lists and partial applications.
- Arithmetic supports signed intermediates, Euclidean division and remainder,
  nonnegative powers and reified numeric equality. A guarded pair of additive
  recurrence calls can be accelerated by matrix powering.
- `--witness` displays ground calls and their source lines. `--steps N`
  bounds search steps per query. The default is one million.
- `no_answer` means the explored branches failed. `unresolved` indicates
  residual constraints or an incomplete answer. `budget_exhausted` means
  the search stopped early. Each of these is a search outcome. Only checked
  evidence establishes a refutation.

## Arithmetic sharing

```
%rule shift : between 2 4 (?x + 1) -> shifted ?x.
%rule square : (?x + 1) * (?x + 1) = 9 -> square_after_shift ?x.
%query all shifted _.
%query square_after_shift _.
```

The first query returns 1, 2 and 3. The second returns 2. Use `--anf` to
inspect the local equations. Both inputs to the multiplication share one
addition. The numerical IDs are local to a clause.

```
square_after_shift %0
  %2 := (+ %0 1)
  %5 := (* %2 %2)
  (= %5 9)
```

A bounded input can be enumerated before taking an inverse square. Both
2 and 8 solve `between 0 10 ?x -> (?x-5)**2 = 9`. Unbounded square
inversion picks the nonnegative root. Enumeration uses nonnegative
machine-sized bounds with interval width at most 100,000. Exact arithmetic
uses growable limbs.
