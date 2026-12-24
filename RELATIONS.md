# Relational programs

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

This prints `pair(1, 4)` and `pair(2, 3)`. Names in a clause denote logic variables. Each bare underscore is fresh. Repeated names share a binding. Facts and multiple clauses use `defrel`. Goals inside a body are conjoined and separated by whitespace, commas or semicolons. Use `#` for comments.

- `query` requests the first ground solution. `query all` enumerates derivations in depth-first order. The solver may use a smallest-domain-first ordering. Distinct derivations can yield the same answer.
- Lists support nested patterns and `[head | tail]`. Strings are lists of Unicode scalar values, with literal backslashes. `?a` denotes an ASCII code. The prelude supplies each, map, append, concat, split, chunk and absent. Calls in argument position can represent partially applied relations.
- Primitive constraints include natural, comparisons, between, label, mod, one-based nth, length, array, column, boxes, all_distinct and permutation. The solver can infer rectangular dimensions from a supplied array, excludes used values from finite domains and propagates hidden singles in permutation groups.
- Arithmetic supports signed addition, subtraction, multiplication, Euclidean quotient and remainder, nonnegative powers, and reified numeric equality. The solver can invert sums, differences, products with a known factor and repeated-variable squares. It accelerates the exact guarded two-base additive recurrence and its modular variant by matrix powering. This rewrite is structural and independent of the relation name.
- `--witness` prints ground user-relation calls and their source lines for the selected derivation. For accelerated calls the diagnostic trace shows the resulting fact and the recursive rule. Use [certificate checking](LF.md) for replayable proofs.
- `--steps N` sets the search budget per query (default one million steps). `no_answer` indicates exhausted failed branches. `unresolved` indicates a nonground answer or residual constraints the solver could not discharge. `budget_exhausted` indicates a stopped search. Parse errors and missing relations exit with status 2. Use trusted programs. A single step can allocate substantial memory or perform expensive arithmetic.

## Inline arithmetic and sharing

Arithmetic in arguments, patterns, lists, callback captures and queries is lowered to local equations in A-normal form. A temporary can receive a finite domain or be solved backwards. Here are two examples.

```
defrel shifted(x) do between(2,4,x+1) end
defrel square_after_shift(x) do (x+1)*(x+1) = 9 end

query all shifted(_)
query square_after_shift(_)
```

The answers are 1, 2 and 3 for the first query and 2 for the second. With `--anf`, Clank prints the templates and stops before solving. The square template contains one addition used twice.

```
square_after_shift(%0)
  %2 := +(%0, 1)
  %5 := *(%2, %2)
  =(%5, 9)
```

`:=` names a computed value. `=` at goal level unifies its arguments. IDs are local to a clause or query and can change after edits. Hash-consing uses the operator and ordered operand IDs, interning constants by value. Each invocation gets fresh mutable bindings. Each temporary adds a solver slot.

Computed values can be negative. For a bounded input, the solver can enumerate that domain before applying the principal square inverse to a computed operand. In particular, both 2 and 8 solve `between(0,10,x) (x-5)**2 = 9`. On an unbounded input the square inverse chooses the nonnegative root. Extra normalization steps may affect a very tight step budget.

Enumeration uses nonnegative machine-sized bounds with an interval width of at most 100,000. Exact arithmetic uses growable limbs.
