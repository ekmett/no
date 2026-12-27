# Search in No

## Executable signatures

A `.no` file can mix LF declarations, definitions and commands.

```
square : nat -> nat -> type
sq : 0 n : nat. square n (mul n n)
twelve = sq 12
%check twelve : square 12 144
%query square _ 144
```

The query prints `square 12 144`. Ordinary search on a declared LF
predicate reconstructs and checks evidence before printing each answer,
including enumeration and decoded draws. Run with `--proof` to export
the evidence and replay it against the original source in a fresh kernel. A successful run prints a command you can replay after the
declarations.

```
%check (sq 12) : (square 12 144)
```

The solver indexes first-order constructor types by their conclusion. A
named binder such as `0 n : nat.` supplies a fresh parameter.
Anonymous arrows add premises to solve from left to right. A `nat` search
parameter must resolve to a nonnegative integer. The solver can invert
multiplication by a known factor and find a nonnegative square root.
The checker validates the result against the declared type. Higher-order LF
terms remain available for explicit checking.

The [inverse example](examples/inverse.no) uses naturals for `square`
and signed integers for `affine`. Solving `3a + 7 = −2` gives `a = −3`.
An output of 44 has no integral preimage.

The same file defines Euclidean division by ordinary LF comparisons.
In `divide n d q r` the dividend and quotient are signed. The divisor and
remainder are natural, with `d > 0`, `r < d` and `q·d + r = n`. For example,
`%query divide (-7) 3 _ _` returns `divide (-7) 3 (-3) 2`.

For known `n` and `d > 1`, ordinary search sees that `n − r` must be a
multiple of `d`. The [product check](src/affine.rs) finds the unique
[residue](src/integer_domain.rs) in `0 ≤ r < d`. Exact multiplication
inversion gives `q` without trying every remainder. For `d = 1` the
bounds already fix `r = 0`. The LF checker verifies the original
comparisons and equation in either case.

### Finding erased proof arguments

An erased parameter can still be required by the evidence. For example,

```
token : type
tick : token
tock : token
p : nat -> type
yes : p 1
hidden : 0 x : token. p 2
%query all p _
```

Search returns `p 1` once and `p 2` twice, with proofs `hidden tick`
and `hidden tock` for the second result. The two proof paths use the
same labels and weights as a `token -> p 2` premise. `--draw-answers`
groups them under one key. Another named proof supplies another
choice even when its definition unfolds to `tick`. The two projections
of `both : token & token` supply separate private proofs `fst both` and
`snd both` under the same weight label `both`. The neutral operand
check still requires complete coverage by nullary facts.

After ordinary unification and premises finish, search can fill a free
explicit or implicit parameter of quantity zero. It follows links so
that shared parameters make one choice. An already determined argument
spends no bits. The domain must reduce to a visible, unindexed rigid
family. Its active proofs can be facts or rules whose only arguments
are independent arrow premises in the same fragment. For example,
`wrap : token -> ticket` gives `wrap tick` and `wrap tock` as possible
values of a private ticket. Search checks the premise families of each
active rule before using ordinary premise search. It checks each family
once per split and charges each term and edge of the proof it actually
builds. Repeated premises can still produce an exponentially large proof.

With `tick : token` followed by `next : token -> token`, the private
ticket can contain `wrap tick`, `wrap (next tick)`, and so on.
Each further application needs its own paid choice and search work.
The proof must fit the existing answer depth limit, including its
position inside any enclosing proof or query term. A deeper suffix
stays `unresolved`.

A rule with an unavailable premise or an unsupported argument retains
its own interval alongside known alternatives. For example, a missing
numeric argument does not prevent selecting `tick` under `wrap`.
When the active family cannot be identified completely, the branch
remains `unresolved`. Any such interval prevents `--draw-answers`
from returning a partial table.

### Implicit arguments in typed queries

Each omitted implicit argument of a first-order application behaves like
a fresh `_`. For example, use the [tree zip signature](examples/tree-zip.no)
with the following query.

```
%query zip (branch (leaf red) (leaf blue)) (branch (leaf blue) (leaf red)) _
```

The result contains `join {tip} {tip} (cell red blue) (cell blue red)`.
Supply the outer shape with `zip {fork tip tip}` or either child shape
with `branch {tip} {tip}`. A complete positional argument list also
works, as in `branch tip tip (leaf red) (leaf blue)`. A named explicit
parameter still needs an argument at quantity zero.

The declared result of a nested constructor can force a written
variable or an omitted erased index, even when the chosen rule
accepts any inhabitant of its domain.
For example, `stop : path zero` supplies the omitted index in
`step stop` when `step : {0 n : length}. path n -> path (more n)`.
Search records the equation at that occurrence, and carries it through
later choices. It descends only through matching free constructors.
The LF checker compares committed arguments by conversion, so a clause
can retain a visible alias for `zero`. An index used only under a
constant function remains undetermined unless another equation fixes it.

For example, if `b : item last` and `pick : (0 k : key) -> item k -> type`,
then `%query pick _ b` requires `k = last`. When a rule chooses an
index first, search compares the selected domain with the operand’s
type by LF conversion. An incompatible choice fails at its original
decoder address. An index supplied by a private declaration still
needs a visible spelling to appear in the answer.

A repeated query variable must have one LF type. When its type depends
on a selected argument, search reads the aligned declaration at each
occurrence and compares the types by LF conversion. A rigid clash
rejects just that alternative and leaves its decoder interval in place.
If the type is still open the check can suspend. Written conflicting
types still reach normal LF diagnostics. This check concerns LF
arguments. A calculation uses its own input assignment and signedness
rules.

First-order matching also compares transparent data definitions by
their checked results. For example, a clause with `paint hot` can
match `paint red` when `hot : color = red`. Both alternatives keep
their original decoder addresses. A free output can still display
`hot`, and a pinned input keeps the spelling written in the query.

Search projects a data definition on distinct symbolic arguments.
For `diag : color -> color = x => pair x x`, both fields must agree.
For `erase : color -> color = x => red`, matching `erase X` against
`erase blue` leaves `X` unconstrained. A later field can determine it.
Reduction uses the LF document allowance. Comparing a projected structure
uses search steps for its nodes and fields. A suspended comparison keeps
those slots until the branch is restored. A child outside first-order
syntax can remain unresolved while a rigid clash elsewhere still rejects
the alternative. The original goal and evidence must pass LF replay.

A case expression may need an argument that only a later field or
premise determines. Search suspends that comparison and retries it
after a binding changes. For example, if `swap` exchanges red and blue,
`gate (swap X) X` can match `gate red blue`. Search checks the two
closed sides by LF conversion. If one side contains a constructor
pattern, a computed field can bind its variables.

Each retry borrows the search allowance and discards its temporary
LF terms. A failed alternative cannot supply a binding to its sibling.
The retry adds no decoder choice and leaves the original proof check
intact. A call that still needs a subject can remain unresolved.

If a case still needs a subject, search can sometimes infer it.

```
%data color : type where
  red : color
  blue : color

swap : color -> color = x => case x of
  red => blue
  blue => red

gate : color -> type
ok : gate red
%query all gate (swap X)
```

The answer is `gate (swap blue)`. The case must compute to match
the rigid constant `red`. Its subject must therefore reduce to one
of the constructors registered for that eliminator. An opaque
`u : color` can inhabit the type, but `swap u` stays stuck. Against
another stuck term such as `swap u`, that reasoning would fail
because `X = u` could work. Search leaves that comparison unresolved.

At a stalled comparison this split requires every registered
constructor to be visible, active and taking no arguments.
Search follows aliases and links to the demanded wire. Each branch
binds it once, in declaration order, and retries every obligation.
This covers the possible values up to LF conversion. A second spelling
of `blue` introduces no new branch. If both cases return `red`, both
inputs survive. Distinct proof choices still have separate addresses.

Existing choices retain their intervals. The new value choices divide
a previously unresolved interval uniformly, including failed branches.
Weights on proof labels do not weight these values. In this example
`--bits 0` fails in the lower half and `--bits 1` succeeds in the upper
half. The scan of delayed jobs, links, clauses and constructor positions
uses the search allowance. A cutoff leaves the search incomplete.

For indexed families, the result indices constrain every occurrence of
the chosen subject. For example, these three positions occupy equal
intervals.

```
zero : nat = add 0 0
%data pair : nat -> nat -> type where
  xx : pair 0 zero
  xy : pair 0 1
  yy : pair 1 1
methods : nat & (nat & nat) = <7,<7,7>>
ask : nat -> type
valid : ask 7
%query all ask (pair_case {nat} {I} {I} X methods)
```

The shared index admits `xx` at zero and `yy` at one. The middle
interval still selects `xy`, but its indices disagree and it fails.
With two independent indices all three choices can succeed.

On each indexed branch, search inspects the typed argument positions
that use the subject, including list elements. It compares closed
indices by LF conversion and can obtain equations for open parameters
under matching rigid heads. The equations share the original argument
slots. After they run, search rechecks the resulting domains against
the declared constructor type. An unsupported open computation can
leave the branch unresolved. This work uses the same search allowance.

Omission applies at the query head and at fields with a known first-order
domain. If the domain depends on an earlier argument, search checks
that argument when it needs to determine the domain's shape. A list
literal passes the expected element type to each item, including through
type aliases and nested lists.

```
%use lists
box : type
pack : {0 i : nat}. nat -> box
p : 0 a : type. list a -> type
ok : p box [pack {1} 3]
%query p box [pack 3]
```

The first argument fixes the element type to `box`, so `pack 3` matches
`pack {1} 3`. At a function type such as `nat -> box`, the same prefix
means `pack {3}`. An unknown domain also keeps the positional meaning.
If recovering the type requires a term beyond the LF checker's depth
bound, search reports that it cannot infer the missing arguments.
Supplying the full application avoids that inference.
Braces identify a supplied implicit parameter. Search-only predicates
retain their original positional syntax.

A named callback can also determine omitted type arguments. For example,

```
%use relations
plus : nat -> nat -> nat -> type
plusI : 0 k x : nat. plus k x (add k x)
%query map [1,2,3] (plus 10) _
```

The remaining type of `plus 10` is `nat -> nat -> type`. Matching it
against the callback domain of `map` fixes both element types, even
for empty lists. Search returns `map {nat} {nat} [1, 2, 3] (plus 10) [11, 12, 13]`.
Written type arguments keep their spelling. Inference requires a
closed match of the remaining products, including grades, with all
inferred arguments expressible in the caller's scope. The LF checker
still checks the complete application. Bare numerals alone do not fix
an element type, so `append [1] [2] _` needs a type such as `{nat}`.

### Predicate aliases

A checked predicate can fix, reorder or repeat arguments of a rigid
relation. For example, both queries below find `1` and `2` in that order.

```
color : type
red : color
gate : color -> nat -> type
take : nat -> type = n => gate red n
one : gate red 1
two : take 2
%query all take _
%query all gate red _
```

Both spellings use one list of active constructors in source order.
Each constructor keeps its label, weight and proof arguments. The alias
itself adds no choice. A newly reachable constructor can change an old
bit address, just as adding it directly to the underlying relation would.
Evidence uses the original query and the actual constructor. A checked
predicate called from a `%rule` uses the same list, while legacy data
comparison stays structural. Search-only rules cannot define LF aliases.

Both signatures may have first-order arguments whose types depend on
earlier inputs. For example, `via : {0 k : key} -> item k -> type = k x =>
pick k x` shares the clauses of `pick`. Each dependent domain must
reduce to a rigid family such as `item k`. Each dependent argument
of the alias must survive as a whole field in the reduced call.
An argument used only inside another call could disappear on reduction.

A forwarded call pays for each field and each new constant
slot. A closed call can use a sealed constraint to reject a contradiction.
Success still needs the original clauses. Extending a helper through an
alias disables any specialization that relies on its original rules.
Arithmetic decisions keep their own `decide` branches.

For a delayed implicit argument, each constructor supplies its own type
information. Search reads that information in the caller's argument
order. If an input occurs twice, a closed occurrence can supply a type
that the other leaves unknown. Both fields must still match. Replay
checks the actual claim against the original spelling.

Importing a module alone does not open its clauses. An unavailable target,
an erased input or a missing per-clause alignment can leave search
`unresolved`. Decoding refuses incomplete coverage.

### Scalar arguments

Direct scalar indices can be bare names. For `one = 1` and
`a : p one 1`, both `%query p 1 1` and `%query p X X` can use `a`.
Search compares closed values in the checked signature. It can display
a visible name for a free coordinate and supply a numeral in the proof.
An opaque constant supplies no numeral.

If a fixed argument names a visible scalar, the certificate keeps
that name even when another argument uses it in a calculation. Given
`n : nat = 2` and `a : p 2 3`, the query `%query p n (add 1 n)` produces
`%check a : (p n 3)`. The earlier numeric claim `%check a : (p 2 3)`
also checks, but records a different graph.

When a public constructor refers directly to a private constant, only
its checked type can supply that index. A closed scalar can be returned
as a numeral. A private opaque index left in the answer makes it
`unresolved`. The private name remains unavailable to the caller.

Search can unify a query with a constructor even when the input has the
wrong type. For example a constructor of `q X` with `X : A` cannot
justify `q 7` for an abstract type `A`. The checker rejects such a result.
Computed arguments have an additional [source obligation](#checking-computed-arguments).
A search-only predicate has no corresponding LF judgment and its answers
carry no proof claim.

For a direct scalar family, first-order enumeration keeps the known
indices of a clause even if it cannot run every premise. For example,
given `ok : p 1` and `other : (nat -o nat) -> p 2`, the query
`%query all p 1` excludes the second clause by its index. For
`%query all p _` the same clause remains possible. Enumeration prints
`p 1` and `unresolved`, and `--draw-answers` cannot return a draw.
The LF checker can still verify `%check other (x => x) : p 2`.

### Checking computed arguments

```
p : nat -> nat -> type
a : p 3 4
%query p (X+1) (X*X)
```

The ground LF judgment alone would lose the connection between the two
arguments. For this query `--proof` supplies the following certificate.

```
%check a : (p 3 4)
%inputs 2
```

`%inputs` belongs to the preceding query certificate. It gives one
integer for every source variable used directly as an arithmetic
operand, in order of first occurrence in the query. Each `_` is fresh.
A repeated variable gets one value, including when it also appears
directly in the answer.
A calculation with no arithmetic inputs needs only `%check`.

The [checker](src/core/frontend/computed.rs) replays definitions from
the source, evaluates numeric operands exactly and compares each public
result with the checked LF claim. Here it checks both `2+1 = 3` and
`2*2 = 4`. A visible constant may reduce to a scalar under the checked
signature. An opaque constant cannot be assigned by the certificate.
Explicit signed operations such as `sub` and `int_mul` require an integer
result even at zero. The literal `-0` also has type `int`. A bare `0` can
be a natural or widen to an integer with `of_nat`. A comparison such as
`lt ((z+0)*1) 1` uses `int_lt` when `z : int`, even if `z` reduces to zero.

A fully applied visible definition with explicit, independent scalar
parameters can contribute a number too. For example, with
[arithmetic](examples/arithmetic.no) open, `%query square (double 8)`
matches `sixteen : square 16`. The answer displays the application.
Replay accepts either that application or its checked value and binds
the graph to the original query. This also works with `double = mul 2`.
The checker uses the document budget to reduce a closed call.

When a scalar definition on formal arguments reduces to arithmetic,
search compares its results through the same equations as an inline
expression. For example, `square (double X)` can determine `X = 8`.
Equal results need not imply equal arguments. If `f x` squares a signed
integer, `p (f 2) (-2)` can satisfy `p (f X) X`. A natural argument
must still be nonnegative even when widened for a signed operation.
An erased input must be fixed elsewhere for a ground answer.

The [projection](src/core/frontend/views/arithmetic.rs) retains the
caller's original slots for display and replay. Search pays for the
equations when expanding a comparison. Suspended equations reuse those
slots until backtracking discards the branch. Unsupported operations
may leave the comparison unresolved.

A closed argument can itself contain arithmetic. In `square (double (4+4))`
replay checks the addition and the application. In a checked comparison
such as `lt (double 1) 3`, the solver can reduce the closed operand and
the kernel checks the original comparison. An opaque operand can leave
the comparison unresolved.

A data application inside arithmetic may need a binding from another
field of the claim. For example, checking `gate X (add (cost X) 1)`
against `gate red 3` requires `cost red` to reduce to 2. If `cost u`
stays neutral, a named proof can still establish the exact LF judgment
`gate u (add (cost u) 1)`. The checker matches the exhibited operations
and their arguments to the original query. Every use of a repeated
variable must agree in type and value. In this example `X` is a data
argument of `cost` and requires no `%inputs` entry. In `add n X`, `X` is
a direct arithmetic input and requires its own entry.

If `gate (add (cost X) 1)` hides the only occurrence of `X`, a numeric
answer alone cannot exhibit its data argument. Search prints the result
and retains the chosen application in the proof, for example
`gate (add (cost red) 1)`. If a constant function leaves that argument
open, search can split a closed domain covered by visible nullary facts.
Otherwise missing evidence leaves the branch unresolved. Two choices
can still have the same public answer.

For `f : {0 a : type}. a -> nat`, the call `f {int} X` fixes the
type of `X` even when its assigned number is positive. With `f X`,
a proof showing `f {int} 2` can supply the omitted type. If the proof
shows only the result and the type is still ambiguous, replay fails.
In a computed operand, `f (sub 3 1)` determines `int` even though the
result of the subtraction is positive. When a later field requires
`int`, an earlier named natural can widen. A repeated query variable
must still have one type at all ordinary argument positions.

Independent numeric calculations continue to check by result.
A neutral application supplies no number for `decide` or for
`--draw-answers`, which requires every calculation to have a value.

The checked signature resolves names before arithmetic lowering. For
example, `reify (2=5)` computes 9 when `reify` is a search primitive.
If the source declares `reify`, a query using that name instead matches
the LF application. This also applies to bare names passed as callbacks.

In the [signed square](examples/signed-square.no), the query
`positiveDigit (X*X)` has two inputs for each of 1, 4 and 9. For
example, `X = −2` and `X = 2` give the same displayed 4. Both are
available to search. Zero has just one square root. A natural input
or an explicit `of_nat` cast rules out a negative input, but an
intermediate can still be negative.

The [inline arithmetic example](examples/inline.no) illustrates both
domains. In `square_after_shift` the input is an integer, so `(x+1)² = 9`
admits −4 and 2. In `two_roots` the input is a natural through 10 and
`sub` computes a signed difference. Both 2 and 8 solve `(x−5)² = 9`.

This corrects an earlier principal-root shortcut for computed query
arguments. A newly available sign can change the first witness, split
a bit address or supply a previously missing answer when another guard
rejects the positive root. `--draw-answers` still groups derivations by
their displayed keys. An untyped rule retains its nonnegative default.

Distinct inputs can justify the same ground answer. For `X*0`, an
explicit value of `X` suffices to check a zero result. If search leaves
`X` unknown, the branch remains unresolved. Replay never searches for
missing operands. [Compiled evidence](LF.md#replaying-compiled-lf-evidence)
records the source definitions and references the supplied operands in
the checked graph.

## Global constraints on lists

[`%use constraints`](src/core/constraints.no) opens the checked list
library and adds ordinary LF judgments on lists of natural numbers.
A variable can occur in different constraints and in arithmetic guards.
For example, [three tasks](examples/assignment.no) need different machines.
The second task cannot use machine 2, and the first needs a lower machine
number than the third.

```no
%use constraints
assignment : list nat -> type
schedule : inDomain 1 4 [X,Y,Z] -o allDifferent [X,Y,Z] -o
  ne Y 2 -o lt X Z -o assignment [X,Y,Z]

%query all assignment [_,_,_]
```

There are nine assignments. Run `no --proof examples/assignment.no`
to obtain a checked derivation of one of them.

| Judgment | Meaning in the bundled signature |
| --- | --- |
| `allDifferent Xs` | No two positions in `Xs` have the same number |
| `atMost K Xs` | Each number occurs in at most `K` positions |
| `inDomain L H Xs` | Each number is between `L` and `H`, inclusive |
| `cardinality Xs N` | The list has exactly `N` elements |
| `permutation N Xs` | The list contains each number from 1 through `N` exactly once |

For example, `atMost 2 [A,B,A,C]` allows two games per date. The two
occurrences of `A` fill that date, so `B` and `C` must differ from `A`
but can agree with each other. The proof checks each head against its
suffix without assigning labels to slots. Zero capacity admits only
the empty list. Capacity one gives the same relation as `allDifferent`.
Neither judgment restricts the range of dates. Use `inDomain` to do so.

`permutation` combines `cardinality`, `inDomain` and `allDifferent`.
The cardinality proof counts up from zero and
checks the upper bound before recurring. A known size can thus fill an
open tail. For example, `%query all permutation 3 [2|Xs]` gives
`[2,1,3]` and `[2,3,1]`. With both the size and tail open the search
can be unbounded.

The evidence consists of constructor applications and arithmetic
decisions. As with other LF relations, an additional declaration can
supply new proofs, including proofs of a helper such as `apart`.
Open the library explicitly in each file that needs its names.

### A first answer without a deadline

When finite choices run out, ordinary typed search can try fresh dates
for the remaining variables in closed, specialized `allDifferent` and
`atMost` lists. For example, `%query atMost 2 [X,X,7,7]` can use
one date other than 7 for both occurrences of `X`. The trial accepts
natural guards, literal lower bounds and exclusions on those variables.
It needs a known capacity and every other argument must already close.

[Completion](src/solver/completion.rs) picks distinct naturals above the
pins and guard literals, once per shared variable. The original list
still counts every occurrence. Search replays the constructors and
checks the original query. A failed trial restores the branch, including
when the local renderer cannot express a proof within its depth limit.
LF errors still propagate. Inspection, link traversal, argument checks
and wide arithmetic spend the same search budget across attempts.
Exhaustion can still interrupt replay.

A single witness gives no upper bound. Enumeration, bit walks, draws,
ordered assignments and `--certify` keep their original choices.

### Checking delayed guards before another choice

Ordinary depth-first search can revisit a delayed disequality, distinctness
or capacity check before branching over clauses or lookup positions. For example,
two earlier lookups can assign the same crew to two jobs in one shift.
The [guard check](src/solver/wake.rs) can reject that prefix before trying
the bids for a later shift. It never binds a wire or discharges a premise.
Decoder walks, ordered assignment callbacks and answer censuses keep their
original choices.

For `atMost K`, the check needs `K + 1` equal numbers or occurrences of
the same free wire. Distinctness uses the same check with limit one.
When a row has only free wires, assigning a number to one wire preserves
its multiplicity. The next assignment can match that number. A link can
also merge several occurrences, so it requires a fresh check. Each saved
branch remembers which rows may already have a number.

As with a ground contradiction, a rejected prefix can skip runtime errors
in later alternatives. Reachable calls still report errors, and LF name
resolution still checks the whole source.

One reader bit represents one of the first 64 delayed jobs. The index
uses 64 buckets, so different slot numbers can wake the same job. Every
rejection requires a fresh comparison of the current operands. Each DFS
save shares its reader table until a write, then restores it with the
delayed queue and undo log. A table holds 64 masks, one slot bound and
one active mask. The existing suspension limit bounds the number of
live copies.

Each probe charges for the edit suffix, newly inspected jobs, list cells,
link traversal and pair comparisons. Copying or initializing a table
costs 64 steps. The edit scan and each job inspection are individually
limited to 64 steps. Exceeding either limit disables further probes on
that queue until ordinary search revisits it or restores a sibling.

## Interacting permutations

In the following edge colouring, each variable names an edge and each
permutation lists the edges meeting at one vertex.

```no
%use constraints
colours : list nat -> type
paint : permutation 3 [A,B,C] -o permutation 3 [A,D,E] -o
        permutation 3 [B,D,F] -o permutation 3 [C,E,F] -o
        colours [A,B,C,D,E,F]
%query colours _
```

Ordinary first-answer search can try [exact cover](src/solver/cover.rs)
once, when propagation first stalls. Each permutation must be a closed
list of at most 64 cells. The solver tries the matrix only when nontrivial
groups have more free occurrences than distinct free variables. Open lists
and delayed structural goals stay with ordinary search.

A row assigns one value to a free variable. It covers that variable and
the missing value in each permutation where it occurs. Each of these
primary columns must be covered exactly once.

For a checked first answer, a closed `allDifferent` or `atMost 1` list
can share those same variables. For example, two matches that require the
same crew must use different dates, but the crew can have a day off.
Repeated variables or pins already violate either constraint. Remove
occupied values from the candidates of every member, intersecting all
unary bounds and exclusions first. Add an optional column for each
remaining value available to two or more members of the list. Selecting
a row removes all competitors in that column. No row has to use it.
Values available to at most one member cannot cause a conflict.

Every solution selects compatible rows. With extra scalar goals a
completed search finding no cover can still reject the branch. A cover
that omits a guard can never supply bindings. Positive resource proposals
require every free member to be a permutation variable and every remaining
guard to be a natural guard or a literal `lt` or `ne` comparison represented
in its domain. Without resources the original proposal allows only
permutations and their natural guards.

Search chooses a smallest live primary column. Among tied variables it
prefers those in more lists with a possible conflict on that variable.
This can change the first solution. The ordinary solver replays the
bindings and checks all remaining obligations, including the original
LF constructors. A stalled or rejected proposal restores the previous
branch. Enumeration, decoder paths and ordered assignment callbacks
retain their original choices.

The attempt can visit at most as many matrix entries as there are remaining
search steps. Setup (including representative lookups, list and domain
scans, wire sorting and row construction), column scans, row selection,
removals and restorations consume that allowance. Each started batch
the size of one scan of the
delayed permutation cells and natural guards costs one search step, even
if interrupted. Replay pays the usual goal costs. Only a completed search
of the matrix can reject the branch for lack of a cover.

## Sudoku three ways

Each example solves the same 17-clue puzzle.

| Example | Representation | Run |
| --- | --- | --- |
| [Lists](examples/list-sudoku.no) | Nested literals and a shared constraint on every row, column and box | `no --proof examples/list-sudoku.no` |
| [Scalars](examples/sudoku.no) | One LF judgment with 81 natural arguments | `no --proof examples/sudoku.no` |
| [Vectors](examples/vector-sudoku.no) | One board of type `vec 9 (vec 9 nat)` | `no --proof examples/vector-sudoku.no` |

All three can emit replayable LF certificates. The list example uses
`%use lists` and ordinary LF declarations for the layout, permutation
and traversal judgments. Its final constructor reads

```
board : {Rows Cols Blocks} ->
  column Rows Cols ->
  boxes 3 Rows Blocks ->
  each Rows (permutation 9) ->
  each Cols (permutation 9) ->
  each Blocks (permutation 9) ->
  sudoku Rows
```

The three named parameters infer as `grid`. They are implicit and erased.
Here `{Rows Cols Blocks} ->` can be left out because the first occurrence
order is the same. The constructor also accepts the fully written
telescope `{0 Rows : grid, 0 Cols : grid, 0 Blocks : grid}` before the dot.
To inhabit `sudoku rows`, instantiate `board` with the three grids and
supply five derivations. Search runs that rule backwards. It uses
`columnCons` nine times, `boxes3` once and `eachCons` 27 times. The 27
applications of `perm9_intro` each supply a checked `decide` term for `perm9`.

```sh
no --proof examples/list-sudoku.no > grid.proof
no --verify-proof grid.proof examples/list-sudoku.no
```

The replay checker matches every given clue and checks every premise.
It does not solve the puzzle again. The signature specializes the layout
to nine rows and three-by-three boxes.
[The Lean model](formal/Board.lean) proves that the independent grid
check accepts exactly when the five premises have derivations and
the given clues match. Clues constrain the query separately from `board`.

The [layout example](examples/layout.no) imports the checked
[grid_layout relations](examples/grid_layout.no). It opens the module and
activates `%use relations` for its callbacks. Answers display qualified
names such as `grid_layout::columns`. The polymorphic `transpose` relation
peels one cell from every row until all rows are empty. A ragged matrix
cannot reach that base case. Empty input and a list of empty rows both
give an empty transpose, so the latter alone does not determine a height.

`groups {A} 0 N W Xs Parts` splits `Xs` into exactly `N` lists of width
`W`. Counting up bounds the recursion when constructing `Xs` from
`Parts`. For positive `B`, `blocks` uses this relation to form `B` bands
of `B` rows and to split each row into `B` chunks of `B` cells.
It transposes each band of chunks and flattens each box. Thus the
grid must have `B²` rows and columns, and repeated cells keep their
original identities.

The [tests](tests/check.py) compare both operations with the native
`column` and `boxes` operations. They also apply the checked permutation
constraints to the rows, columns and boxes of the same 17-clue puzzle.
Use `--proof-graph` for that larger derivation. Repeated lists in the
expanded text can exhaust the LF budget even when the graph replays.

### A checked board for any box size

Run `no examples/grids.no` for one 4×4 board or
`no --proof-graph examples/grids.no` for replayable evidence.
The [example](examples/grids.no) uses `sudoku Rows B`, where `B` is
the side length of a box. The layout fixes every row, column and box
to `B²` cells. A permutation proof for each row puts every cell in
`1..B²`, so the columns and boxes need only `allDifferent`.
These are ordinary LF premises. Adding a proof of `allDifferent`
can change which boards the signature accepts.

To enumerate all 288 boards, replace the example’s final query with
`%query all sudoku _ 2`. Each answer gets its own check. For a
larger puzzle, supply the clues in `Rows` and leave gaps as `_`.
The [grid measurements](benchmarks/README.md#checked-grids) cover
the cost of enumeration and the limits on larger proofs.

## Scalar Sudoku

[The 17-clue example](examples/sudoku.no) defines `perm9` in No.
Every argument has a strict lower and upper bound. The remaining
36 comparisons exclude equality for each pair. The same construction
works for a smaller row.

```
triple : nat -> nat -> nat -> type = a b c =>
  lt 0 a & lt a 4 & lt 0 b & lt b 4 & lt 0 c & lt c 4 &
  ne a b & ne a c & ne b c
%query triple 1 _ 3
```

The solver returns `triple 1 2 3`. The LF checker unfolds the definition
and checks the arithmetic when given `decide`. At load time the
[specializer](JIT.md) can replace this collection of constraints with
a single propagator for search.

The grid constructor binds 81 naturals. Each cell occurs in three premises,
one for its row, one for its column and one for its box. The output order
is row-major. Run `no --proof examples/sudoku.no` to check the grid
derivation with all 27 premises.

## Arithmetic judgments

[The triangle](examples/pythagoras.no) is a transparent LF family.
`not (ne x y)` refutes disequality. `not (lt y x)` expresses x ≤ y.
The ground decision procedure checks these claims against exact naturals.

```
triple : nat -> nat -> nat -> type = a b c =>
  not (lt a 1) & not (lt 24 a) &
  not (lt b 1) & not (lt 24 b) &
  lt a b & not (ne (add (mul a a) (mul b b)) (mul c c))

%query triple _ _ 25
```

`--proof` emits `%check decide : (triple 7 24 25)`. Asking for all
answers also gives `triple 15 20 25`. The same definition exports a
[bounded arithmetic plan](PROOFS.md#supported-arithmetic). The LF claim
uses unrestricted naturals and the exported claim bounds every wire.
The [Lean equivalence](formal/Judgment.lean) shows the two agree for
this particular hypotenuse at every supported width.

Typed constructors can use the same arithmetic comparisons as premises.
For example,

```
square : nat -> type
make : 0 x : nat, 0 y : nat.
  (lt x 4 & not (ne (mul x x) y)) -> square y
%query all square _
```

The answers are the squares of 0 through 3. Each proof supplies one
`decide` for the entire conjunction. Search uses atomic `lt` and `ne`
comparisons and their complements to propagate bounds. A negated
conjunction stays one decision until its operands have numeric values.
For example, `not (lt x 3 & ne x 4)` holds once at `x = 4`, even
though both comparisons are false. The checker requires both sides to
be decidable. An opaque operand can leave a branch unresolved even
when the other comparison is false. Failure to derive an arbitrary
proposition supplies no evidence for its negation.

An arithmetic definition can be used before its input is known.

```
inc = add 1
small : nat -> type
intro : lt (inc X) 3 -o small X
%query all small _
```

The answers are `small 0` and `small 1`, just as for `lt (add 1 X) 3`.
The same input can occur in a list or be fixed by a later premise.
Search compares computed values while retaining the original inputs
and their sorts. Equal results can have distinct preimages. If a guard
needs a number computed by case analysis, search can try the visible
constructors of a finite enumeration and check each resulting value.
An opaque or unsupported computation can still leave a branch unresolved.

Inside a decision, search can unfold a transparent predicate applied
to its arguments, including a predicate with no arguments.
For `small : nat -> type = x => lt x 2`, the guard `small x & lt 0 1`
uses the bound on `x` and takes a single `decide` proof. A direct premise
`small x -> p x` still calls `small` and can also use named proofs.
Aliases such as `p : nat -> type = small` use the same decision when
fully applied. Opaque predicates and unsupported higher-order arguments
can leave a guard unresolved.

Two active decisions can share named proofs. For example,

```
a : nat -> type = x => lt x 2
one : a 1
b : nat -> type = a
two : b 5
%query all b _
```

The answers are `b 1`, `b 0`, `b 1` and `b 5` in declaration order.
The first and last use the named proofs. The two middle answers use
the single decision of `b`, whose weight label remains `b`. This also
applies when both definitions directly spell the same decision.

Search indexes named proofs by the comparison operators and the
ordered structure of their conjunctions and negations. It compares
the corresponding operands of the two checked judgments. For example,

```
a : nat -> type = x => lt x 3
b : nat -> type = y => lt 5 y
first : lt 5 3
second : b 3
%query all a _
```

The last two answers are both `a 5`. They use `first` and `second`
respectively. Both conclusions reduce to `lt 5 3`, even though
`decide` cannot prove that comparison. A direct query for `lt 5 3`
can use the same two proofs. So can a premise such as `lt 5 3 -> p 9`.
The primitive's decision comes first with weight label `lt`, followed
by the matching named constructors in source order. This applies to
`ne`, `int_lt` and `int_ne` as well.

A constructor premise written as a conjunction or a negation can also
use a named proof of that entire judgment. For example,

```
p : nat -> type
hit : (lt X 2 & ne X 4) -> p X
pass : lt 3 2 & ne 3 4
%query all p _
```

The decision gives `p 0` and `p 1`. The proof `hit {3} pass` gives
`p 3`. Search tries one decision, then named proofs in declaration
order. A positive conjunction also admits pairs. If the signature
contains `left : lt 3 2`, the proof `hit {3} <left, decide>` gives
another path to `p 3`. An assumption about the first component alone
cannot establish the second.

Search represents a fully arithmetic proof with a single `decide`.
Every additional pair uses a named proof somewhere in its tree. Search
first tries a named or nested proof on the left with any proof on the
right, then a decision on the left with a named or nested proof on
the right. Both choices use the weight label `pair`. The same argument
slots feed both sides. The LF checker checks the pair at the original
premise with its original grade.

An active declaration of an additive conjunction can also supply
either component. For example,

```
p : nat -> type = x => lt x 2
both : lt 3 2 & ne 3 4
%query all p _
```

The answers are `p 0`, `p 1` and `p 3`. The last proof is `fst both`.
Search follows nested projections left to right and keeps arguments on
the correct side of each projection. For example, `fst (both key)`
applies the declaration first, while `(fst both) key` applies its selected
component. An [application shorthand](LF.md) for the latter elaborates
to the same proof and adds no choice.

Each selection inherits its declaration's weight. If `both : p 3 & p 3`,
`--weight both=3` gives weight 3 to each of `fst both` and `snd both`.
Both paths count toward the same visible key under `--draw-answers`.
Search only projects named declarations. A pair assembled during search
never generates another projection. An opaque operand in a newly
available branch can still leave an arithmetic decision unresolved.

A named proof can expose a whole result by reduction. For example,
`allow : not (not (p 3))` proves `p 3`. A type alias can hide earlier
arguments of the proof or take the target family as a parameter.
Selection keeps the original name and weight. Two ways of exposing
the same application or projection still give one choice.

A type parameter can stand for an entire result. For example,
`any : 0 a : type. a` can prove `p 3` by `any (p 3)`.
Such a result can also occur in a projected component. Search can
still return checked witnesses, but reports incomplete coverage and
declines a finite arithmetic export. A type parameter in an index
of a fixed family, as in `tag a`, leaves unrelated families unchanged.

A proof of `not (A & B)` can use `inl` with evidence of `not A` or
`inr` with evidence of `not B`. These introduction rules also apply to
`A + B`, which abbreviates `not (not A & not B)`. LF conversion cancels
double negation, so `not (not (lt X 2))` has the proof choices and
weights of `lt X 2`. For example,

```
p : nat -> type = x => lt x 5 & not (lt 0 x & ne x 0)
left : not (lt 0 3)
right : not (ne 3 0)
%query all p _
```

The decision proves `p 0` once. Both `<decide, inl left>` and
`<decide, inr right>` prove `p 3`. Search tries the left injection
before the right, with weight labels `inl` and `inr`. Within each
side, named proofs keep their own order and weights. As with pairs,
additional introductions require a named proof somewhere below them.
The arithmetic-only case keeps one decision for the whole judgment.

An injection requires evidence only for its chosen side. A blocked
decision on the whole judgment can still leave the census incomplete.
Search cannot project a component from a negated conjunction. This
arithmetic proof grammar does not attempt general proof search by cut.

Generated bounds and untyped rule guards still check arithmetic.
Bounded arithmetic export declines a predicate when a visible proof
could change its answers, including through a component of a pair.
A literal clash with all visible producers can exclude that component.

A definition such as `b : type = lt 0 1` has one `decide` branch
even though it has no parameters. Other decisions can take data as
inputs. Suppose `cost red` computes to 2 and `p` is defined by
`p : color -> type = x => lt (cost x) 1`. Then `hit : p red`
can supply a proof of `lt 2 1` or of `p blue` if `cost blue` also
computes to 2. The input colors need not be equal. A later premise
can supply the color needed for the computation.

If `u : color` is opaque, `cost u` can remain stuck. An assumption
`h : p u` still proves `lt (cost u) 1`, and a proof declared at that
comparison also proves `p u`. Matching checks the types and compares the
operands by conversion. The separate `decide` branch needs numerical
evidence and can remain unresolved.

For a free color, matching a numeral can try the registered constructors.
Matching a stuck result must also account for opaque subjects and for
methods returning that same result. Search can try a checked finite
family of facts here. Without that coverage it can report `unresolved`.

The original argument slots stay available to all other constraints.
A bound can enumerate inputs erased by multiplication by zero.
A ground input may also match by LF conversion when arithmetic
projection cannot expose the operands. An unsupported open comparison
can leave the search `unresolved`. Decoding retains constructor labels
and positions, including a single `decide` choice per called family.

### Fibonacci by doubling

[The recurrence example](examples/recurrence.no) supplies a positive
index and asks for its Fibonacci number. The judgment `adjacent N P X`
pairs `P = F(N-1)` with `X = F(N)`. The base pair at index 1 is (0, 1).
Squaring the matrix with rows (P, X) and (X, P + X) gives the entries
for the next two cases.

| Index | Previous value | Current value |
| --- | --- | --- |
| 2N | P² + X² | X(2P + X) |
| 2N + 1 | X(2P + X) | (P + X)² + X² |

The half-index premises precede recursion so a known positive index
decreases on each step. Leaving the index free does not give a bounded
enumeration. The `residues` judgment reduces both entries at every step.
Each reduction witnesses a natural quotient Q and checks the equality
to 7919Q + R with R below 7919.

```sh
no --proof-graph examples/recurrence.no > fib.dag
no-check --verify-proof fib.dag examples/recurrence.no
```

The checker verifies all three derivations against the doubling
constructors. The [tests](tests/check.py) compare their answers with
a linear recurrence, including the 6,942-bit value at index 10,000.

### Signed search

An [`int` parameter](LF.md#experimental-signed-integers) can range
across zero. Give it lower and upper bounds to enumerate a finite interval.

```
near : int -> type
point : 0 x : int. lt -3 x -> lt x 2 -> ne x 0 -> near x
%query all near _
```

The answers are `near (-2)`, `near (-1)` and `near 1`. Shifting both
bounds and the excluded value by the same amount shifts every answer
by that amount. For both `nat` and `int`, the [domain](src/integer_domain.rs)
intersects exact bounds and combines exclusions at each shared variable.
Only offsets from the lower bound need to fit in a machine word. Even
`%query all between 18446744073709551615 18446744073709551616 _`
has just two candidates. Enumeration currently requires
`high - low ≤ 100,000` on the inclusive interval before exclusions.

An upper bound alone leaves infinitely many integers below it. If no
other constraint determines the value or bounds the search, the query
returns `unresolved`. A `nat` parameter retains its lower bound of zero
even when used in signed arithmetic.

To relate a natural and its signed image, write the conversion explicitly.
For `both : nat -> int -> type`, the pattern `%query both X (of_nat X)`
uses one natural argument and its widening. Repeating `X` alone would
ask the checker to match a single LF term at two different types.
The [natural `--air` exporter](PROOFS.md#supported-arithmetic) can encode
an exact nonnegative difference `X - Y` in a rule. It rejects a signed
operation such as `sub X Y` even when its result is positive.

## Querying an equation

```
%query Y = 0 - 1
%query [Y,X] = [3,4]
```

The answers are `Y = -1` and `Y = 3, X = 4`. A top-level equality
reports bindings in order of first use. Each underscore is fresh.
An equation nested inside an arithmetic expression still computes its
squared difference. A direct query needs no label or declaration.

An ordinary LF constructor gives a name to evidence. A `%rule` gives
a name to a search clause. Read the last goal as the relation being
defined, and work through the premises from left to right.

## Constraint rules

Use a plain declaration when a rule has an LF type. The declaration
becomes available to search and can appear in a checked derivation.

```
pick : nat -> type
small : pick 10
%query pick _
```

Here `--proof` emits `%check small : (pick 10)`. This is a signature
with a new assumption. The following separate program makes the same
choice during search.

```
%rule small : pick 10
%query pick _
```

Here `pick` is a solver predicate. The query matches `pick 10` and
prints that answer. The label `small` is useful for `--weight small=6`
when there are alternatives. Both forms support weights. Only the first
program declares a term `small`. The second cannot supply a certificate
for `pick 10`.

Use one form per predicate. A search-only rule cannot conclude an LF
name, including `void`, an imported family or a declared `pick`.
Declarations in the opposite order also conflict. A search-only
predicate can call a typed relation as a premise.

[The compiler search](examples/certify.no) carries an evidence term in
an output argument. The LF checker
checks that output in [a separate signature](examples/compiler.no).
This search program cannot extend the signature it is checking against.

`%rule` adds a search clause. It has a label, zero or more premises, and a
conclusion. `X` is a named logic variable. Each `_` is fresh. Lowercase names
refer to constants or predicates. Reusing a variable within one rule or
query requires both occurrences to agree. The next
[aligned declaration](LF.md#layout) starts a fresh scope. Use parentheses
for nested applications and arithmetic arguments. `#` starts a comment.

```
%rule bounds :
  between 1 4 A -> between 1 4 B ->
  A + B = 5 -> A < B -> pair A B
%query all pair _ _
```

This yields `pair 1 4` and `pair 2 3`. Search clauses have no authority to
introduce LF assumptions. Use `--certify` with a trusted signature to check
[evidence produced by rules](LF.md#producing-certificates).

- `%query` requests one ground answer. `%query all` enumerates derivations.
  Distinct derivations can produce identical answers.
  [Propagation can change the first answer](JIT.md#what-can-change).
- Lists support nested patterns and `[Head | Tail]`. Double-quoted strings
  are lists of Unicode scalar values. The [prelude](src/prelude.rs) defines
  `each`, `map`, `append`, `concat`, `split`, `chunk` and `absent`.
- [Structured queries](examples/structured.no) count forks in a tree,
  reduce SK expressions to S or K and reverse lists of any element type.
  The signed relation `squaredGap X Y V` checks the numeric meaning of
  `V = reify (X=Y)`. The `chunks` relation uses [groups](examples/grid_layout.no)
  to infer the number of equal-width parts. A nonempty input requires
  positive width and no partial final group.
- [Generic grids](examples/grids.no) use lists and partial applications.
- Arithmetic supports signed intermediates, Euclidean division and remainder,
  nonnegative powers and reified numeric equality. A guarded pair of additive
  recurrence calls can be accelerated by matrix powering.
- `--witness` displays ground calls and their source lines. `--steps N`
  bounds search steps per query. The default is one million.
- `no_answer` means the explored branches failed. `unresolved` indicates
  residual constraints or an incomplete answer. `budget_exhausted` means
  the search stopped early. Each of these is a search outcome. Only checked
  evidence establishes a refutation.
- The display limit is 128 levels. A ground answer, witness line or
  [certificate](LF.md#producing-certificates) can exceed its output limit
  even when the query itself is shallow. First-answer search can spend
  the remaining budget on another derivation. If none works, it reports
  the depth error. A fixed address, `%query all` and `--draw-answers`
  must report the error without substituting another path or dropping
  the unavailable answer.

Ordinary first-order search [records mutations](src/solver/trail.rs) so each
sibling starts with the same bindings, pending goals and evidence as its
parent had at the choice. Backtracking undoes writes to older heap slots in
reverse order and discards slots and proof records added since the choice.
A pending argument alignment can resize the query itself, so that choice
keeps a full copy. Backtracking never refunds steps. The [decoder](src/checkpoint.rs)
selects one path at a time and keeps its own checkpoints across walks.

### From a scalar query to an assignment

For the [bounded arithmetic fragment](PROOFS.md#supported-arithmetic),
the [scalar graph](src/scalar.rs) records calls, equations and guards
before choosing a search order. Each call binds its own locals to wires.
The query's ordered arguments form the observable boundary. A repeated
argument still names one wire. Two calls can return the same result
while making independent private choices.

The solver proposes values for the free wires. The graph indexes each
wire by the factors that read or constrain it. As values become available,
those factors reconstruct deterministic results and check the original
obligations. Given all free values, a valid extension is unique. Supplying
the choices in another order yields the same record. The proof plan and
record use declaration order, independent of the solver's representatives.

```
%rule step : between 0 1 X -> (65535 + (1-X)) - (1-X) = Y -> step X Y
%query step _ _
```

Both choices give `Y = 65535`. For `X = 0` the intermediate sum reaches
65536. The [witness producer](src/air.rs) for `--air-witness 16` rejects
that candidate and continues with `X = 1`. Every input, intermediate and
output of the selected assignment must fit, even when the observable
answer alone would fit for either choice.

### A first witness for an unbounded natural product

```
flat : nat -> nat -> type = x y => not (ne (mul x y) 0) & ne x 0
%query flat X Y
```

Forcing `Y = 0` leaves infinitely many choices for `X`. Ordinary typed
search and `--air-witness` can try the least permitted value, here 1.
This can also change which answer appears first when some terms in a
sum of products vanish.

The [trial](src/solver/natural.rs) follows an acyclic graph of natural
additions and multiplications. In the absence of order comparisons,
each path must end at a fixed result or a comparison against an excluded
literal. An unused query variable receives no default. The trial checks
the proposed inputs against the original obligations. A failed proposal
leaves other choices available and proves no impossibility. The attempt
and its replay spend the same search budget as those other choices.

This yields one witness without bounding the set of answers. On the
example, `%query all` and `--bits -` still report `unresolved`. Ordered
assignment callbacks, separator enumeration and draws keep their
existing choices.

### Searching through a shared coordinate

In [the overlap example](examples/overlap.no) two tiled layouts cover
the same address `s`. With the shift fixed to 3, the layouts share no
other unknown. Choose the second query argument as the separator.

```sh
no --separator 16 2 examples/overlap.no
```

`--separator BITS ARG FILE` takes one query in the bounded arithmetic
fragment. It enumerates every checked `$values` record even for a query
without `all`. The one-based argument must separate at least two groups
of unknowns in the [factor graph](src/scalar/separator.rs). A literal,
a bound on the argument alone or an already disconnected group cannot
create a split. The graph keeps its original wires even when the local
solvers can identify two coordinates.

Each group [projects](src/scalar/projection.rs) necessary conditions onto
the shared coordinate. The checker replays the narrowing steps by their
original factor indices. Each wire has a bounding interval, a mask of
allowed residues modulo 64 and a list of runs. A value must satisfy all
three. After intersecting constraints, the [reduction](formal/ReducedCover.lean)
clips each run to supported endpoints and discards unused residues. Two
rotations of the mask per run suffice, regardless of the width. If the
last run disappears, the same original factors and pins justify rejecting
the branch before searching its private wires.

A [unit edge](formal/UnitEdge.lean) uses the same signed map as
[ordinary search](src/affine.rs). For example, `S*1=C` gives the
identity. A fixed addend gives a translation and `S+X=K` with fixed
`K` gives a reflection. For two distinct ports the checker moves
the entire cover across the edge, intersects once, then takes the
inverse image of the result. Reflections reverse the runs and the
residue order. The checker keeps both wire IDs, the original factor
and the pins used to establish the fixed operand.

A repeated port must be a fixed point. Thus `A-A=K` requires `K=0`,
while `A+A=K` requires an even `K` and checks whether the midpoint
survives every existing filter on `A`. These conclusions apply to one
factor. Longer paths still use the original graph.

If one operand of a multiplication is fixed at a positive value `k`,
the [inverse transfer](formal/ScaleInverse.lean) admits an input `x`
exactly when the result cover admits `k*x`. Each run gives at most one
input run. The mask checks each input residue against its product, which
also works for even `k`. For `k = 0` only the result needs checking. Both
operand orders retain the pins that fixed the scale and the result cover.

When both factors vary, a result bound can still constrain either
input by [integer division](formal/VariableScale.lean). For example,
`12 ≤ S*Y ≤ 18` with `2 ≤ Y ≤ 7` implies `2 ≤ S ≤ 9`. This leaves
eight separator candidates at any wire width. Exact checking finds
thirteen records, including different choices of `Y` at the same
`S`. If `Y` and the product can both be zero, this direction imposes
no restriction on `S`. A changed pin can therefore turn a short
enumeration back into an unresolved one.

For the overlap example, the reduced interval runs from 3 through 27.
Its mask leaves 3, 11, 19 and 27. Across [32 shifts](tests/separator.py)
the interval, residue and run checks leave 322, 136 and 136 candidates
for complete layouts, or 250, 68 and 68 with one tile missing from each.
In these narrow intervals each address has a distinct residue, so a
missing tile can already change the mask. Wider intervals can still have
excluded addresses that share a residue with a survivor.

For each surviving address, the solver checks the guards and joins the
components' assignments by Cartesian product. It reuses assignments of
disconnected groups. Every result must pass full reconstruction in the
original wire order. Independent hidden choices can yield several records
for one address. Standard error reports the survivor counts under
`interval`, `residues` and `exclusions`, the number of `components`,
replayed `deductions`, component `searches` and checked `witnesses`.
An empty enumeration prints `no_answer`. An unsupported split, unresolved
branch or exhausted budget fails without printing partial records.

The [incidence checker](formal/Incidence.lean) takes the original natural
factors, their reverse links and the emitted plan. It deletes the chosen
wire and permanent literals. Automatic planning can also remove
[inputs supplied in every case](formal/FixedPorts.lean). Two remaining
wires share an owner exactly when a path of original factors connects
them. Guards with no remaining ports read the separator, literals and
the current values of these shared inputs. A hidden wire with only a domain check still
belongs to a component.

For example, cutting `S` in `between L H S` leaves `L` and `H` connected.
The two emitted comparisons `L ≤ S` and `S ≤ H` alone would lose this
edge. The checker validates the gate occurrences, port bounds and each
reverse list, counting a repeated port once per factor. It constructs
the [partition](formal/Separator.lean) needed for a unique split and
join of satisfying assignments.

### Choosing a separator

`no --separator 16 auto FILE` enumerates the same bounded records while
letting the solver choose between a split and ordinary depth-first search.
The diagnostic reports `direct`, a one-based query `argument` or a hidden
`wire` using the plan's zero-based numbering. The choice can change the
order of records. It preserves their multiplicities. An explicit argument
still requests that particular cut. A two-wire split also reports the
zero-based original wire ID of its `outer` coordinate.

For a fixed command and inputs, increasing `--steps` preserves a successful
enumeration, including record order. The graph and supplied arguments
determine the plan. Later choices use only data and completed work.
At each charge a larger budget therefore takes the same step with the
same extra fuel left. This applies across a batch, including cache reuse.

The [planner](src/scalar/cuts.rs) looks for a narrow span on a wire
whose removal disconnects the original factor graph. It starts with
direct bounds, literal equalities and singleton intervals. A signed
unit link preserves span width, so a bound on `C` can also suggest
cutting `S` when `S+C=17`. The [same equations](src/affine.rs)
supply these links in ordinary search. The planner keeps both wires
and every factor when checking connectivity.

A split can save work if at least two groups retain a private choice.
For example, `X+Y=S` and `U+V=S` leave two independent choices at a
fixed `S`. The first estimate counts wires in excess of equations in
each group. Redundant writers like `Y+X=S` can hide that freedom.
When the count is inconclusive, the planner tries a signed displacement
of one private choice at a sample of the proposed boundary. Increasing
`X` and decreasing `Y` preserves both sums. A conflicting slope or
offset blocks that direction. These are scheduling estimates only.
The projection and local searches still check the original obligations.

With `--cases`, planning runs once. A wire supplied through any alias
in any case cannot be the cut. Only a wire supplied throughout the batch
counts as fixed when estimating the remaining choices. Such a pin
supplies a singleton span in each case, even without a declared bound.
Only the actual value can justify a projection. Without a suitable cut
the solver uses direct search.

Several writers can also put a short bound on a wire even when
each writer covers a broad range. For example, `X+Y=S` with `X,Y`
in `[0,4]` and `U+V=S` with `U,V` in `[3,7]` leaves `[6,8]`.
When the first pass finds no narrow separator, the planner intersects
interval images from directly bounded inputs. It tries a cut when
the intersection is no wider than the narrowest available choice,
or has at most one value. For a wider product it can try the same
limit on the number of input pairs.

This estimate only requests a [checked projection](src/scalar/projection.rs).
Before sizing any enumeration the checker derives and replays bounds
on the original graph with **no case pins**. The checked interval or
the whole product of the narrowed input intervals must fit the proposed
limit. Otherwise the solver uses direct search. The verified cover
applies to the whole batch. A guard `X<H` can exclude every candidate for `H=0`, but the
next case with `H=5` still has ten private completions. Each revision
starts from that same cover and rechecks its own conditions.

For example, take `M = 2^200 + 7` and `A*B = S = U*V`, with `A,B` in
`[M-7,M]`, `U` in `[M-1,M+6]` and `V` in `[M,M+7]`. The common
interval has `M+1` positions. Its lower endpoint `M*(M-1)` forces
both `A` and `B` into `[M-1,M]`. The four products leave just two
candidate values after intersection, with three distinct completions.
The [sparse projection](formal/SparseSupport.lean) retains sorted
singleton intervals. The solver counts the enclosing interval and
residue matches without visiting the gaps. Different pairs may give
the same value and other factors can still reject it. Requiring
`T*T=S` leaves only the completion at `M*M`.

If the ordinary graph offers no suitable split, the planner tries
removing the wires supplied throughout the batch. For example, in
`A+B=S`, `U*V=S`, `A<H`, `U<H`, cutting `S` still leaves a path
through `H`. Supplying `H` in every case lets both sides read its
current value without sharing a private choice. The planner looks for
at least one affine direction, such as increasing `A` while decreasing
`B`, or for disjoint writer ranges worth checking. A proposed split
still needs projection replay with the actual pins and complete local
searches. Changing a shared input invalidates affected tables. Dropping
it disables any split that relies on it. The original record includes
that wire once, even when supplied through different aliases.

Consider `S+C=17` with `C` in `[0,1]`, both sums above, each also
written in reverse, and all four summands in `[0,32]`. The 613 records
come from the two independent choices at each sum, giving
`17² + 18²`. With `--separator 16 auto` the minimum passing step
budget fell from 29,650 to 19,938. Pinning the second argument `C`
to 0, 1, 0, 1, 2 and 0 in a batch took 50,260 steps, down from 75,022.
The fifth case is empty. Small products and already contradictory
inputs can still cost more to plan than to search directly.

When the cut search finds no candidate, two equalities can still
contradict each other. For example, suppose `X+A+B=14-Y` with
`A,B ≥ 1`. This gives `X+Y ≤ 12`. Now let `K=X+2`, `L=Y+1` and
`K+U+V=40-L` with `U,V ≤ 12`. The same sum must be at least 13.
Changing 40 to 39 permits equality. The [test](tests/separator.py)
checks the surviving original coordinates and changes case pins.

The existing connectivity walk records the first and last equalities
between distinct computed wires in each component. At most one pair
is tried per batch, from the qualifying component with the earliest
such equality. A [signed link walk](src/scalar/quotient.rs) uses only
original equations and bounds independent of case pins. It follows
translations and reflections on demand. The [row check](src/scalar/forms.rs)
expands definitions newest first and leaves nonlinear products as
individual wires. Proportional columns give a shared integral form
`T`. Each equation `k*T+R=0` bounds `T` by inward rounding when
`R` has a finite span. Even without that span, the fixed part of `R`
must be divisible by the gcd of `k` and its variable coefficients.

For rows with multipliers `k,l`, subtract `k` times the second row from
`l` times the first. First check divisibility by the gcd of the two
scaled residual strides. A root occurring in both residuals with
coefficients `u,v` contributes just one coefficient `l*u-k*v` to the
result. Taking the gcd over these combined coefficients can detect
more contradictions. For example, `X+Y=7+2*Z` and `X-Y=2+2*Z`
require `2*Y=5`. Changing the second equation to `X-Y=3+2*Z`
permits `Y=2`.

If the batch supplies pins on residual roots, the plan can repeat the
last divisibility check with their values substituted. Each value comes
from a current original pin through its inverse translation or reflection.
The remaining coefficients give the divisor. A zero divisor requires
the fixed part to vanish. Only a contradiction can skip direct search.
All pins are still validated and the original graph supplies every witness.

The ordinary planning charge covers the connectivity scan. Within
that pass's linear work allowance the optional test spends at most
16 units per wire or factor vertex in the selected component, subject
to an absolute implementation limit. Expansion starts with 64 units
and gains 48 per activated producer. Comparison gets up to 16 per
surviving column plus 32. Signed links draw on the component allowance
directly. Scans, vector growth and Euclidean steps draw on the same
overall limit. Conditional checks share the unspent comparison and
component allowances across the batch, with at most one attempt per
declared case. No declared cases means no conditional checks. A missing
required pin, exhausted allowance, extra call or overflow of checked
signed 128-bit arithmetic leaves the case to direct search.

When there is no articulation, no pin supplied throughout the batch
and no shared-form filter, the [planner](src/scalar/pair.rs) can try
one pair of wires. For example, take `S,T` in `[0,1]` and three private
choices in `[0,5]`, each different from both. Removing either wire alone
leaves the choices connected. Fixing both gives five values per choice
when the two agree and four when they differ. The 378 original records
took 7,327 steps including planning, compared with 12,909 for the old
direct plan and 8,156 for two cold cases supplying `S` and cutting `T`.

The probe takes the two narrowest unpinned choices with enough incident
factors for a bound and one comparison per private wire. Ties use original
wire IDs. The rectangle of `L` boundary pairs must fit in `G`, the number
of wires plus factors. Every choice needs a nonsingleton literal interval.
Each private wire must compare with both boundaries using `<`, `≤` or
`≠` in either direction. Repeated comparisons combine by conjunction.
For instance, `S ≤ X` and `X ≠ S` give `S < X`. A private-to-private
factor, an equation between distinct wires or an unsupported guard
leaves the case to ordinary search.

For each private wire intersect its interval with its current pin, if
any. Take the strongest possible lower and upper restrictions over both
boundary spans, including strict endpoints. Each remaining disequality
can remove at most one value, even if the two holes coincide. It removes
none if the pin lies outside that boundary span. This gives a lower
bound `mᵢ` on the number of choices at **every** pair. All must be positive.
With `k` private wires of widths `wᵢ`, direct search pays for collecting
`k+2` choices and at least one driver step per row. This costs at least
`(k+3) L ∏ mᵢ` steps. Both paths pay for reconstruction separately.
The split must cost strictly less than that
lower bound, counting `3G` for ordinary planning, the probe and case
setup, plus `L (1 + k + ∑ wᵢ)` for the boundary pairs and private columns.
A pinned case also counts both visits to each binding and pays `k` steps
to recheck its bound even on decline. A failed initial probe still costs
up to `G` once per batch.
For example, with three choices in `[0,5000]` each bounded above by
both `S` and `T`, only 11 records survive. The probe declines and adds
19 steps to the original 577.

At each pair the ordinary integer windows give exact private columns.
The cursor streams their product through original reconstruction.
No column survives into the next pair. All three projection counters
count boundary pairs and there are no component DFS searches or cache
hits. A changed or missing private pin uses its own bound. If that bound
fails, or a later call pins a boundary, the case uses direct search.

The [PairSupport laws](formal/ComponentRows.lean) prove exact boundary
ranks, exact private support and the lower bound under every lift. The
product cursor then represents each legal private tuple once. They assume
the original factors give precisely those independent normalized
comparisons, intervals and pins. Graph recognition, machine arithmetic,
reconstruction and the cost comparison remain implementation obligations.

The original [comparison](src/scalar/planning.rs) used 28 development
graphs and 38 held-out graphs, varying tile geometry, arithmetic, sharing, hidden
coordinates and unsplittable shapes. Every schedule
gave the same 2,859 held-out records. The first two columns below measure
case times. The next two use each case's ratio to direct search.

| Policy | Median µs | p95 µs | Median ratio | p95 ratio | Total ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 160 | 1,405 | 1.00 | 1.00 | 13.24 |
| Whole-graph hull closure | 257 | 1,763 | 1.41 | 2.94 | 17.55 |
| Minimize largest component | 156 | 1,605 | 1.49 | 2.83 | 13.42 |
| Smallest projected support | 163 | 1,079 | 1.11 | 5.32 | 10.94 |
| Projected support times within-group wire pairs | 228 | 1,112 | 1.10 | 5.19 | 12.87 |
| Auto | 153 | 980 | 0.98 | 1.11 | 10.21 |

The original auto policy split 10 graphs. Larger products account for
most of the savings.
The median case changed little and some small controls ran slower.
These runs predate rollback. At the time, auto copied 58,710 heap slots
for suspended choices and resumed 2,239 siblings,
compared with 110,656 slots and 3,593 resumes for direct search. Peak
suspended slots fell from 206 to 131. These counts exclude other storage.

Current runs report heap slots copied for pending alignments
(`alignment_slots`), goal entries saved from both active and delayed queues
(`saved_goals`), writes to the undo log (`edits`), its peak live entry count
(`peak_edits`) and siblings resumed (`resumed`).

The table gives local release measurements on an i9-12900K. Each case used the
median of nine interleaved runs, including planning, reconstruction and
record collection after lowering. The table reports each statistic's
median over five trials. To run one trial with the current solver, use

```sh
cargo test --release --features bench --bin no separator_cost -- --ignored --nocapture --test-threads=1
```

### Reusing projections across cases

Leave the shift free in the overlap query, then pin it to several values
without recompiling the graph.

```sh
sed 's/%query overlap 3 /%query overlap _ /' examples/overlap.no > sweep.no
printf '1=3\n1=4\n1=3 5=0\n' > cases
no --separator 16 2 --cases cases sweep.no
```

Each nonempty line supplies one case as space-separated `ARG=VALUE`
bindings. Arguments are one-based free query coordinates other than the
separator. Each value must fit the selected natural width. Pinning a wire
twice, including through an alias, is an error. Each line starts with
fresh bindings. Output follows case order, with one statistics line per
case. A pin restricts a wire while keeping its place in the record. All
cases share the step budget. A failed batch prints no partial enumeration.

For each component the solver keeps one checked necessary condition on
the separator. It traces the original factor indices backwards from a
narrowed separator or contradiction, then replays those steps using only
the pins they read. This condition still holds whenever those pins agree.
Changes elsewhere can make the old condition less precise. The solver
checks all current pins and factors before accepting a record. It never
uses a failed or unfinished search to exclude a value. Use `--cold` to
derive every projection and solve every component anew in each case.

[Lean](formal/Separator.lean) proves that these conditions compose through
arithmetic gates and intersection. If a component excludes a value using
only a subset of the current pins, no checked record in this case can
contain that value at the separator.

The statistics count projection worklist `visits`, incident edges scanned
after a change (`reads`), and nontrivial projections used again (`reuses`).
`changed` counts pins added, altered or removed since the previous case.
`irrelevant` counts current pins absent from all retained derivations.
Those pins can still affect the answers.

### Checking a cycle of bounds

The [projection solver](src/scalar/difference.rs) can rule out a whole
component by adding inequalities around a cycle. For example, in
`U = U + K`, a proved lower bound `K ≥ 1` would force `U ≤ U − 1`.
The same deduction would be invalid after removing that bound.

An edge from `a` to `b` with weight `k` asserts `b ≤ a + k`. Each endpoint
denotes an original wire or its negative. Strict comparisons contribute
−1. Addition and exact subtraction can use bounds on a third wire, as in
`x + y = z` giving `x ≤ z − lower(y)` and `x ≤ −y + upper(z)`.
Following a path back to the same **signed** endpoint with negative total
weight gives a contradiction. Returning to the opposite sign can instead
fix a value. For instance, `x = 10 − x` admits `x = 5`.

For a connected group with `V` nonliteral wires and `F` factors, at least
`V + F` nonliteral port occurrences are needed for an incidence cycle.
Repeated operands count separately. Giving two wires the same value
leaves them distinct. The search checks for a negative cycle only in
such groups, after more than `F` visits have narrowed a domain and work
remains. After an unsuccessful check it doubles this threshold.

The checker replays the original factors and required pins for each
bound, then reconstructs the edges and checks their order, closure and
exact total. [Lean](formal/Separator.lean) proves the edge, path and
refutation laws. `cycles` counts checked contradictions, including reused
ones. `cycle_steps` reports work charged to finding and checking new
cycles. An unfinished search cannot justify rejection.

```
%rule q : between 0 15 S -> between 0 15 X -> between 0 15 Y ->
          S=X+Y -> between 0 15 I -> between 0 15 J -> S=I+J ->
          U=U+1 -> join S
%query join _
```

At 16 bits with `auto`, this query took 65,545 projection visits on
`70445ba` and 12 with cycle checking. The latter also took 12 visits
at 32 and 512 bits, charging 52 cycle steps at every width. Median CPU
time including launch at 16 bits fell from 68.33 to 0.59 ms across nine
paired release runs on one i9-12900K thread. In 128 cold overlap cases
the same comparison measured 11.78 and 11.67 ms, and in 128 cases with
a reverse-ordered chain of 26 translations it measured 108.48 and
109.50 ms. Both controls charged zero cycle steps.

### Discharging a private choice

Intervals and residues can lose the correlation between the two
operands of a product. Consider this query with `H` pinned in each case.

```
%rule t : between 0 15 X -> X < H -> S=X*(X+1) ->
          between 0 255 Y -> S=Y -> join S H X
%query join _ _ _
```

At the first argument, rejecting one choice of `X` says little about
`S`. To exclude a value, the [checker](src/scalar/projection.rs)
reconstructs the private bounds from the original factors and recorded
pins. It checks that the proposed intervals are nonempty, consecutive
and cover both endpoints. It replays the factors separately in every
interval. Only after all branch checks finish can it exclude values outside
the union of their projected spans. This condition survives changes to
`H` when the proof uses just the literal bound on `X`.
[Lean](formal/Separator.lean) proves uniqueness of the private branch
and elimination of that assumption. Its images can overlap at `S`, where
the exact join still preserves all witnesses.

The planner tries at most one product input per case. It compares
measured replay work to the estimated cost of instantiating and visiting
the remaining candidates. It prefers a separate interval per private
value when those replays fit the estimate. For coarser partitions it
allows for sorting and merging the images and scanning the candidates.
The candidate array bounds partition storage. `split_steps` reports
work charged for planning, checking and applying a new split.
`split_reuses` counts reused projections refined by a split.

For `--separator 16 1` with `H` from 16 through 23, the original release
build at `399f684` and the build with private splits emitted
identical records. CPU times are medians of nine launches on one pinned
i9-12900K thread, including the checks. The independent `Z` ranges
from 0 through 15.

| Expression for S | Surviving values before / after | Records | Split steps | CPU ms before / after |
|---|---:|---:|---:|---:|
| `X*(X+1)` | 1,928 / 128 | 128 | 835 | 20.58 / 2.21 |
| `X*(15-X)` | 1,808 / 64 | 128 | 851 | 19.00 / 1.54 |
| `X*Z` | 1,808 / 1,808 | 2,048 | 788 | 22.84 / 22.62 |

The independent product paid for a split without excluding any more
values. With `Y` restricted to 0 through 7, the original expression also
kept all 64 candidates, taking 2.66 / 2.71 ms before and after.

### Keeping the stride of a product

A private split can make one multiplier constant. If the other operand
runs from 100 to 119 except for 111, scaling by 12 gives 1,200, 1,212,
and so on, with a hole at 1,332. The whole span 1,200 through 1,428
includes many impossible answers.

[Replay](src/scalar/projection.rs) scans a short operand using the same
residue and exclusion checks as the separator. It exposes each survivor
as a singleton interval. With `n` boundary candidates and `b` branches,
each branch can scan at most `floor(n/(2b))` positions across all such
products. It can contribute that many intervals to the final union,
using its hull when there are too many. The limit depends on checked
bounds and candidate count. Scans, transfers and merging consume fuel.

[The projection laws](formal/Separator.lean) show that this expansion
preserves the operand support. With a fixed scale the projected product
is exact relative to that support. The original factors can impose
further constraints. Coincident images still need every private witness.

To repeat the comparison, run
`no --separator 16 auto --cases CASES INPUT` with these two arms.
Replace the lowercase bounds by literals. Cases supply the four upper
bounds, so the planner can choose `S` before learning them.

```
%rule f : between 0 65535 S ->
          between x A X -> between y B Z -> S=X*Z ->
          between u C K -> between v D L -> S=L*K ->
          cell S A B C D X Z K L
%query cell _ _ _ _ _ _ _ _ _
```

For each row below write `r` case lines, starting with `i = 0`.
Line `i` assigns positions 2 through 5 using `2=A 3=B 4=C 5=D`, with
`A=x+w−1−(⌊i/2⌋ mod 2)`, `B=y+h−1−(i mod 2)`, `C=u+w`, `D=v+h−1`.

| x,y,u,v | w,h,r | Additional condition | Records | Component searches before / after |
| --- | --- | --- | ---: | ---: |
| 129,11,129,11 | 11,9,8 | | 722 | 9,495 / 1,345 |
| 101,9,88,10 | 21,8,5 | Replace `S=X*Z` by `S=X*Z+19` | 104 | 5,283 / 1,380 |
| 119,0,121,0 | 13,7,6 | | 1,416 | 1,688 / 813 |
| 110,46,108,47 | 13,19,4 | | 1,026 | 11,395 / 1,635 |
| 23,9,25,8 | 18,10,4 | | 928 | 2,449 / 1,010 |
| 230,17,228,18 | 11,9,5 | Insert `X!=235` before `S=X*Z` | 348 | 8,148 / 676 |
| 300,3,301,3 | 7,7,4 | | 143 | 2,746 / 293 |
| 0,0,0,0 | 13,10,4 | | 2,967 | 589 / 589 |
| 1,1,1,1 | 4,4,5 | | 129 | 50 / 50 |
| 45,15,49,14 | 18,12,5 | Bound `S` by 732 | 0 | 238 / 238 |
| 50,15,45,15 | 9,12,5 | Bound `S` by 700 | 0 | 0 / 0 |

CPU time includes startup, planning, solving and printing. These are sums
of median times across nine rotating release runs on one i9-12900K CPU.
The first seven batches took 253.34 ms at `92fc310` and 57.57 ms with
singleton images. A direct control with automatic cuts disabled took
55.95 ms. The last four took 11.63, 11.51 and 32.42 ms respectively.
All ordered cut outputs matched the baseline, and direct enumeration
gave the same multisets. The choice of separator is unchanged.

### Reusing complete component answers

For one fixed graph, width and integer pool, a component's ordered
assignment list depends only on its private bindings and the separator
value. A disconnected component needs no separator value. Adding or
removing a local pin always changes the query. Replacing one can preserve
the search even when the value printed in every record changes.

Suppose `H` occurs only in order and disequality tests. If literal guards
place every compared operand in `[L,U]`, each comparison sees the same
result after clamping `H` to `[L−1,U+1]`. For example, with `0 ≤ X ≤ 15`,
`X < H` sees the same input for `H = 16` and `H = 23`. The [solver](src/scalar/separator.rs)
can reuse all rows when all local inputs agree after this step. It uses
the actual supplied value for arithmetic and equality,
for comparisons with the separator or another pin, and whenever it lacks
independent finite bounds. Each case supplies its live pins once, by
original wire ID. A component stores only its remaining choices. Adding
a pin can filter that table and remove a stored column. Dropping a pin
invalidates the old table. The join checks the complete record.

Only exhaustion supplies a complete local table, including an empty one.
[Guarded updates](formal/Separator.lean) preserve completions and transfer
conditional exclusions within an observation class. A reused projection
alone cannot justify reusing a table.

An exhausted **empty** table survives a tighter local query. Adding
a pin restricts the choices. After clamping, a changed pin can raise a
lower bound or lower an upper bound if every incident factor permits that
direction. This includes strict and inclusive comparisons and both ends of
`between`. Removing a pin or changing a pin read by arithmetic invalidates
the exclusion. A changed comparison can also qualify through a proof
for the particular separator key.

For example, if no private row at `S=169` meets `X*Y=S` and `X<13`
with `X,Y≥11`, none meets `X<12` either. At `X<14` the pair `13,13`
becomes possible again. [`Narrower.restore`](formal/ComponentRows.lean)
proves that any row after a sequence of tightenings would supply an
old row at the same separator value. `Exact.narrow_empty` therefore
transfers the exclusion, even across revisions that skipped that key.

[The finite traversal](formal/ComponentTraversal.lean) derives the
[component table](formal/ComponentRows.lean) invariant from a depth-first
search on the decoded natural plan. It links equal wires and sums with
a known operand. A pin on any member of a signed affine class recovers
the representative through the inverse view. Reading back through each
view restores the original coordinates. Every emitted row passes its
width, pins and original gates.

Each split takes one value of a scheduled wire and keeps the remaining
interval on the stack. For each valid full assignment, exactly one
pending branch or emitted row accounts for it throughout the search.
Once the separator is fixed, a schedule covering the component's
unpinned variable wires, including hidden and computed wires, returns
the same exact table at every sufficiently large budget. Shorter
schedules can finish if the remaining wires are determined. Insufficient
fuel or an unresolved choice yields no table. Completed schedules
can differ only by a permutation of their rows.

Restoring a clamped pin is reversible at each row index. An edit in an
unrelated component leaves every row of this table unchanged. A
disconnected component can retain its private choices at a new separator
value.

A cursor chooses one row index in each component. An empty table rules
out that separator value. A successful test with no private choices
contributes one empty row. Given distinct separator candidates covering
the solutions, each checked assignment satisfying the pins has exactly
one candidate and cursor. Several cursors can still give the same visible
arguments. `traversal_exact` supplies these candidate and table premises
from a budgeted scan of interval bounds and exclusions followed by
completed component searches.

A [stored table](formal/StoredColumns.lean) carries the original wire
IDs of its unpinned choices, a row count and one flat array. Reading
row `r` starts at `r*width`. The count distinguishes one successful
empty tuple from no tuples. Columns can appear in any permutation.
Changing a clamped pin to its live value preserves every stored tuple.
If a new signed affine view is needed, the original value determines
its new representative through the inverse view.

The scalar graph identifies which port a factor produces. For natural
subtraction `x−y=z`, the emitted gate is `z+y=x` and the destination
is `z`. If an output was already bound, the equation checks it instead.
The [producer scheduler](formal/ProducerQueue.lean) checks every declared
producer against the original gates. It requires both inputs to be ready
and the destination to be fresh. Once one schedule completes, any ordering
of the work list can complete. A producer that becomes ready during an
incident scan still has a notification from the newly written operand.

[The notification queue](formal/IncidentWake.lean) reads producers in
the incident order supplied for each original wire. For example, when
evaluating `X*X+X`, the addition can appear first on `X` and wait for
the square. Writing the square posts the second opportunity. A scan
finishes every producer that was ready at its start and read that wire.
Each pop decreases the number of remaining notifications plus pending
producers by one.

Given checked incidence and any permutation of the initial literal and
choice notifications, the queue succeeds exactly when a valid producer
order exists. Every original factor gets a notification with all ports
available, including a repeated input or a domain check with no emitted
gate. The proof separates scheduling from arithmetic replay. Rust fuses
the two and can stop at a failed obligation. The [Rust control](src/scalar/columns.rs)
reverses the two readers and removes a required notification to check
both outcomes.

`Stored.traversal_records` starts with a scoped natural plan, a cut,
the producer directions and a successful schedule. Given the completed
key scan and local traversals, the stored columns, pins and input cut
recover exactly the checked records in declaration order. A computed
separator must be reconstructed and checked against the current key.
[`Incidence.records`](formal/Incidence.lean) derives the partition,
scoping, producers and column IDs from the checked graph. The model
takes the producer markers and original factors as inputs. The flat
natural plan alone cannot recover them.

The [original-wire tests](src/scalar/columns.rs) compare Rust's partitions
with independent factor connectivity and its local tables and joined
records with exhaustive assignments, including the computed wires.
Formal correspondence of Rust's lowering, traversal and search
heuristics to the model remains open.

On the product examples above with `H` from 16 through 23, clamping
reduced component searches from 179 to 95 for `X*(X+1)`, from 72 to 16
for `X*(15-X)`, and from 2,514 to 2,507 for `X*Z`. The comparator at
`5a78e30`, warm runs and cold runs all emitted the same ordered records.

`hits` counts reused lists, including `empty_hits` with no assignments.
`evictions` counts entries retired as cases change. `retained` estimates
bytes held for keys, entries and allocated row storage after each case,
excluding hash table slack, allocator overhead and active search state.
An answer too large to retain still participates in the current join.

Here is a two-product control for empty-table reuse. Run
`no --separator 32 auto --cases CASES INPUT`, using each row's numeric
bounds and guard and one `2=H` assignment per case. Ranges include both
ends. The alternating row repeats the pair nine times.

```
%rule p : between a b S -> between l u X -> between l u Y ->
          GUARD -> S=X*Y -> between l u U -> between l u V ->
          S=U*V -> work S H X Y U V
%query work _ _ _ _ _ _
```

| a,b | l,u | Guard | H | Searches | Evictions | CPU ms | Direct ms |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| 190,205 | 13,91 | `X<H` | 89 down to 70 | 322 / 56 | 304 / 38 | 16.33 / 5.10 | 30.14 |
| 471,482 | 21,120 | `X<=H` | 90 down to 73 | 216 / 12 | 204 / 0 | 14.12 / 2.30 | 21.55 |
| 254,275 | 9,88 | `H<X` | 10 up to 25 | 404 / 208 | 257 / 83 | 31.30 / 18.07 | 66.34 |
| 441,453 | 21,108 | `X<=H` | 92,91 alternating | 235 / 127 | 221 / 113 | 10.67 / 6.22 | 18.77 |
| 238,252 | 14,98 | `X<H` | 75 up to 94 | 303 / 303 | 285 / 285 | 13.69 / 13.71 | 30.09 |
| 622,631 | 24,126 | `X!=H` | 42 down to 23 | 202 / 202 | 190 / 190 | 12.73 / 12.77 | 25.38 |

Pairs compare `259f366` with `f37777f`. The last two guards invalidate
the previous exclusions on every change. Peak retained bytes were equal
in each pair. Times are medians of nine rotating release runs on one
i9-12900K CPU, including startup and printing. Both versions agreed in
order with cold replay and in multiplicity with direct DFS, measured
with automatic cuts disabled.

For shifts 0 through 31 in order on the complete layouts, the following
measurements used a 64-bit release build before omitting pin columns.
The solver budgets twice the size of the compiled component layouts.
Smaller experimental allowances show the tradeoff.

| Allowance | Peak retained bytes | Searches at address `s` | Searches at lane `w` |
|---|---:|---:|---:|
| Projections only | 0 | 272 | 116 |
| Half a layout | 1,424 | 228 | 72 |
| One layout | 2,848 | 192 | 65 |
| Two layouts | 5,696 | 155 | 62 |

Peak storage here is the larger of the two cuts. Cutting at argument 2,
the address `s`, took 487 projection visits with reuse and 704 with
`--cold`. Cutting at argument 7, the reversed lane `w`, took 658 visits
with reuse. Both produced the same 136 records in different orders.
A single lane can correspond to several addresses.

Fewer searches did not always reduce runtime. In a separate local
measurement, each process handled 16 sweeps of the 32 shifts at the
address cut. Median CPU milliseconds across seven launches include
startup and writing the records. Both builds reused projections and
produced byte-identical records.

| Cases | Searches before / after answer reuse | CPU ms before / after |
|---|---:|---:|
| Complete layouts | 4,352 / 2,195 | 52.1 / 35.8 |
| Missing tiles | 2,176 / 1,100 | 26.1 / 28.1 |
| Shuffled shifts with both tile indices pinned independently | 258 / 255 | 11.2 / 11.8 |

With both indices changing, only three lookups hit. Checking revisions
and storing answers still cost work. Median peak process memory on the
complete layouts was 3,840 KiB in both builds.

#### Omitting supplied columns

For a direct comparison against `a023ffb`, cut at `S` in `X ≤ S = Y`
with all three variables in `[0,m]`. Each additional guard `X < H` has
its own pinned parameter. The 16-bit queries expose `S`, `X` and the
parameters in that order. Repeated cases cycle the common pin value
from `m+1` through `m+8`. The moving cases cycle from 1 through `m+1`.
Times are median CPU milliseconds across 13 alternating 64-bit release
runs on one core, including startup and output. All ordered records
agreed with the earlier build. Every batch also matched cold replay.

| Cases | Searches before / after | Peak retained bytes before / after | CPU ms before / after |
|---|---:|---:|---:|
| 128 repeated, 12 guards, m = 6 | 522 / 14 | 4,256 / 2,976 | 25.53 / 12.05 |
| 48 repeated, 8 guards, m = 15 | 1,113 / 643 | 4,336 / 4,400 | 35.63 / 28.85 |
| 64 moving, 6 guards, m = 10 | 720 / 715 | 3,872 / 3,920 | 15.11 / 14.87 |
| One unpinned query, no guards, m = 100 | 202 / 202 | 0 / 0 | 9.22 / 8.98 |

Shorter rows can let more tables fit. With moving guards, evictions
increased from 216 to 558 and the change in runtime was small. The
component now stores its row width, which increases the default allowance
by 16 bytes per component on this build. Using the prior allowance gave
the same search counts in the table.

### Filtering completed tables

With the same pinned coordinates, tightening a guard can also reuse
a nonempty table. The solver tests each old row against the changed
guards using the live pins, the separator value, constants and stored
private choices. [`Exact.filter`](formal/ComponentRows.lean) proves that
this yields exactly the new rows, including every private witness.
At `S=X*Y=168` with both inputs at least 11, changing `X<23` to `X<14`
keeps `(12,14)` and drops `(14,12)`. Changing back requires a fresh
search because the dropped witness is possible again.

For a changed guard such as `Y+Z<H`, the [filter](src/scalar/guard.rs)
follows the original producer of each missing operand. It computes
shared intermediates once per row for that guard. The separator read
must come from the key attached to the table. A query can still hold
the last separator it searched when the next revision starts checking
earlier keys. For example, with S from 0 through 3, X in {0,2} and
`S+X<H`, tightening H from 8 to 4 leaves six pairs. Reading S as 3
for every table would keep only four.

[`Narrower.recovered_guard`](formal/ComponentTraversal.lean) justifies
reading the changed guard before knowing whether this row survives.
An eligible edit leaves every arithmetic gate's ports unchanged, even
across a sequence of edits. The table key, current pins, constants
and required stored columns therefore suffice for the selected calls.
The probe pays for source and column lookups, each guard and arithmetic
operation per row, and every moved cell. An unavailable or over-budget
probe discards the table, including any partially compacted prefix.

When an edit fixes a previously free coordinate, the filter first tests
any tightened **old** bounds on the original tuples. It then keeps rows
matching each new pin. Removing the fixed column moves the last active
column into its slot. Descending column order leaves each upcoming
test at its original offset, even when several pins arrive together.
One matching row with no columns left still contributes one witness.
Retracting a pin can admit new witnesses and requires fresh search.
Relaxing an old bound requires a check for newly reachable values,
even when the same edit adds other pins.

[`Column.layout_original` and `Column.restrict_iff`](formal/ComponentRows.lean)
connect the moving columns to their original wire IDs and values.
`Exact.tighten_fix` composes guard filtering with these new pin tests.
`Exact.fixed_columns` shows that every remaining private choice survives
the change of layout. The same filter allowance covers scanning the
old columns, checking each pin and moving cells in place.

Filtering can change the **order** relative to a fresh traversal.
In [the order control](tests/separator.py), `S=X+Y+Z=20`, `X,Z` range
over 0 through 20, `Y` over 0 through 2 and `X<H`. Reducing `H` from 5
to 2 leaves six rows. Filtering in place would start with `(X,Y)=(0,0)`
then `(1,0)`. Fresh search starts with `(0,0)` then `(0,1)`.

[`Exact.order`](formal/ComponentRows.lean) gives equality in order when
at most one row survives. With several rows, the solver can keep the
complete set while deferring the order check until the key is requested.
This matters when another component excludes the key for several cases.
Each table's filter can spend at most the cost of instantiating the
local query.

On a later lookup, the [ordinary solver](src/solver.rs) follows the
current pins up to its first choice with several candidates. Each
candidate owns a contiguous block in a depth-first traversal. If that
wire is a stored column, the solver recovers each row's rank in the
actual candidate list. Sorting the row indices by rank puts every
singleton in its final position. **Only ties need a further decision.**
The ordinary DFS stack resumes each such child at its actual candidate.
It sorts just that block using the next choice made under those pins.
If the column was omitted, the solver can replay its local arithmetic
definitions. An unavailable or expensive read resumes ordinary search
at that split, filling just that block. A miss at the root discards the
whole old table. In either case, the solver pays for every probe it made.

For example, at `S=X+Y*Z=168` with `X` in 0 through 1 and both factors
at least 11, both witnesses have `X=0`. While tightening two upper bounds
the next split can change from Z to Y. The [two-pin control](tests/separator.py)
then reverses the factors from `(14,12), (12,14)` to `(12,14), (14,12)`
even when neither factor is visible to the caller.

[`Exact.firstSplit`](formal/ComponentRows.lean) covers distinct ranks.
[`ReplayOrder.same` and `Exact.filtered_replay`](formal/ComponentTraversal.lean)
prove that refining tied blocks or searching them afresh gives exactly
the completed Lean interval traversal in order. The correspondence to
Rust's selection heuristic remains open.

`order_hits` counts tables fully ordered by these probes. Searching
even one tied child counts as a `searches` entry for that component.
Before sorting a block with `n` rows the solver reserves one rank lookup
per row and one unit per row per sorting level (`ceil(log₂ n)` levels).
It also charges each scheduled tie. The final permutation moves whole
tuples in place once all children have finished.

`table_peak` estimates peak cache and order-check storage during a case.
It includes tables awaiting validation and the temporary rank and row
indices, the candidate values and row ranges of pending ties, and
temporary operand and definition storage for computed columns. During
filtering it uses the initial resident size plus the largest scratch
allocation for any one guard, independently of table visitation order.
It includes this space even on a failed check. Like `retained`, it excludes
ordinary solver and join workspace, hash table slack and allocator
overhead. Only the rows and their last-use status remain cached.

#### When a comparison keeps its truth

For a pin change from a to b with a < b, a test `X < H` can change
only for a ≤ X < b. For `H < X` the interval is a < X ≤ b. Inclusive
tests swap the two endpoint conventions. For equality or disequality
only the two values a and b can matter. These sets are the same for
the reverse change.

The [guard check](src/scalar/guard.rs) rules out those values using
literal bounds, explicit exclusions and this table's separator key.
It can follow a named equality or pull the question back through a
signed unit-affine definition. For example, a forbidden value of
`S-U` translates to one candidate for U at a given address S. An old
table alone cannot show that a formerly forbidden candidate is absent.
The walk follows one chain and spends the existing per-table allowance.
A cycle, an unsupported expression or an unresolved point can leave
the check inconclusive. Fresh search then supplies the answer.

When both operands are known, the solver compares the old and new
truth directly, including jointly moved and repeated pins. A test that
only tightens still uses the row filter. Every changed comparison must
be justified, even after the old rows run out. At `Y*Z=168` with
Y and Z at least 11, `Y<15` and `Y!=12` leave only Y=14. Changing
the guards to `Y<14` and `Y!=13` removes that row and admits Y=12.

[`Test.window_iff` and `Avoids.link`](formal/ComparisonWindow.lean)
give the exact disagreement set and its transport through a checked
affine link. [`Narrower.checked`](formal/ComponentRows.lean) lifts
the gate-by-gate implication to every possible new witness, including
the transfers needed for empty tables. Nonempty tables with several
survivors must still establish the current traversal order.

The table compares the previous guard filter with the key-specific
comparison checks. Use the [overlap declaration](examples/overlap.no)
with its last query replaced by the wrapper in the [separator
tests](tests/separator.py), setting `2=H` in each case. For `S+U!=H`
increase H from 30 through 79. For `S-U!=H` decrease H from 27
through 0. For a refusal control, use [choices.no](examples/choices.no)
with the last query replaced by the following lines.

```
%rule p : r A B C D -> D=K -> between 1 4 K -> pick D A B C K
%query pick _ _ _ _ _
```

Repeat `2=1`, `2=2`, `2=3`, `2=4`, `2=3 3=1`, `2=2 3=1` ten
times. All runs use `--separator 16 1 --cases CASES`. CPU milliseconds
include startup and output, with medians over 13 rotating Rust 1.91.0
release runs on Linux i9-12900K CPU 8. Steps are minimum passing
budgets. Every batch matched `--cold` and peak table storage was unchanged.

| Batch | Searches | Steps | CPU ms |
|---|---:|---:|---:|
| Address plus lane | 816 / 33 | 96,294 / 50,887 | 5.59 / 2.59 |
| Address minus lane | 464 / 101 | 53,733 / 33,162 | 3.39 / 2.11 |
| Unresolved exclusions | 121 / 121 | 29,436 / 30,356 | 2.16 / 2.28 |

#### Cost of adding pins

Run `--separator 16 1 --cases CASES` on the following model. Each case
sets `2=60`. Use no further pins, then `3=0`, then `3=0 4=14`, then
`3=0 4=14 5=12`. Repeat these four cases twelve times.

```
%rule p : between 0 1 X -> between 11 100 Y -> Y<H -> between 11 40 Z ->
          S=X+Y*Z -> between 168 168 K -> S=K -> line S H X Y Z K
%query line _ _ _ _ _ _
```

Filtering newly pinned columns reduced fresh component searches from
49 to 13 and minimum passing steps from 17,542 to 14,208. CPU time
fell from 2.14 to 1.80 ms, with peak table storage unchanged at 448
bytes. The [blocked-key control](tests/separator.py) also exercises
an added pin while another component temporarily excludes that key.

The filter can cost extra when the key never returns. Replace the
bounds on X, Y and Z by 0 through 9, 10 and 12 respectively, use
`S=X+Y+Z`, and fix K to 2. Alternating `2=10` and `2=10 3=9` sixteen
times excludes the entire second case before any table lookup.
Minimum steps rose from 9,948 to 10,123 and CPU time from 1.45 to
1.49 ms. Both versions required 17 searches and peaked at 1,024
bytes. Times include startup and output, using medians of 13 rotating
Rust 1.91.0 release runs on Linux i9-12900K CPU 8.

#### Cost of computed guards

Use `--separator 16 1 --cases CASES` with one `2=H` per line. This
model uses H from 110 down to 20. For the square, change the guard to
`(Y+Z)*(Y+Z)<H` and use 760 down to 670. For the direct read use `Y<H`.

```
%rule p : between 11 120 Y -> between 11 120 Z -> Y+Z<H -> S=Y*Z ->
          between 168 168 K -> S=K -> pair S H Y Z K
%query pair _ _ _ _ _
```

The last row instead bounds both Y and Z from 0 through 24, with
`Y*Z<H`, `S=Y+Z` and K fixed to 5. Repeat 90 down to 10 in steps of
10 four times. All six rows survive, but screening them would exceed
the local allowance.

These pairs compare the filter before and after reading computed
operands. CPU times include startup and output, using medians of 13
rotating Rust 1.91.0 release runs on Linux i9-12900K CPU 8. Every batch
matched `--cold` byte for byte. Steps are the minimum passing budgets.
Retained bytes were unchanged.

| Guard | Searches | Steps | CPU ms | Peak bytes |
|---|---:|---:|---:|---:|
| Direct | 2 / 2 | 17,144 / 17,144 | 1.44 / 1.44 | 416 / 416 |
| Sum | 86 / 2 | 105,446 / 37,634 | 8.90 / 2.68 | 384 / 512 |
| Square | 86 / 2 | 89,531 / 12,644 | 8.34 / 1.23 | 384 / 672 |
| Six-row refusal | 37 / 37 | 10,700 / 10,796 | 1.16 / 1.17 | 768 / 896 |

#### Refining tied blocks

These pairs compare `fe2cf3c` with child refinement alone on Linux i9-12900K
CPU 8. Each CPU time is the median of 13 rotating Rust 1.91.0 release
runs, including startup and output. Steps are the minimum passing
budgets. Every batch matched `--cold` byte for byte. Retained bytes
were unchanged. The peaks include transient table work.

| Batch | Steps | CPU ms | Peak bytes |
|---|---:|---:|---:|
| Tied factors | 88,294 / 26,128 | 9.85 / 2.21 | 480 / 528 |
| Three summands | 24,297 / 19,257 | 2.84 / 2.06 | 688 / 736 |
| Four placements before a missing column | 70,484 / 44,924 | 8.35 / 4.39 | 1,792 / 1,936 |
| Every child needs a missing column | 57,712 / 60,112 | 5.66 / 5.69 | 1,792 / 2,128 |

Run `--separator 16 1 --cases CASES`, with one `2=H` per line.
The factor model uses each H from 110 down to 20.

```
%rule p : between 0 1 X -> between 11 200 Y -> Y<H -> between 11 120 Z ->
          S=X+Y*Z -> between 168 168 K -> S=K -> pair S H X Y Z K
%query pair _ _ _ _ _ _
```

The remaining models use the [small and partial controls](tests/separator.py).
Repeat 18, 16, 15 twenty times for `small`. For `partial`, repeat 78, 72,
50, 20, 10 six times. For the last row, remove the three binary variables
from `partial`, set `S=X+Y+Z`, fix K to 3 and repeat that sequence ten
times. All of its ties reached a computed `Y+Z` split. Before computed
columns could be recovered, every such child required a fresh search.

#### Recovering a computed split

For a missing column, [`Slice`](src/scalar/separator.rs) walks backwards
from the chosen wire through local definitions. Stored columns, live pins,
the separator and literals supply the leaves. The walk uses original
local wire addresses and stops on ambiguity, a cycle or a missing input.
It evaluates the selected definitions in source order for each witness.
For example, `(Y+Z)*(Y+Z)` needs one addition and one multiplication per
row. [`Column.selected` and `Exact.recovered`](formal/ComponentTraversal.lean)
prove that the selected gates suffice to recover the actual split value.
Natural subtraction checks the reversed addition, including the requirement
that the minuend is at least the subtrahend.

Each attempt has a local allowance of twice the query node count. The
address map, stored columns and setup goals cost one unit per entry.
The remaining allowance must cover one operation per selected definition
per row. A failed scan still costs its setup. The caller pays from the
same case budget before each phase. Exhausting that budget rejects the
batch. Only the original choice columns remain in cache.

Using the same timing method as above, these pairs compare the tied
continuation before and after computed reads. Retained bytes were unchanged.

| Batch | Steps | CPU ms | Peak bytes |
|---|---:|---:|---:|
| Four placements then `Y+Z` | 44,924 / 43,748 | 4.19 / 3.85 | 1,936 / 2,320 |
| Every child reads `Y+Z` | 60,112 / 52,152 | 5.44 / 3.78 | 2,128 / 2,448 |
| Every child reads a square | 144,764 / 41,644 | 12.15 / 3.74 | 2,128 / 2,656 |
| 28 rows exceed the allowance | 14,819 / 14,959 | 1.65 / 1.66 | 4,352 / 4,720 |

The first two batches repeat the last two controls above. For the square,
replace `between 0 5 (Y+Z)` in the second batch by
`between 0 25 ((Y+Z)*(Y+Z))` and repeat H from 119 down to 115 four
times. For the last batch repeat 78, 72, 50 twice with this model.

```
%rule p : between 0 120 Y -> Y<H -> between 0 80 Z ->
          between 2 3 ((Y+Z+1)+1) -> between 0 18 X -> between 0 20 V ->
          S=Y+Z+X+V -> between 9 9 K -> S=K -> pair S H X Y Z K
%query pair _ _ _ _ _ _
```

#### Cost of checking the first split

Use `--separator 16 1 --cases CASES` with the following model, substituting
decimal literals for the lower-case parameters and setting `2=H` on
each case line.

```
%rule p : between s s S -> between l m X -> between l n Y ->
          X<H -> S=X*Y -> between s s K -> S=K -> pair S H X Y K
%query pair _ _ _ _ _
```

The historical table compares `974853b` with first-split checks alone. Steps are minimum
passing budgets for the batch. CPU milliseconds include process startup,
solving and output, using nine rotating Rust 1.87.0 release runs on Linux
i9-12900K CPU 8. Peak retained storage was unchanged. The last column
includes the new temporary array. All outputs matched fresh traversal
byte for byte.

| s | l, m, n | H | Steps | CPU ms | Retained / peak bytes |
|---:|---|---|---:|---:|---:|
| 168 | 11, 120, 120 | 110 down to 20 | 49,540 / 17,704 | 4.28 / 1.39 | 384 / 416 |
| 196 | 6, 200, 120 | 120 down to 30 | 59,304 / 20,330 | 5.06 / 1.49 | 512 / 560 |
| 288 | 11, 200, 200 | 120 down to 26 | 60,788 / 22,696 | 4.99 / 1.55 | 512 / 576 |
| 168 | 11, 100, 40 | 60, 32, 28, 16 repeated 20 times | 25,785 / 19,405 | 2.18 / 1.63 | 384 / 416 |

In the last batch the first split changes from Y to X, reversing the
factor pairs. On the [three-summand control](tests/separator.py) with
`S=1`, repeating 18, 16, 15 twenty times gave forty failed first-split
checks due to ties. The batch cost rose from 23,937 to 24,297 steps
and from 2.94 to 2.95 ms. The cache held 640 bytes and peaked at 688.
Changing the first product guard to `X!=H` invalidated the table on
each change. That batch took 79,483 steps in both versions and
6.85 / 7.23 ms.

Using the two-product control above, the following historical pairs
compare `50f7704` with filtering to at most one survivor. Each value
is the median of nine rotating release runs on one i9-12900K CPU.
Peak retained table storage
was unchanged in each pair.

| a,b | l,u | Guard | H | Searches | Evictions | CPU ms |
| --- | --- | --- | --- | ---: | ---: | ---: |
| 190,205 | 13,91 | `X<H` | 89 down to 70 | 56 / 37 | 38 / 19 | 5.02 / 3.17 |
| 254,275 | 9,88 | `H<X` | 10 up to 25 | 212 / 166 | 85 / 39 | 18.02 / 14.43 |
| 441,453 | 21,108 | `X<=H` | 92,91 alternating | 127 / 118 | 113 / 104 | 7.17 / 6.32 |
| 238,252 | 14,98 | `X<H` | 75 up to 94 | 303 / 303 | 285 / 285 | 14.30 / 14.49 |

### Sharing integer coordinates

Two unbounded intervals can determine a finite choice together.

```
pair : int -> int -> int -> type
step : 0 x : int, 0 y : int. lt -3 x -> lt y 7 -> pair x y (int_add x 5)
%query all pair _ Y Y
```

Repeating `Y` imposes `y = x + 5`. The upper bound on `y` becomes
`x < 2`. Together with `-3 < x` it leaves four values for `x`.

The [solver](src/affine.rs) joins coordinates related by
`x = f(r) = ±r + b`. It pulls each domain back to the representative
`r` so that `r` is allowed exactly when `f(r)` is allowed. For
`x = 3 - r`, the bound `x ≤ 2` becomes `r ≥ 1` and excluding `x = 0`
excludes `r = 3`. A cycle `r = r + b` requires `b = 0`. A cycle
`r = b - r` fixes `r = b/2` for even `b` and fails for odd `b`.

At a choice point, the solver rebuilds the forest from pending equations.
Plain depth-first search can narrow the selected domain. Decoding keeps
an existing finite choice intact so failed paths retain their addresses.
When no coordinate alone offers a finite choice, both can use the joint
bounds. The original equations still check each candidate.
[Lean](formal/AffineView.lean) proves the reconstruction law for signed
views. [Tests](tests/affine.py) compare with direct enumeration.

Before branching on a finite choice, ordinary search also compares
roots whose explicit intervals contain at most 64 integers. If even
removing every listed hole could not beat the current choice, it skips
the mask. Otherwise each in-range hole clears its bit once, including
when the interval crosses zero or uses pooled integers. An empty mask
rejects the branch. A root with a real exclusion must be strictly
smaller to replace the current choice. Tied improvements use the first
original wire and its orientation.

For example, let both `a` and `b` range over 1 through 4,096. The
guard `b + 1 < 4` leaves only 1 and 2 for `b`. Excluding 3 and 4 from
`b + 2` removes both, so [the solver](src/affine.rs) can reject
the whole branch before trying any value of `a`. The extra scan reads
each root and at most one copy of each projected hole. Only an
improvement requires another walk of the original wire indices.

#### Comparisons on a shared root

After ordinary search has selected a finite coordinate, a pending
comparison can become a test on just one representative. For
`Y=X+K`, the guard `Y≤X` rejects every positive K before trying
any X. For `Y=K-X`, it requires `2X≥K`. The guard `Y!=X`
excludes exactly `K/2` when K is even. Signed Euclidean division
also handles negative odd offsets.

The [comparison pass](src/affine/comparisons.rs) starts at the first
delayed comparison with two free operands. A wire outside the forest
is its own representative with an identity view. The pass checks
root IDs and reflection signs before computing signed offsets.
A contradiction in any class can reject the branch. Otherwise
the solver intersects only its already chosen window, retaining the
order of the original labels and rebasing existing holes. The next
branch uses its own links. Decoding keeps even dead addresses and
the original comparisons still check full answers.

[`Comparison.compare_twice`, `all_roots` and `ordered`](formal/AffineComparison.lean)
prove the signed rounding rule, the joint restriction on each root
and the order of surviving labels.

Compare release builds at `239450a` and with this pass on the
[affine controls](tests/affine.py). The parallel rule dropped from
327,919 to 239 minimum passing steps. The equal-lane rule using
[overlap](examples/overlap.no) dropped from 1,103 to 59. Keeping
the same rule and repeating its query 20 times took 36% of the
previous process CPU time. Replacing the two inequalities by
`V!=W` leaves every lane possible. That batch took 100% of the
previous time. A control with 96 pairs from independent classes
took 99%. Times include setup and output, using the median ratio
of three runs of 13 rotating trials on Linux i9-12900K CPUs 11,
6 and 11 with Rust 1.91.0.

#### Opposite bounds on a signed gap

Comparisons can also refute a branch while two roots are still
independent. For `x+k≥y` and `y+k≥x`, the gap `x−y` must lie in
`[−k,k]`. A negative k rules out all pairs. At zero, every
admissible equal pair remains in its original order.

The [same pass](src/affine/comparisons.rs) also runs on suspended
numeric goals without a finite choice. A conflict on one signed gap
requires both bound directions. The pass checks them separately for
sums and differences. Its temporary table uses the two ordered root IDs
and the sign as the key. For each original comparison of `f(r)` and
`g(t)`, it applies `f⁻¹` and bounds `r−t` or `r+t` at the offset
of `f⁻¹ ∘ g`. Swapping ports and reflecting the first port each
reverse the inequality. An empty interval or an excluded singleton
rejects the branch, even if neither root has a finite domain. The
solver releases temporary words before continuing the search.

[`Comparison.all_pairs`, `directions` and `conflict`](formal/AffineComparison.lean)
prove the joint restriction, the need for both directions and the
rejection rule. [The typed example](tests/affine.py) uses k from
−16 through zero, 512 possible x values with one hole and 1,024
possible y values. Against `7a53950`, the first answer drops from
172,160 to 359 minimum passing steps. All 511 answers take 15,659
steps, down from 187,460.

#### Joint sum and difference bounds

When the same two roots appear with both signs, they have to agree
on an integer pair. If `x−y=1` and `x+y=5`, the only answer is
`x=3, y=2`. Changing the sum to four makes the pair impossible.

Let X and Y be the current intervals and let S and D bound `x+y`
and `x−y`. At a proposed x, y must lie in all of Y, `S−x` and
`x−D`. Comparing every lower endpoint with every upper endpoint
gives the [projection](src/integer_domain.rs) on x

```
X ∩ (S−Y) ∩ (D+Y) ∩ ((S+D)/2)
```

Round the half interval inward. To project y, exchange X and Y and
negate D. [Lean](formal/AffinePair.lean) proves exactness for integer
intervals, including missing endpoints. The projection retains the
chosen coordinate’s holes. Other exclusions remain in the original
tests, so surviving intervals may still contain impossible values.

[Ordinary search](src/affine/comparisons.rs) clips an existing choice
in its original order. If no coordinate was selected, it tries a new
finite window only after the existing arithmetic and producer rules
stall. Decoding keeps its previous addresses. [The moving bounds
test](tests/affine.py) varies S over 16 shifts, with `0≤x−y≤3`,
2,048 initial candidates for x, and a hole in each coordinate. The
same 150 answers in order take 2,724 minimum passing steps instead
of 427,816 at `51951c3`.

#### A bound from one comparison

Either S or D can be unrestricted. With just D the projection becomes
`X ∩ (D+Y)`. With just S it becomes `X ∩ (S−Y)`. For example,
`y < x` can raise the lower endpoint of a selected X only if Y has
a known lower endpoint. Reflection swaps which endpoint is needed.
The solver checks for that fact before computing any offsets for
this transfer. An enumeration default supplies no bound.

[`Pair.single`](formal/AffinePair.lean) proves both specializations.
In the [typed example](tests/affine.py), `0≤x<8192`, `8186<y` and
`y<x` leave only four possible x values before applying holes on
both coordinates. All six answers take 101 minimum passing steps,
down from 90,169 at `ee626b7`. The decoder still offers the original
8,191 choices of x.

#### Tight comparisons and exclusions

When the two bounds on a gap meet, they determine an equality.
`x−y=k` means `x=y+k`, while `x+y=k` means `x=k−y`. A temporary
[affine forest](src/affine/comparisons.rs) over the existing roots
passes bounds and exclusions along chains of these equalities.
For example, `y=x+1`, `z=y+2` and `z=7−x` force `y=3`.
Excluding 3 on y then rejects the whole branch, even if another
coordinate was selected. The original factors and choice order
remain available.

The solver then rewrites the remaining gaps on the joined roots.
Write `a=f(x)`, `b=g(y)`. For a sum, first negate the right view
so the old gap is a difference. If `h=f⁻¹ ∘ g` with this adjusted
view, multiply the gap by the sign of `f` and add `h(0)`. The result
is `x+y` for a reflection and `x−y` otherwise. Sorting the two root
IDs negates only a reversed difference. Intersect bounds and holes
that now have the same key, even if the two bounds came from different
pairs. On a single root a difference must allow zero. A sum bounds
`2x` and only even holes have an integer preimage. For example,
`Y=X+1`, `Z=Y+1` and `3≤X+Z≤5` force `X=1`. Deleting the sum 4
rejects that assignment while deleting 3 has no effect.

With `l≤x−y≤h`, the possible y values at a selected x lie between
`x−h` and `x−l`. If the peer excludes every integer in that range,
the solver can drop x. A sum uses `l−x` through `h−x` instead.
For either sign the [scan](src/integer_domain.rs) sorts the joined
peer's exclusions, removes duplicates and tests consecutive groups
of `h−l+1` entries. A group
covers the interval precisely when the last entry minus the first
is `h−l`. Too few exclusions skip the scan. Only listed pairs are
visited. Each peer can supply at most one band per sign to the
selected root. This is one contraction pass. A newly tight residual
can transfer holes at width zero without starting another contraction.

The step budget pays for moving holes, testing groups and emitting
cuts. Sorting and deduplicating `n≥2` entries costs an advance charge
of `n(⌈log₂ n⌉+1)` work units. The selected window merges cuts in its
original direction, charging for the input lists and sorting only
the offsets inside the clipped range. Running short returns
`budget_exhausted`. Range decoding skips this pass and retains even
the dead addresses.

[Lean](formal/AffineHoles.lean) proves the signed change of coordinates,
intersection and diagonal tests. Given a sorted, distinct list of
the peer's holes, `linked_holes` shows every original witness survives
the scan in either direction. [The executable checks](tests/affine.py)
include a missing middle point, a reflected band at a large negative
offset and a band whose two bounds coincide on a pair only after linking.

### Recovering a unique multiple

```
%rule q : between 0 300000 Y -> 1000000*X + Y = 7000007 -> split X Y
%query split _ _
```

The product lies between 6700007 and 7000007. The only multiple of
1000000 in that interval is 7000000, so search returns `split 7 7`
without enumerating the lane `Y`.

For a pending equation `z = k*x` with known nonzero `k`, write
`z = f(r)` using the signed affine view. The [domain](src/integer_domain.rs)
of `r` must contain a value congruent to `f⁻¹(0)` modulo `|k|`. Starting
at the first such value inside the explicit bounds, the solver skips
holes and stops at the second survivor. Zero survivors refute the branch.
One fixes `z`, leaving the original equations to check the assignment.
Several leave every alternative available. The [Lean law](formal/AffineView.lean)
covers reflected views, either sign of the multiplier and arbitrary holes.

Ordinary DFS, depth-first answer collection and bounded assignment
search use this inference after the residue checks below. Range decoding
skips it to preserve addresses.

### Bounding a sum of products before branching

Suppose eight pairs satisfy `8 ≤ rᵢ ≤ 12`, `10 ≤ wᵢ ≤ 14` and
`Σ rᵢwᵢ = 960`. Every product lies between 80 and 168. If the first
four products all equal 80, the remaining four must sum to 640.
Three products can contribute at most 504, so the fourth must be
at least 136. That rules out either factor taking its minimum.

When a finite choice is already available, checked first-answer search
and `--air-witness` can run the [interval worklist](src/affine/products.rs)
before branching. Sums, products and order tests still read their original
operands. A change to an affine representative wakes its readers. The
solver shrinks the chosen window in its own coordinate, preserving its
exclusions and the order of surviving candidates. All original goals
still run. Enumeration and `--bits` skip this extra pass.

The pass charges setup, rule visits and reader notifications to
`--steps`. Its local allowance covers an initial visit per rule plus
one notification and revisit per reader for each endpoint. At this
limit search can use the bounds obtained so far. Wide values may leave
an endpoint unknown. An interval containing the target never suffices
to establish a solution.

### Recovering suspended products

```
p : int -> type = z => not (ne z 6)
%query all p (int_mul X Y)
```

Neither input has a declared interval. Because the product is nonzero,
both factors have absolute value at most 6. Search recovers eight ordered
pairs and `--draw-answers` gives one key. Changing 6 to 0 leaves infinitely
many pairs. Search reports an unresolved branch.

When direct and affine choices leave no finite window, the
[solver](src/affine/products.rs) puts products, sums, differences and
comparisons on one worklist. A change wakes only the rules that read
that representative. A queued rule reads the latest bounds once, even
if several of its operands changed.

For a positive divisor, the upper quotient uses its smallest possible
value when the numerator is nonnegative and its largest otherwise.
Negating the numerator gives the lower bound. A negative divisor reverses
the endpoint roles. The [integer laws](formal/ScalarBounds.lean) justify
these bounds without a width assumption. A wide intermediate can pass
bounds to a narrower input.

When the factors share a representative, write `y = ±(x-u)`. Then
`x*y = z` holds exactly when `(2*x-u)² = u² ± 4*z`. A fixed product
leaves at most two integral roots, even at zero. An upper bound on the
square gives a finite interval using the integer square root. If the
output itself is `t*x+b` for `t = ±1`, shift the other factor first
using `x*(y-t) = b`. The [affine laws](formal/AffineView.lean) prove
the shift, the root characterization and the interval enclosure.

The same shift works for comparisons. For example,
`x*y < x+3` is equivalent to `x*(y−1) < 3`. With `y = x` this
leaves four possibilities, −1 through 2. For independent factors
the additional comparison `x < x*y` bounds their shifted product
away from zero. The solver groups comparisons on the same signed
difference of representatives, so separate guards can supply the
two endpoints. It reverses the comparison when the left view
reflects. The [difference identities](formal/AffineView.lean)
justify both changes of coordinates.

An interval can be too wide even when only a few values survive.
For `H = 2^270 + 1`, the inequality `−2H ≤ x*(x−H) ≤ 2H` admits
`−1, 0, 1, 2` and `H−2, H−1, H, H+1`. The lower square bound
`D ≤ (2*x−H)²` removes the interval where `(2*x−H)² ≤ D−1`.
When no ordinary window fits, the solver combines such intervals
across affine views, clips them to the enclosing bounds and merges
them with point exclusions. It [ranks the surviving runs](src/scalar/projection.rs)
in the original coordinate. The window limit applies to their total
size. A rank selects its run by cumulative count, then adds the
offset within that run.

The same [interval rules](src/integer_domain/arithmetic.rs) work in
both directions. For `X² + Y² < 10`,
each square has lower bound zero. The sum then gives each square
upper bound 9. Search recovers 29 ordered pairs, or seven keys if
only the sum is displayed. The [extremum law](formal/AffineView.lean)
also applies to translated or reflected factors sharing a coordinate.
Two products with the same [roots and zeros](formal/ProductBounds.lean)
share their bounds up to sign, even when their operands occur in
opposite orders.

For example, `x < xy` gives a lower bound on `x(y−1)`. The upper bound
from `2(xy−x) < 10` arrives when division restricts the difference.
The shifted product reads this restriction directly. Several descriptions
of one difference can share a local intersection. Only original slots
can supply choices or appear in a witness.

New endpoints, signs and zero exclusions always wake their readers.
For further numerical changes each representative gets up to `L` extra
notifications per invocation. Here `L` is twice the largest initial
heap numeral or endpoint size in 32-bit limbs, counting an inline word
as eight limbs. The same limit caps the size of inferred endpoints.
This bounds work on cycles that shrink by one unit at a time. The
original equations check each assignment. A branch without a usable
window can still return `unresolved`.

Tighter bounds can change the first answer, path probabilities and
the meaning of a bit address across releases. With `xy = 300` and
`y² + z² < 6`, the initial choice shrank from 600 values of `x` to four
values of `y`, removing 596 failed leaves and keeping all 16 answers.
Exhaustive DFS took 1,216 µs before and 109 µs after. For the two
inequalities on `xy−x` above it rose from 156 to 216 µs. These are
medians of nine release runs against `8338778` on an i9-12900K,
with parsing and LF replay excluded.

### Collecting signed coefficients

`x²+x+y² < 10` and `x*(x+1)+y² < 10` both give 30 ordered pairs.
For the first expression, enclosing `x²` and `x` separately misses
the lower bound zero on their sum. The [coefficient pass](src/affine/forms.rs)
collects one term `a*r²+b*r` per representative plus a constant.
A product of two signed views of one root contributes directly to
that term. A product on independent roots stays in the original
equation graph.

When ordinary interval propagation stalls, consumers send signed
coefficients to the equations defining their inputs. Within one
observation, all contributions to a producer add before the reverse
pass visits it. This is the same update as the [AD tape](formal/FusedSweep.lean)
on a line in the two coordinates `r` and `r²`. The
[correspondence](formal/QuadraticBounds.lean) gives equality with
the field update and proves that adding any signed multiple of a
satisfied equation preserves the original form. Separate observations
can retain a shared input as a boundary. Cycles and oversized
coefficients leave equations available for ordinary checking.

For positive `a`, the identity `(2*a*r+b)² = 4*a*(a*r²+b*r)+b²`
gives a lower bound on the term and converts its bounds into a
square interval. Negate the term and reverse the bounds for negative
`a`. The pass combines the other terms using prefix and suffix sums
of their intervals. Each term reads the same starting domains. The
[measurements](PERFORMANCE.md#collecting-shared-coefficients) include
a case where the remaining search stays open.

### Bounding products with a common factor

```
p : int -> int -> type = x y =>
  not (ne (int_mul x y) 3000003) &
  not (ne (int_mul x (int_add y 2)) 3000009)
%query all p _ _
```

Each product alone admits an interval too wide to enumerate. Their
difference is `2*x = 6`, giving `p 3 1000001`. Bounds suffice even
when neither product has an exact value. Write `q(v) = (r-u)*(s-v)`
in signed root coordinates. If `v < w`, then

```
q(v) − q(w) = (w−v)*(r−u)
L(v) ≤ q(v), q(w) ≤ H(w)  ⇒  r ≥ u − floor((H(w)−L(v))/(w−v)).
```

The [observer](src/affine/secants.rs) uses the initial endpoints from
the existing product scan. It requires the same anchored root and zero
and the same second root. Reversing the offsets gives the upper bound.
The live queue can then use either endpoint. The original products
remain active for every witness. If both products are zero, fixing
`x = 0` still leaves `y` open.

The [signed secant laws](formal/ProductSecants.lean) compare points by
integer cross products. The [upper hull](formal/SecantHull.lean) can
discard a point below a segment because every line above both endpoints
is also above that point. Binary search locates the minimum slope to
the current upper endpoint. Only that slope needs division.

At each repeated offset the [sweep](formal/SecantSweep.lean) keeps the
largest lower and smallest upper endpoint. It tests the upper endpoint
before inserting the lower one, so no point is compared with itself.
[The grouping theorem](formal/SecantGroups.lean) proves that the two
passes admit exactly the root values allowed by **all** eligible pairs
of initial observations, including reversed arguments and missing
endpoints. It makes no claim about later narrowing by the live queue.
See the [comparison counts](PERFORMANCE.md#many-products-with-a-common-factor).

The target can be unknown too. Suppose three equations give

```
x*y = t
x*(y+2) = t+6
(x+2)*y = t+2000010
```

Within one [signed target group](formal/ShiftedSecants.lean), subtracting
observations cancels `t`. Here the second and third equations compared
with the first give `x = 3` and `y = 1000005`. All three original
coordinates still belong to the witness. After binding `x` the next
search sees `3*y = t` and `5*y = t+2000010`. It can recover the same
bound on `y` by representing each literal scale `k` as `0 − (−k)`.
This constant peer has no slot to choose. Negating its offset and
reflecting the interval together can normalize an opposite target
sign. With a variable peer the signed target identities must agree.

The [product scan](src/affine/products.rs) also indexes inequalities
and bounded differences. For a product equal to `σ*r+b`, an interval
on `r−τ*t` supplies an interval on the product minus `σ*τ*t`. If several
products share `r` and several differences bound it, the scan keeps the
direct observations on `r` and leaves the differences in the ordinary
queue. This avoids expanding all combinations. A finite support can
still be unresolved when recovering it requires that extra inference.

A scaled comparison can reveal an endpoint only **after** the first
scan. Suppose two intervals constrain `2*(x*y−x)` and twice the
difference `x*(y+h)−x`. Dividing by two gives intervals on
`x*(y−1)` and `x*(y−1+h)`. Subtracting now bounds `h*x`. A repeated
sum `r+r` supplies the same bound through the difference `r−(−r)`.

If the queue, sparse windows and additive regions still leave the
choice open, the observer spends one visit per retained group.
It reads signed differences from a single snapshot. For absolute
endpoints, groups with the same anchored root work together. When
that root supplies another group's product output, the consumer
can use its newly tightened interval, clipped to the same size limit.
A known interval on `r−σ*t` can now bound `r` by adding the new interval
on `σ*t`. As in the initial scan, the observer follows this link only
if `r` has one product or one difference. A shifted factor uses its
comparison slot for bounds only.

For example, let an earlier group place `a` within `w` of `A`.
The interval may be too wide for direct enumeration. If `u*v = a`
and `u*(v+h) = K`, a later group can divide the interval
`[K−A−w,K−A+w]` by `h`. When `|h| > 2*w`, at most one integer
`u` survives.

Each supplier releases its readers once. Cycles and groups still
waiting on them use the same snapshot after all acyclic updates.
Finally the observer wakes the original readers of tightened roots,
in root order, with the remaining queue credits. A later change
does not trigger another slope calculation.

This can change a search address. Save the following query as
`bands.no` to see the distinction.

```
p : int -> int -> int -> int -> type = b a v u =>
  lt -1 (mul 2 a) &
  lt (mul 2 a) 12000001 &
  lt 53999999799997 (mul 2 (mul a b)) &
  lt (mul 2 (mul a b)) 54000000200003 &
  lt 54000005799997 (mul 2 (mul a (add b 1))) &
  lt (mul 2 (mul a (add b 1))) 54000006200003 &
  not (ne a (mul u v)) &
  not (ne (mul u (add v 1000000)) 13000000)
%query all p _ _ _ _
```

At commit `3043410`, `no --bits - bands.no` requested one of
four choices. Only `--bits 10` succeeded, with interval `[2/4,3/4)`.
The new bounds remove all three dead leaves. The empty prefix now
returns `p 9000000 3000000 300000 10` on `[0/1,1/1)`. Replaying
an old bit string can therefore consume fewer bits or reach a
different leaf. Use the original search version to replay its tree.

With `no --draw-answers --trace-draws --seed 19 bands.no`, the
trace shortens from four draws to one. The successful path gains
mass from `1/4` to `1`. Both searches have one checked witness
and one distinct answer, whose probability stays `1/1`. Uniform
answer draws count keys independently of search path mass.

### Discovering finite inputs after propagation

A suspended scalar branch can still have finite runs for every
independent input. Consider this example.

```
p : int -> int -> int -> type = x y k =>
  lt (int_mul (int_add x x) (int_add x k)) 30 &
  lt (int_mul (int_add y y) (int_add y k)) 30
%query all p (sub 1 X) (int_add Y 2) 2
```

With `k = 2`, both public coordinates range from −4 to 2. The original
inputs are `X = 1−x` and `Y = y−2`. The 49 paths have distinct keys.
Weights apply to the chosen input values. For example, `--weight 5=2`
doubles the weight of the choice giving `x = −4`.

Only after all earlier arithmetic choices, including the final
observer refresh, have declined does the solver try the
[polynomial restrictions](src/solver/polynomial.rs) used by
[ranked answers](#independent-polynomial-components). Discovery
starts at the first original address of each class without a producer,
including private inputs. Every pending goal must be scalar. A positive
choice requires finite coverage of every remaining free coordinate.
The discovery budget pays for heap slots, active guards
and definitions, newly determined results and candidate axes.

A single impossible guard or empty set of local runs rules out the
whole conjunction. For example, excluding all seven values of `x`
above still refutes the branch if the only restriction on `y` is
`0 < y` or `y³ < 7`. Restoring `x = 2` leaves either query unresolved.
An unsupported degree, rank overflow or exhausted budget cannot
establish emptiness. A failed clause keeps its share of the decoder
interval. Direct answer selection can conclude `no_answer` this way
only after entering the single eligible scalar clause.

A class can have several producers. For example, the simultaneous
equations `y = x²`, `y = 2x` and `z = y²` allow `x = 0` or `x = 2`.
Substituting the first equation into the third gives a quartic.
Using the second gives a quadratic and leaves `x² = 2x` to check.

[Discovery and direct ranking](src/solver/origins.rs) run sole
producers as their inputs become available. At a disputed class,
they keep the lowest degree among ready proposals, comparing the
actual coefficients after arithmetic and signed projection. Thus
`(x+1)(x−1) − ((x+2)(x−4)+7)` gives the same affine proposal as
`2x`. A local polynomial precedes a deferred result. Ties keep the
first ready proposal. Only a strict improvement adds another queue
entry, so each class has at most four entries. Every original
definition remains a constraint, including losing proposals.
Multiple ways to derive one slot create no additional search paths.

Closed cycles can lack a producer-free input. Discovery then follows
the original slots through their links and walks the still blocked
reads. A read can carry a choice forward when the other operand is
already known or shares its class. Trying the starts of these walks
in reverse lets a cycle supply an earlier downstream result. The
walk only proposes inputs. Substitution into every equation,
including those producing the proposed inputs, must still give
finite runs. For example, `x = 2y` and `y = x² + 5y − 8` give
`y² + y = 2`, allowing `y = −2` and `y = 1`. Replacing the second
equation with `y = x − y` leaves the branch unresolved. Each
visited link, class and incident read costs a discovery step.

The same finite choices can support guards involving several
inputs. Add `x + y < x*y` to the two bounded tests above. Once
both operands have a known source, their sum and product are
determined, yet neither belongs to one axis. Discovery holds back
those definitions and the comparison when intersecting local
bounds. This first check asks for finite runs on every input.
All the held goals run in ordinary search. Direct
ranking requires independent components and still declines this
query.

Search chooses the fewest surviving values, breaking ties by
original address. It binds one value through the ordinary choice
mechanism. All original goals wake and run again. This preserves
existing choices and permits both signed witnesses and genuine
duplicate proofs. For example, the following query has two signed
inputs and seven possible constructor arguments, hence fourteen
paths and just one answer key.

```
p : int -> type
c : 0 h : int. lt (int_mul (int_add h h) (int_add h 2)) 30 -> p 4
%query all p (int_mul X X)
```

### Following integer scales across a suspended component

Some equalities transmit an exact scale without bounding either
endpoint. For example, `2x = 3y` and `5y = 7z` leave all multiples
of `(21,14,10)` possible. Adding `11z = 13x − 163` selects exactly
that triple. Changing 163 to 162 leaves no integer solution.

When finite discovery has also declined, the solver reads the
[same additive rows](src/affine/forms.rs) on the original equations.
After combining signed views it keeps equalities
`u*x + v*y + c = 0` with two distinct roots and nonzero scales.
The [walk](src/affine/scales.rs) indexes both endpoints, starts at
an original root `t` and visits each edge once in either direction.
An observation `d*x = a*t + b` with `d > 0` gives
`(v*d)*y = (−u*a)*t − u*b − c*d`. Normalize the denominator sign.
A common divisor of the new slope and denominator must also divide
the offset. This rules out `2x = 4y + 1` even without a cycle.

Returning to an observed root gives a linear equality on `t` by
cross multiplication. An identity leaves the seed free. A mismatch
or a nonintegral quotient rules out the branch. Once a seed is
forced, every observation must read back an integer allowed by its
root domain. The solver submits these values together as ordinary
equalities and wakes the original goals. This creates no decoder
choice and leaves earlier choices unchanged.

The walk charges rows, roots, incident reads, Euclidean steps and
final substitutions. An observation exceeding the existing limb
limit after cancellation drops that edge from the walk. All
original equations remain active, including edges omitted here.
The signed forest still merges only unit-affine views. The
[observation laws](formal/ScaledObservation.lean) cover transport,
cancellation, intersection and exact readback. The Rust traversal
and source extraction are checked separately.

An acyclic component can also fail. Suppose `w = 4−z`, `v = 5z`,
`z = 3x` and `w = 3y`. The signed forest first identifies the reflected
coordinates `z` and `w`. Starting the scale walk at `v` then requires
both `15x = v` and `15y = 20−v`. Each allows a residue class of
integer seeds. Their intersection is empty. Replacing 4 by 3 leaves an
unbounded family and the query stays unresolved.

When no finite axis or cycle assignment is available, the solver
retains the guards of all intermediate reads. Start with all seeds
`t = k`. Given `t = r + s*k`, an observation `d*x = a*t + b` requires
`(a*s)*k + (a*r+b) = d*x`. The [same integer progression solver](src/solver/progression.rs)
used for two-pivot agreement gives every allowed old parameter
`k = u + v*j`. Continue with `t = (r+s*u) + s*v*j`. Each physical
coordinate is now integral along the remaining progression. If one
coordinate's bounds and holes leave a single value, it determines the
seed. Exact readback still checks every original observation. A
parameter never acquires a decoder weight or an answer position.

The optional pass runs only on components with a retained denominator
greater than one. Its allowance counts all `n` stored representatives,
including the seed and observations with denominator one. Translations
and reflections of the same root share one entry. The pass charges two
visits per representative and allows at most `2n` more steps shared
across Euclidean remainders and explicit holes. A forced seed pays
another `n` for readback.
The existing limb limit applies to each retained progression. Exceeding
either limit yields no new assignment or rejection. The [weighted
test](tests/decoder.py) checks the original choice intervals and LF
inputs on a narrow outer choice with wide inner domains.

### When finite choices determine the remaining inputs

One bounded coordinate can suffice. Take the earlier bound
`2x(x+2) < 30` and add `2x = 3y`. For each of the seven values
of `x` there is at most one `y`. Ordinary inversion accepts
`(−3,−2)` and `(0,0)`. The five nonintegral cases remain failed
decoder paths with their original share of the interval.

If neither independent choices nor forced integer scales apply,
[discovery](src/solver/polynomial.rs) marks the inputs
with finite runs and follows the original definition ports. A
mark means that two solutions agreeing on the marked inputs also
agree at this slot. Both operands determine the result. In the
other direction a sum or difference and either operand determine
the other. A doubled input is also determined by its sum. A
product requires a known nonzero multiplier to run backwards.

For example, let both `x` and `z` have the seven-value bound,
with `xy + x = z`. A mixed result may have its own independent
bound. If the first walk stalls, one further pass lets each
mixed output start a local coordinate and repeats the same test.
With `x = 0` and `z = 0`, every `y` works. Adding `x ≠ 0` makes
the inverse usable. For a multiplier `v(r)` on an axis `f(r)`,
zero is impossible when `f(v⁻¹(0))` has no rank. Thus a
caller writing `x = 1−X` must exclude `X = 1`.

The walk pays for the incident definitions and their activations.
Only after every free slot is marked may the solver choose one
actual input and replay the original goals. This check establishes
neither a Cartesian ranking nor an empty support. The
[inverse laws](formal/LateInverse.lean) cover each oriented
equation. The [coverage laws](formal/LateSupply.lean) justify
the zero test and the chosen finite source coordinates. They do
not prescribe the internal order of temporary assignments.

### Bounding the work after a finite choice

A quadratic bound can also supply a seed for a higher-degree
test. For example, `2x(x+2) < 30` limits `x` to seven integers.
The ordinary solver can compute `y = x³` and check `y < 2` at
each one. It never needs to invert the cubic.

For a residual beyond the quadratic representation, the
[interval check](src/solver/magnitude.rs) starts from one
proposed input and the literal slots. Its first and last legal
values enclose the seed. The same original-port walk now bounds
each newly determined slot by signed interval arithmetic. It
checks the existing limb limit on both endpoints and separately
on the right-hand side of every equation. A small prebound output
or a later cancellation cannot excuse a large intermediate.

Each supplying equation leaves all its ports known, so it can
supply at most one fresh slot. Requiring exactly as many equations
touching unassigned slots as there are slots to fill excludes
competing writes, including on branches that fail. The first pass
can invert a product using a nonzero literal or a nonzero seed.
The check pays one final visit per equation in addition to the
queue work. A failed size check leaves the branch unresolved.
Success authorizes one ordinary choice and retains every guard
for replay.

A complete single-input component can also pass with competing
writes. Take `y = x²`, `y = 2x²−2x` and `2z = y²`. Comparing the
two definitions of `y` already restricts `x` to 0 or 2. The solver
knows the original slots for `x` and `y` at every rank. It still
checks the signed interval bounds for every computation, including
the square of `y`.

When every equation within this polynomial component has been
checked, only the remaining slots need distinct suppliers. Count
each original equation touching at least one such slot once. If
that count equals the number of remaining slots and the directed
walk supplies them all, each of those equations owns a different
destination outside the component. A competing prefix cannot use
one of them to overwrite a value inside. Ordinary search still
checks the guards and exact divisibility. Changing the second
definition to `y = 2x²−3x` moves the second root to `x = 3`.
The check `2z = 81` fails with that input's original weight. If
3 is the only seed, dividing 81 by 2 rounds the lower endpoint
up to 41 and the upper one down to 40. For the magnitude check
alone, the solver keeps the span from 40 to 41. Exact division
in search still rejects the assignment.

Two higher-degree writers can require more work. For `y = x²`,
both `z = y²` and `z = (x*y)*x` give the same quartic. If the count
test fails, the solver can replay the recorded writes on each
legal seed and verify every original arithmetic equation. A
consistent full row forces every other legal arithmetic prefix
to agree on its assigned slots.

A cold decoder can repeat discovery at each address. To limit
the extra work before the first choice, the solver prices this
pass before examining a single value. With `R` legal ranks,
`W` recorded writes and `E` original equations the cost is
`R × (1 + W + E)`. If it exceeds the local replay limit, the
solver declines the pass even with a large `--steps` budget.
Otherwise each attempted rank also charges `1 + W + E` steps.
An incompatible trial leaves the question open. Running out
of steps reports exhaustion.

[DirectedBounds.lean](formal/DirectedBounds.lean) checks the
interval transfers and the final computation bounds.
[ProducerOwnership.lean](formal/ProducerOwnership.lean) and
[ExteriorWrites.lean](formal/ExteriorWrites.lean) relate the
counts to distinct supplying equations. The second law assumes
the retained equations hold at every legal rank.
[PointReplay.lean](formal/PointReplay.lean) checks complete rows,
their cost and the safety of competing prefixes.

#### Independent residual components

Suppose two copies of the quartic example use independent inputs
`x` and `a`, with outputs `z` and `c`. A comparison such as `c < z`
can reject an assignment after both outputs are known. It never
assigns either one. An equation such as `c = x*z`
can transmit a value between the two computations.

If the narrowest finite input cannot determine all the slots,
the solver can try the finite inputs together. A single walk of
the [original equations](src/solver/magnitude.rs) labels each new
slot with the seed responsible for all its mutable operands.
Literal ports need no owner. The solver checks agreement on
every mutable port of every equation, including a destination
that already had a value. A missing slot or a disagreement
blocks this route.

The solver checks each owner's equations in their original order.
The replay limit applies to the sum of `R × (1 + W + E)` over
only the components needing point checks. It never constructs the
product of the candidate sets. A successful check permits one
ordinary choice at the narrowest input. Weights and proof reads
refer to the original slots, and every comparison stays live.

[ProducerSections.lean](formal/ProducerSections.lean) projects
the assignment order and guards onto the physical owners.
[TrialLedger.lean](formal/TrialLedger.lean) accounts for the
shared replay limit and step budget.

#### Inverting a computed divisor

Let `x` range from −4 through 2, excluding −1 and 1. Consider
`y = x²`, `d = H²(y−1)` for a positive integer `H`, and
`d*z = d*y`. The interval enclosing `d` includes zero. On the
legal ranks the smallest `|d|` is `H²`, attained at `x = 0`.
Hence `z = y` at all five inputs. Restore either excluded rank
and `d = 0` there, so the equation leaves `z` unconstrained.

Ordinary writes run first. A product still waiting for one input
can use a computed divisor from the same checked component. The
solver splits the divisor's polynomial at its turn and at sign
changes, using the [answer profile scan](src/solver/line.rs).
On each resulting monotone piece the nearest value to zero
occurs at an endpoint. The solver tests each start, its predecessor
when present, and the last rank. It charges one visit per distinct
endpoint in addition to the profile scan, then caches the minimum
for that physical slot.

Only a positive minimum `m` permits inversion. If the product lies
in `[l,h]`, the missing input has magnitude at most
`floor(max(|l|,|h|)/m)`. This sharper bound can keep the final
forward multiplication within the limb limit for a large `H`.
The assignment must also pass the exterior count or a complete
point replay. This protects the divisor even when a competing
writer runs first on a branch that later fails. Ground search
still checks every equation and exact remainder.

[QuadraticMinimum.lean](formal/QuadraticMinimum.lean) checks
the endpoint minimum. [InteriorDivisor.lean](formal/InteriorDivisor.lean)
and [ExteriorWrites.lean](formal/ExteriorWrites.lean) check the
multiplier bound along competing assignment prefixes.

### Checking a possibly zero multiplier

Suppose `xy = z` and `x` still has a rank for zero. With `z ≠ 0`
there cannot be a solution at that rank. The same argument works
for `z³ ≠ 0`, or for a guard on `x³`. But `y ≠ 0` leaves infinitely
many possibilities when `x = z = 0`.

After the other choices fail, a [zero probe](src/solver/zero.rs)
temporarily supplies zero at the multiplier's original slot.
It starts with the literals, follows the affected definitions
and tests guards only when all their arguments are known.
Multiplication by zero fixes the result without reading the other
operand. A mismatched result or a false guard excludes that zero
case. An unfinished or over-limit computation establishes nothing.
The solver shares an incidence index across probes, charges each
visited occurrence and rolls back the temporary values after each
hypothesis.

For a higher-degree guard the bounded region can meet the remaining
equations at one free slot. Each outside equation must still be
waiting before that slot is supplied. Once supplied, its value
is fixed. This allows an input such as `x = 1−X` to bound a guard
on `x³` while the outside product reads `x`. The bounded region
still checks each supplying equation and every computation inside
it. The [boundary](formal/ProducerBoundary.lean) and
[zero probe](formal/ZeroProbe.lean) laws cover these two checks.

The hypothesis only justifies an inverse on successful rows.
Search replays the actual zero choice and retains its failed
interval. No probe removes ranks or publishes an answer.

#### Refuting a zero at an original rank

When a computed divisor vanishes, the product may still rule out
that input. Take `−4 ≤ x ≤ 2`, `y = x²`, `d = y−1`, and
`z*d = y*d+3`. At `x = −1` and `x = 1` the equation requires
`0 = 3`. With `y*d` alone on the right, either zero leaves
`z` arbitrary.

Only after existing choices decline can the solver try this
refutation. It records zero ranks while checking the divisors.
A product may still be waiting for its result from a blocked
inverse. The solver inspects the known multiplier of each such
product once per physical slot. For example, with
`(x+1)z = (x+1)x²+3` and `(x−1)w = z`, both possible zeros
can be tested before either inverse runs.

Each distinct rank supplies only the corresponding original
input to the [zero probe](src/solver/zero.rs). The full equations
and guards stay in force. A proved conflict removes that rank.
A live zero or an inconclusive probe cannot justify a removal.
If one input loses all its ranks the clause fails immediately.
Otherwise the solver tries the bounded assignment check again
on the surviving runs. This work includes the axis index, the
additional multiplier profiles, each selected rank and the probe
visits. Updating an axis costs one visit per original run and per
removed position.

An earlier decoder choice keeps its address and weight. Its
failure can consume the remaining interval without any new
bits. When no address has yet been allocated to `x`, the first
example starts with five candidate ranks. Two then fail exact
division at `x = −4` and `x = −3`. If direct bounds have
already exposed all seven values of `x`, the two zeros also
remain ordinary failed paths.

[ConflictRanks.lean](formal/ConflictRanks.lean) checks the
refutations, and [RunOmission.lean](formal/RunOmission.lean)
preserves the order and original values of every surviving rank.

### Comparing repeated reads of one missing input

In `x*y = 2*y + z`, both sides may still need `y` after `x` and
`z` have finite runs. Fix their values and compare two possible
solutions. Their left sides differ by `x*(y−y′)` and their right
sides by `2*(y−y′)`. Hence `y = y′` whenever `x ≠ 2`.

The [difference walk](src/solver/differences.rs) starts with
coefficient one for a single remaining input and zero for each
known slot. Sums and differences propagate in either direction.
A product can use a literal, a signed view, or an already derived
polynomial of a finite pivot. The walk keeps coefficients through
degree two over one pivot. For example, `(2*x)*y` and `x*(2*y)`
both carry the coefficient `2*x`. Each producer refers back to its
original pivot slot, even if filtering out other axes changed their
positions in the list of finite runs.

At the possible zero `x = 2`, the [probe](src/solver/zero.rs)
keeps `y` symbolic. Cancellation fixes `z = 0`, so a guard
`z ≠ 0` excludes the case. If `x = 2` and `z = 0` are compatible,
all values of `y` remain possible and this test cannot authorize
the split. For `x²*y = y + z`, both `−1` and `1` are possible zeros.
Excluding either one still leaves the other. The [root check](formal/Fiber.lean)
uses the same integer quadratic inverse as a disequality and tests
only the distinct roots still in the pivot's runs. There are at
most two and no enumeration of pairs of ranks.

Each reading also bounds the constant term obtained at `y = 0`.
Since the difference of coefficients has magnitude at least one
on any solution, the largest absolute difference of constant terms
bounds `|y|`. A [forward pass](src/solver/magnitude.rs) checks the
original computations against the limb limit, joining the ranges
of all writers before releasing readers. A large intermediate still
matters when it cancels. Cyclic or incomplete bounds decline this
route. Search retains the original input labels and rechecks the
two sides at each choice.

To bound a shifted quadratic, the [producer calculation](formal/FiberLabels.lean)
intersects its ordinary image with the image computed relative
to the first legal input when that translation fits. This retains
the cancellation in `(x−h)²` across a narrow range near a large
`h`, without loosening the limit on intermediate values.

The [recovery](formal/FiberRecovery.lean), [singular case](formal/ZeroProbe.lean)
and [writer bounds](formal/WriterBounds.lean) laws cover these checks.

### Comparing coefficients on two independent pivots

Consider `x*y = z*y + w` with finite runs for `x` and `z`.
Any solution with `x = z` must have `w = 0`. If the difference
of the two constant terms excludes zero, the remaining input
`y` is therefore unique for fixed values of the marked slots.

The solver keeps comparisons of two pivots until the earlier
single-pivot checks have failed. For linear coefficients with
equal slope magnitudes, equal values require a translation or
reflection between the two pivots. A fractional offset rules out
equality. For an integer offset the solver compares the two sorted
run lists, reversing the second list under reflection. Each paid
comparison finds an overlap or advances at least one list. This
takes at most the sum of their run counts.

Unequal scales also need just one integer parameter. For
`a*r + b = c*t + d` with both scales nonzero, the
[progression solver](src/solver/progression.rs) computes a positive
common divisor `g` and checks `a*u + c*v = g` together with both
exact divisions. If `g` does not divide `d−b`, the coefficients
cannot agree. Otherwise it finds one integral pair `(r₀,t₀)`.
Every solution has the form

```
r = r₀ + (c/g) k
t = t₀ + (a/g) k
```

Indeed, `k = u*(t−t₀) + v*(r−r₀)`. The two lists can now be
compared in `k`. Round each lower endpoint up and each upper
endpoint down, reversing the second list when the signs differ.
A run containing no point of the progression costs one visit to
skip. For example, `2r = 3t` in the seven-value bands can only hold
at `(0,0)` and `(−3,−2)`. Excluding `r = 0` and `t = −2` removes
both, even though the real intervals still overlap.

If the lists overlap, the solver represents both pivots using one
symbol `T` and keeps the missing input `Y` independent. For unequal
scales it centers this representation at the first common point.
A probe can carry `A(T)*Y+B(T)` with both coefficients at most quadratic
in `T`. It may cancel matching nonconstant parts before comparing
values. For example, a guard `x < z` fails on the whole diagonal.
If the singular case remains possible, that comparison supplies
no choice. The solver remembers the result for this pair of
original slots and signed view during the current walk.

If checking the original writers fails at origin zero, a shifted
input such as `y = 3−Y` may still work at `Y = 3`. The solver
tries once more when the participating affine factors have a
common zero `C`. It then bounds `|Y−C|`, restores the interval
in the original coordinates and repeats the same writer check.
Each Euclidean remainder and each comparison consumes work. A
size or work limit never proves that a singular case is impossible.

The [coefficient comparison](formal/FiberCross.lean),
[integer parameterization](formal/Progression.lean),
[run intersection](formal/RunIntersection.lean) and
[symbolic readings](formal/ProbePlane.lean) laws justify these
tests. The [recovery law](formal/FiberRecovery.lean) restores the
input coordinates. The original equations and guards still check
every row.

### Rejecting impossible arithmetic branches

Before splitting a finite domain, plain depth-first search can
[check residues](src/residues.rs) of delayed sums, differences and products. For any
solution `v`, each mask for a variable `X` must contain `v(X) mod m`,
where `m` is the chosen modulus (currently 64).
Addition, subtraction and multiplication commute with reduction, so the solver can
intersect the masks produced by several equations for one variable.
For example, `S = 2*X` and `S = 2*Y+1` have disjoint residues even
when their ranges overlap.

On a bounded interval of at most `m` integers, each residue has a unique
representative or none. The solver can remove holes before rotating the mask
by the lower bound, even for negative or multiword endpoints. A wider interval
starts with all residues. The fallback enumeration of untyped inputs from
zero supplies no lower-bound evidence for rejection.

When both inputs read the same wire, the solver pairs each shared
residue only with itself. This [diagonal image](formal/ProjectionImage.lean)
gives doubles for `X+X`, zero for `X-X` when the input is nonempty, and
squares for `X*X`. Even a full mask takes at most 64 pairs. Equal bounds
alone cannot justify this rule. If `X` and `Y` both range from 0 to 1,
`X+Y` can be 1 while `X+X` is always even.

During plain DFS, two different free inputs can also share a root
in the [current signed affine forest](src/affine.rs). For example,
`Y=63−X` makes `X*Y` even. So does `Y=X+1`. With `X,Y,Z` all in
`[0,63]`, either link rules out `X*Y=2*Z+1` before branching.
Removing the link admits 140 original tuples.

When `Y=c±X`, the solver pulls the right mask back through the link
and visits at most 64 matched pairs. Checking the inputs of one
equation with two distinct free wires uses at most two forest
lookups and two paths to their roots. Union by size bounds each path
by the logarithm of the number of registered wires. Each edge needs
only the sign and low six bits of its offset. The test adds no new
passes or permanent facts. The decoder still sees the original choices.

Product outputs may also share a root. Take `Y=X+1`, `S=X*Y`,
`S=V+1` and `V=2*Z`. Both products are even. Expressing their masks
in the same coordinate gives disjoint parities. This also works if
`S=V+1` appears before either product or no variable has a finite
window.

A fixed or previously encountered destination suggests competing
writers. A guard can also trigger this hint. Only a checked empty
intersection rejects. When there are narrow inputs, the existing
forward sweep contributes its product masks. Otherwise the existing
[product pass](src/affine.rs) can start with a shared input root, a
repeated wire or an even literal multiplier. Each eligible equation
uses at most 64 pairs and may also read its output path. A product
without an output link can be skipped because each unrestricted
product image contains zero.

The table keeps the first output root inline and a tree entry for
each further contributing root. A meet costs a logarithmic lookup
and a rotation or reflection followed by intersection. The table
expires with that pass. It supplies no values or decoder choices.

A literal scale can connect **different** input roots. For example,
`Y=3*X+2` forces `X*Y` to be 0 or 1 modulo 4, while `Y=5*X+2`
allows 0 or 3. Given signed links `A=f(X)` and `Y=g(B)` around
`B=k*A`, each residue of `X` gives one product
`X*g(k*f(X))`. This direction also works for even `k`. The solver
meets that image at the product's signed output root. The two input
roots stay distinct and retain their own integer witnesses.

The optional join counts literal scales and distinct free-input
products with free outputs during collection. It needs the competing
writer hint, both kinds of occurrence and at most 64 such occurrences
in total. The existing active pass records their equation positions.
After cheaper tests, the solver drops same-root pairs and products
without a signed output link. If both kinds remain it sorts by
unordered root pair and equation position. Each group takes its
first scale and tests each product once, in either operand order.
Other scales may reveal contradictions that this choice misses.
Unmatched pairs and declined joins add no conditions.

With `n` eligible occurrences this costs `O(n)` temporary records,
`O(n log n)` comparisons and at most `64n` additional residue
pairs. Each occurrence uses a bounded number of signed forest reads.
Only the low limb and sign of a scale or shift are needed.

If multiplication of independent wires would inspect more than 64 residue pairs,
[fold each mask](formal/MaskFold.lean) onto half the period and count
again. Even two full masks fit at period eight. Multiply the remaining
classes and repeat that result across the original period. For example,
`4*I+1` times `4*J+3` must be 3 modulo 4. This can rule out a target of
`4*K+1` before choosing a value, even though both sides are odd.

An empty intersection rules out the whole branch. Folded products can
leave extra possibilities. Surviving branches
still need exact checks. [Tests](tests/residues.py) compare answers with
enumeration. Bit decoding and sampling skip this pass so a failed branch
keeps its original address.

## Arithmetic decoding of search paths

In a file with [synthesis requests](LF.md#addressing-synthesis-choices),
one address covers the bindings and the subsequent query derivations.
A failed query can send ordinary search back to a different binding.
For a first-order query on its own, default search starts depth first.
When a path uses its slice of the remaining steps, the
[solver](src/solver/fair.rs) saves its current continuation and gives
a waiting sibling a turn. Resumed paths get longer slices. Copying a
sibling's prefix costs steps, and all paths share the query budget.

A later sibling can therefore answer first. For example, if the first
rule for `p` calls a looping relation and the second proves `p 7` directly,
the solver can still return `p 7`. With `%query all`, it can report that
answer followed by `budget_exhausted` while the loop remains live.
A completed enumeration keeps each successful derivation, including
repeated answers, but the order can change when a path yields.

One address can cover several queries, with or without preceding
synthesis requests. Each query has its own variables. The next query
continues with the remaining interval. A successful path prints the
answers in source order. Proof export checks the whole sequence, and
`--proof-graph` requires typed queries. The separate `--draw-answers`
census still accepts only one typed scalar query.

For typed calls the same address can select [LF proofs](LF.md#shared-unknowns-in-higher-order-judgments)
or first-order computations, including a proof that combines a
numeric comparison with a function premise. A missing projection
can leave an interval `unresolved`. A compatible checked proof at
another address remains available. Ordinary scalar calls keep their
existing intervals and weights. A distinct-answer draw requires
complete coverage and can refuse a query that has a checked answer.

The [decoder](src/decoder.rs) assigns a half-open subinterval to each
surviving choice. The root occupies `[0,1)`. A node with `n` equally
weighted children cuts its interval into `n` equal parts in branch
order. Forced steps leave the interval unchanged. The integer endpoints
use No's growable arithmetic.

```sh
no --bits 01 examples/bits.no
no --bits 011 examples/bits.no
no --bit-depth 3 examples/bits.no
```

The prefix `01` represents `[1/4,1/2)`. It straddles the boundary at `1/3`,
so the decoder requests another bit. `011` lies entirely within the middle
third and then within its left half. Its output is

```
011 [2/6, 3/6) pick 20
```

The printed interval is the full path's share, which may be wider than
the prefix. `--bits -` supplies no bits. Only genuinely ambiguous decisions
read bits. Equal branch weights do not imply equal solution weights.

### Drawing without replacement

`--draw` starts each probe at the root and samples from the unexplored
mass using pseudorandom fair bits. The [frontier](src/frontier.rs) stores
maximal live binary prefixes. A prefix of length `d` has mass `2^-d`.
The sampler uses a count per depth and fair bits to select a prefix in
proportion to its width. Only the two endpoints of a removal can require
splitting an existing prefix.

On success or failure the decoder deletes **the entire interval** of
the completed path. Adjacent deletions have no intervening node. Two
derivations returning the same value still have separate intervals.
`--bit-depth K` bounds address precision for this sampling procedure.
Without proof output it lists the successful paths it reaches, even
for a single query. A path whose answer cannot be rendered within the
output limits can report `unresolved`. Proof output stops at one complete
derivation.
If K bits straddle a boundary, the corresponding cell is set aside.
The result reports `depth_exhausted` if any live space remains unreachable.
All probes share the `--steps` execution limit. A relational probe pays
for the deterministic prefix from this limit. Its watchdog starts at
the first choice, when another path can make progress. Synthesis starts
its watchdog at the root. The first slice is 256 steps, independent of
the total allowance. Each further relational choice doubles the slice
up to 65,536 steps. Consuming more bits for one choice earns no extra
time.

On timeout the scheduler sets aside the whole current interval for this
round. It doubles the slice for subsequent probes up to the same ceiling.
A new round retries the remaining space with double the largest expired
slice, even above that ceiling. An expired slice never establishes
failure. For a finite tree, every round parks or removes disjoint
intervals. With sufficient address precision and no other resource
limit, the growing slices eventually cover every terminating path.
An unresolved path can still prevent a complete answer census.

For a supported single-answer typed query or a
[complete synthesis path](LF.md#two-bindings-and-a-query) with
single-answer typed queries, combine `--bits`, `--bit-depth` or `--draw`
with `--proof` for checked text or `--proof-graph` for a
[replayed LF graph](LF.md#replaying-compiled-lf-evidence). The certificate
contains the bindings and query proofs without their interval. Replay
depends on the source and the supplied terms. The bit path is specific
to the search strategy, clause order and propagation plan. Switching propagation
plans or learning a new constraint can change its meaning. Marking a
choice path finished is local to the current run. It is weaker than
proving a nogood that survives reorderings.

### Drawing distinct scalar answers

`--draw-answers` requires one direct typed query with `nat` or `int`
arguments. Consider this program.

```
p : nat -> type
alias = 1
a : p alias
b : 0 i : nat. lt i 3 -> p 1
c : p 2
bad : lt 1 0 -> p 0
%query all p _
```

With `--weight a=2 --weight b=4`, ordinary `--draw` prints five successful
paths. The [answer table](src/decoder/answers.rs) checks each
derivation and reads back the ground LF arguments in source order.
The key contains their sorts and exact signed values. Unfolding `alias`
gives 1, and the private parameter `i` contributes no coordinate. The
table survives loss of search checkpoints. `--trace-draws` reports
the following totals, with masses written in binary.

| Outcome | Paths | Sum of path widths |
| --- | ---: | ---: |
| `p 1` | 4 | 3/4 |
| `p 2` | 1 | 1/8 |
| Failure | 1 | 1/8 |

With synthesis, the decoder covers the whole tree of bindings and query
choices. The default synthesis depth is 4. Use `--synth-depth N` to
change it. If any branch reaches the bound with unexplored alternatives,
the census rejects the draw. The query must have the same
head, arity, scalar sorts and implicit positions under every assignment.
The walk charges numeric LF replay to the same `--steps` budget as the
search. Each key retains its first checked witness for proof export,
including every earlier binding and any `%inputs` trailer.

A definitive type mismatch during a later source check or a false
closed arithmetic decision counts as a failed interval. Both sides
of a conjunction must be decidable. A stuck comparison, malformed
declaration, rejected query certificate or incomplete search prevents
a draw, even if another path has already yielded a key. Exhaustion
with a checked query and no successful paths gives `no_answer`. If no
assignment reaches the query, the checker reports a diagnostic.

A few available numerals cannot bound a `nat` or `int` binding.
For example, with `%synth pick : nat` and `via : p pick`, choosing
`pick = 37` can prove `p 37` even when the only earlier names stand
for 1 and 2. The census reports `unresolved` for a numeric binding.
This includes cases where a later check might bound its value.
The [literal branch](LF.md#addressing-synthesis-choices) assigns a
finite path to each remaining literal. With live numeric paths,
`%query all` can show checked answers followed by `unresolved`.
An explicit `--bit-depth` limit gives `depth_exhausted` when it blocks
a path. A request for one address still reports its own result,
including a failed check or a request for another bit.

To draw from two alternatives, make the choice type finite and
compute its numeric value by cases.

```no
%data choice : type where
  one : choice
  other : choice
%synth pick : choice
digit : nat = choice_case {nat} pick <1, 2>
p : nat -> type
via : p digit
fixed : p 1
bad : lt 1 0 -> p 3
%query all p _
```

With `--draw-answers --weight via=2 --trace-draws`, the three paths
to `p 1` have total mass 1/2. The single path to `p 2` has mass 1/4
and the two failures share the remaining 1/4. Each visible key has
probability 1/2 of coming first. To obtain one proof, change the last
line to `%query p _` and add `--proof` or `--proof-graph`.

Some declarations leave their result family open until a caller
instantiates a parameter. For a mixed census at a rigid applied family
such as `p 4`, the [support check](src/core/frontend/support.rs) can
handle two cases. A method returning its class carrier requires coherent
evidence. A closed instance carrier reduces to a named type, so it cannot
be `p 4`. A transparent rule that returns its last premise can only
repeat a goal already proved. The kernel checks that projection at the
full declared type, including linear use, and checks conversion with the
implementation.

The checker collects a conservative set of possible keys from the other
active declarations. Their result arguments at the queried family must
be closed and numeric. Even a rule with a failing premise contributes its
result. After covering all intervals, the decoder requires a replayed
witness for every key in the union across assignments. A filtered query
can therefore fail this check when a declared key is unreachable. Other
open results, unsupported projections and stuck reductions prevent a draw.

Here `--trace-draws` reports `scope=distinct-keys` and the sampling
probabilities. It omits class path counts and masses because this check
establishes only the visible answer set of the active resolver.

Without synthesis, for one scalar clause with arithmetic guards, the solver first
[checks for finite bounds](src/solver/census.rs) on the displayed
arguments, the original inputs to computed arguments and any private
constructor parameters. Affine views carry endpoints and holes. The
solver then propagates which endpoints are finite through sums,
differences and products. For example, bounding `X+1` and `X*Y` still
leaves `Y` open at `X = 0`. Excluding 1 from `X+1` suffices to bound `Y`,
because then `|Y| ≤ |X*Y|`.

When the check succeeds, the usual plain `--draw-answers` path uses
a depth-first walk. Every successful derivation must pass LF replay,
and the solver must exhaust the stack before drawing from that table.
Independent scalar fields and products of univariate components can supply
[public ranks directly](#complete-permutations-by-rank).

With `--trace-draws`, weights, adaptive scheduling or mutation, the
decoder exhausts its range intervals on a fixed exploration seed.
This path also handles queries outside the bounded fragment and preserves
the choice of witness when proof export requires a particular private
completion. Each completed path contributes its exact dyadic width after
range rounding.
The widths of failures and all classes must sum to one.

Both walks use the same sorted typed keys and the same seeded draw.
Their step counts can differ. Unresolved work, exhausted resources or
a rejected certificate abort the run before any answer is printed. See the
[comparison](PERFORMANCE.md#collecting-checked-support) for costs.
For a computed argument, the key uses its checked value. For example,
the two inputs to `int_mul X X` that yield
4 share one answer class when `X` occurs nowhere else.

After coverage, `--seed` permutes the keys in a reproducible way.
The starting order is lexicographic in source argument order, including
implicit arguments. Each coordinate compares by its mathematical integer
value, so `-10 < -2 < 0 < 2 < 4294967296`. A seed from an older build
may select a different first key or proof for signed or wide inputs.
The change preserves the key set, path addresses, weights and certificate
verification. With `k` keys left, draw a
uniform index by rejection from fair bits and remove the selected key.
Each conditional probability is `1/k`, independent of derivation count
and path widths. Here each first choice has probability 1/2 under the
fair-bit model. `%query all` prints the permutation and `%query` prints
only the first value. For the latter, `--proof` and `--proof-graph`
export the same selected derivation as text or as a canonical
`NO-LF-1` graph. Both require a complete draw. An unfinished address
or an exhausted budget releases no certificate.

A [ranked witness](src/solver/census.rs) can supply this proof directly
when the single checked clause and the public rank determine every
original argument. The solver returns the exact certificate used for
LF key extraction, with the ordered `%inputs` trailer when needed.
For example, a displayed `X+1` determines `X`, whereas a displayed
`X² = 4` alone leaves two signed preimages. Multiple clauses, ambiguous
inputs or private fields with more than one legal value retain the
original discovery path. These choices can affect the proof even
when they do not affect the public key.

The table stores each distinct typed tuple once. It retains class counts
and aggregate widths for `--trace-draws` and one proof per key for either
proof format. A single draw selects its rank directly and formats only
that answer unless tracing. An unresolved branch can invalidate a
partial census.

#### Independent scalar fields

For plain draws, the solver can establish the complete support
as a [Cartesian product](formal/README.md#ranking-independent-scalar-fields).
For example,

```
p : nat -> type
c : 0 x h : nat. lt x 64 -> lt h 64 -> p x
%query p _
```

Here the 64 visible keys each have 64 witnesses. The greatest private
value works at every visible key. The usual random index therefore
selects the same key as sorting and deduplicating 4,096 checked paths.
For several visible fields the last field varies fastest. The solver
uses [ranked integer runs](src/scalar/projection.rs) to skip excluded
values within a field. Only the public cardinalities are multiplied.

[Admission](src/solver/census.rs) requires that ordinary root dispatch
actually enters the unique clause. The checked [LF telescope](src/core/frontend.rs)
must have scalar fields with primitive comparisons between one field
and a literal. Matching can identify several fields or bind them to a
numeric pin. The solver checks each newly ground guard before drawing.
Each free field needs a nonempty, explicit finite window satisfying all
its occurrences. The rectangle route excludes computed inputs. Named
definitions in guards, oversized public products and unresolved domains
retain the ordinary traversal, as do tracing, weights and adaptive
or mutated search. With `--proof`, each private coordinate must be
fixed or have exactly one surviving value after exclusions.

Each free coordinate contributes a digit at its first public occurrence,
including any implicit argument. A pin or a repeated occurrence can never
be the first difference between two keys. For example, if matching gives
`p {Y} X X 2 Y`, the digits are `Y` then `X`. The complete five arguments
remain in the checked claim and the returned key. A fully pinned query
with a legal private completion has one possible key.

Each field's legal values satisfy the same comparisons, so changing
the assignment preserves the constructor application or decision.
Its LF cost can vary with signs. A negative integer parses directly
whereas a nonnegative integer requires an extra `of_nat`. The checked
scalar telescope fixes the elaboration mode. Decimal digits cost no
LF steps here, and widening adds work during checking, comparison and
public key extraction. Repeated source variables need a single declared
sort. Their equality checks compare literal values directly or evaluate
both widenings. Numeric pins have a fixed replay cost. A signed literal,
even `(-0)`, cannot be narrowed to a natural. Taking the greatest legal
value of every field after excluding holes therefore gives a joint
upper bound on replay cost.

For a single draw, the solver selects a public rank and assigns each
private field its greatest legal value. It runs all original goals
and checks the selected certificate through the key read. If any
selected public sign differs from its maximum's sign, the solver checks
the worst-case tuple of legal maxima too. This extra check uses no random draw. Both checks must
succeed before returning a key. The cost argument relies on the current
Rust scalar projection and LF checker. The Lean proof establishes the
arithmetic coverage and rank laws for decoded statements.

The step budget covers root dispatch, head matching, variable-domain
restrictions, field bindings, remaining goals and the final answer.
It reserves the second replay when the public signs can vary.
If the direct plan cannot fit, the ordinary walk still applies. A
successful direct draw can use fewer steps than a full census.

#### A single affine class

The same plain draw can use a [single affine class](src/solver/line.rs).
For example,

```
p : int -> int -> type = x y =>
  lt -2049 x & lt x 2048 & not (ne (int_add x y) 8) & ne y 2
%query p _ _
```

Here `y = 8 - x` and excluding `y = 2` removes `x = 6`, leaving 4,095
keys. Every public and private value and every arithmetic intermediate
must be fixed or an exact view `±r + b` of the same bounded root. The
first varying public field determines the order, including implicit
arguments. A reflection reads the surviving root ranks in reverse.
Every key fixes its entire witness at the unique clause.

The solver checks the original LF declaration and forms the exact
linear residual of each equality and comparison. A unit coefficient
needs only a translation or reflection. For example, under `x + y = 0`,
requiring `x ≠ y` excludes the interior point `x = 0`. Other coefficients
use signed integer bounds and the [same inverse](#quadratic-guards-on-one-root)
as quadratic observations. Opaque premises and unfixed private choices
still require ordinary traversal.

At `x + y = 0`, each of two opposite endpoints can require a single
widening while zero requires two. The solver checks each [realized sign
pattern](formal/RunEnvelope.lean), including changes in hidden fields.

For a computed query, all arithmetic inputs and intermediate results
must also belong to the class. Every replay reconstructs `%inputs` in
original source order. Repeated uses of a computed result can have
different LF domains when each use checks independently.

```
p : int -> int -> type = a b =>
  lt -99 a & lt a 253 & not (ne (int_add a b) 203)
%query p (int_add X 1) (int_add Y 1)
```

Here `X + Y = 201`. Checking the private `%inputs` trailer costs one
LF tick per decimal digit. Of the 351 keys, only those with inputs
`100 101` and `101 100` require six digits in total. The solver tracks
each original input's digit count alongside its sign. Equal endpoint
profiles certify the intervening legal ranks because each such profile
occupies an interval. Otherwise the solver bisects the ranks until it
finds every adjacent change and probes the first rank of each new
profile. Removing holes before this search preserves that interval
property.

Within one joint profile the checker visits both operands, and literal
casts, repeated-variable comparisons and key reads have fixed shape.
The [profile coverage law](formal/RunProfiles.lean) proves the sampling
step. Its application assumes the Rust checker has these replay costs.

For a single draw, the plan reserves the bindings, original goal calls
and claims for all probes and the selected witness before drawing. If
coverage fails or the plan exceeds its budget, the ordinary walk applies.
Each probe goes through the full LF check and must return the expected
typed key. A failed check aborts the draw. When the probes would cost
at least as many checks as the entire support, the solver checks each
row once and draws from those checked keys in rank order. Otherwise
the solver checks the selected witness after all probes pass.

#### Independent affine classes

Several bounded roots can share one public tuple. For example,

```
p : int -> int -> int -> int -> type = a b c d =>
  lt -33 a & lt a 32 & lt -33 b & lt b 33 & ne b 1 &
  not (ne (int_add a c) 9) & not (ne (sub b d) 4)
%query p (sub 1 X) (int_add Y 2) (int_add U 3) (sub 2 V)
```

Here `a` and `b` contribute the two digits of a 64 × 64 product. Reading
them fixes `c = 9 − a`, `d = b − 4` and the original inputs
`1 − a, b − 2, 6 − a, 6 − b`. In general, each varying root contributes one
mixed-radix digit at its first public occurrence, ordered by that
field's value. Pins and later occurrences cannot decide the first
difference. The same [rank decoder](src/solver/census.rs) handles
independent scalar fields and reflected affine views.

The [ownership check](src/solver/origins.rs) requires a public pivot
for every varying component. It checks the original ports of each
active arithmetic definition and guard. Its varying operands must all
belong to the same component. A relation such as `a + b = c` on three
separately bounded roots still requires search.

A private component can supply a fixed part of the proof. In the
[constructor example](src/solver/private_spine.no), `h² = 9` and
`h ≠ −3` force `h = 3`. Its reflected alias `z = 1 − h` is therefore
`−2`. The solver binds both at their original argument positions,
including the implicit argument, without changing any public rank.

Only after processing every public field does the solver scan the
remaining slots for private roots without producers. It charges one
step per slot inspected in this scan. After all original restrictions
and holes, each private component must have exactly one surviving
rank. No survivor rules out the whole answer. Removing `h ≠ −3`
leaves two private choices and sends this example back to search.

For a first draw, the solver checks a reference row at public rank
zero. It then varies one digit at a time, holding all others fixed.
The cost model assumes the fixed scalar telescope charges a constant
plus separate costs for each literal visit and each input digit.
Consequently the greatest cost equals the reference cost plus the
largest increase on each digit. If several digits increase it, the
solver replays their joint maximum and requires the measured cost
through the typed key read to match the sum. A disagreement returns
to the ordinary census. A failed LF check aborts the draw.
The [phase tests](tests/bench/answer_trace.rs) compare visited sites
at each phase. Agreement at a single maximum would be insufficient
without checking independence first.

#### Quadratic guards on one root

A visible affine coordinate can also fix every nonlinear result.
In this example the first public field orders 19 keys.

```
p : int -> int -> type = x y =>
  lt 11 x & lt x 31 & not (ne y (int_mul x (sub 42 x)))
%query p (int_add X 1) (int_add Y 341)
```

The [producer pass](src/solver/origins.rs) starts at the first
unassigned public field and follows the signed affine links. Each
equation with known operands can express its output as
`a·r² + b·r + c` over this root. The pass wakes consumers when
their inputs become available. Every hidden argument, arithmetic
temporary and public slot must have such an expression. The solver
then checks every original equation and guard, including equations
whose output already had another producer.

A [quadratic inverse](formal/QuadraticExtension.lean) gives integer
endpoints and a possible excluded middle interval. A disequality
excludes at most two roots of a nonconstant polynomial. The solver
rechecks both rounded candidate endpoints before excluding either.
It merges all exclusions before counting ranks. Every rank now has
a unique witness, even if some later displayed values coincide.
When a square comes first and its input has two possible signs,
the ordinary search retains those separate witnesses.

The example has `Y = x·(42−x) − 341`. Every sign stays fixed but
only `x = 21` costs three digits for `Y`. The first draw checks input
widths and signs on each monotone part of every expression. For a
nonzero quadratic coefficient, it splits at the first surviving rank
where `2·a·r+b` is zero or has the sign of `a`. This also covers an
integer plateau or a vertex in a removed interval.

The same exact runs can supply a [late search choice](#discovering-finite-inputs-after-propagation).
For example, `lt (int_mul (int_add x x) (int_add x 2)) 30` has the
seven integer solutions −4 through 2. Its single witness per key
permits `--draw-answers --proof` and ordinary discovery can enumerate
the corresponding paths for tracing or weighting. Unsupported products,
higher degrees and oversized coefficients can still leave a branch
unresolved.

#### Independent polynomial components

A pin can separate two products that would otherwise share an input.

```
p : int -> int -> int -> int -> int -> type = a b x y z =>
  not (ne x (int_mul a (sub a z))) &
  not (ne y (int_mul b (sub b z))) & lt x 8 & lt y 15
%query p (sub 1 A) (int_add B 1) (sub 2 X) (int_add Y 4) 2
```

With `z = 2`, the five values `−1 ≤ a ≤ 3` and seven values
`−2 ≤ b ≤ 4` give 35 public keys. Each key fixes its original inputs
`1−a, b−1, 2−x, y−4`. Signs change independently on both sides.
The same construction handles two independent bounds
`2x(x+2) < 30` and `2y(y+2) < 30`, giving 49 keys without a
separate explicit interval on either variable.

One queue processes closed definitions first. Scanning the saturated
public spine in order, the solver starts a new digit only after all
producers enabled by earlier digits have run. Every derived slot
remembers which digit supplied its varying inputs. Literal slots
retain their original addresses, even for equal numbers. A computed
constant that still reads a digit retains that dependency.

The solver checks all the original ports, including those of already
bound outputs, before choosing a common expansion origin separately
for each component. Adding `lt (int_add x y) 16` above leaves the
mathematical support unchanged but forces ordinary search because
the addition reads both digits. An unresolved private root or an
ambiguous leading square also prevents direct ranking. Admitted
components share the [same replay checks](src/solver/line.rs), so
a first draw measures the joint LF maximum without enumerating the
Cartesian product of profiles.

#### Choosing a quadratic origin

The coefficient limit applies to stored expressions. For example,
expanding `H·x·(x+H)` in a hidden coordinate `X = x−T` creates
the constant `H·T·(T+H)`. That constant can exceed the limit even
when both solutions of `x·(x+H) = 0` are cheap to represent. A
different declaration can put the large offset in the public field.

The [producer pass](src/solver/origins.rs) starts in the first varying
public coordinate. For a common integer origin `t`, the coefficients of
`Q(r) = a·r²+b·r+c` on `r−t` are `Q(t), 2·a·t+b, a`. Each must fit
the original limit. If the widest initial magnitude takes `w` 32-bit
limbs, counting the eight inline limbs, the limit is still `2w` limbs.
An output may also choose a different member of
its signed affine class. If the members vanish at offsets `z`, the
constant then has magnitude `|Q(t)−z|`. The pass checks that the
class span fits the limit, so the intervals allowed by its extreme
offsets overlap and cover all intermediate choices.

When an expansion exceeds the cap, the solver can try an integral
zero of either factor. Every producer must fit at the proposed
origin. Otherwise the solver intersects the exact linear and
quadratic restrictions on `t` and takes the first surviving integer.
It uses the same [interval complement](src/scalar/projection.rs)
as rank selection, even when the number of possible origins exceeds
a machine word. Until this intersection is known, each producer
stores its own bounded form. Re-expansion for a single operation
can require wider temporary arithmetic. With magnitude cap `M`,
each input coefficient to that operation is at most
`M³ + M² + 2M` after translation. The result must fit again in
some bounded representation before another consumer can use it.

The final guard intersection uses the shared coordinate. Translating
each surviving run start back by `t` preserves its length, public rank
and original witness. Failure to find a common origin leaves the
ordinary search available.

#### Complete permutations by rank

For `%query all` the same plans can replay one full witness per
public rank without building a table of keys. The solver checks that
the budget covers the entire run before starting. Each emitted rank
binds the original coordinates, including any derived values. In a
rectangle it takes the greatest legal value of each independent private
field. Every public sign and input width occurs in the run, so separate
probes are unnecessary. Each replay fills the original slots in one
disposable heap, checks the ground arithmetic without changing the
goals and clears the assigned slots before rewinding the number pool.

The [rank map](src/decoder/answers.rs) starts empty. An absent slot means
its own rank. Removing a slot moves the last live rank into that slot
and forgets the old last slot. The same rejection samples, including
leftover bits in the current random word, give the same permutation
as swapping elements of the sorted key array. The map grows only with
the draws made. A large step allowance never reserves a full rank array.

The solver executes the original arithmetic and checks each claim
through LF key extraction. It compares that key to the typed public
projection, including implicit, pinned and repeated fields. Proof-only
arguments stay private. The text stays buffered until every check
succeeds. Failed arithmetic coverage discards the trial and restarts
the ordinary census from the same seed. A rejected LF check or a
different typed key aborts the run. The [affine inverse](formal/AffineInverse.lean)
relates a decoded key to its full witness and slot order. The Rust
planner and LF implementation are checked separately by tests. See
[time and memory measurements](PERFORMANCE.md#complete-permutations-by-rank).

The distribution claim covers the finite observed support.
Exhausting a search strategy alone cannot show
that every LF inhabitant was reachable or certify uniqueness.
For supported transparent scalar families, the
[Lean oracle](formal/README.md#enumerating-bounded-scalar-answers)
independently enumerates the bounded completions and projects their
displayed arguments.

### Reusing deterministic work

For a multi-draw relational query, the [checkpoint cache](src/checkpoint.rs)
records the heap, pending goals, proof state and available decisions
just before each ambiguous choice. A new draw decodes the current bits
through those choices and resumes at the first unseen edge. The cache is
local to one program, query and number pool. Its retention budget bounds
estimated state size. After that limit search continues uncached.

Use `--cold` to compare against execution from scratch and `--trace-draws`
to view the checkpoint, resume and solver-step counts. With enough fuel
the same seeds should give the same intervals, assignments and evidence.
A checkpoint records the step count since the first choice in one
additional machine word. Restoring it reproduces the remaining watchdog
slice. The global allowance pays for executed steps, at least one per probe,
so a cached run can finish with a smaller `--steps` limit.
The [propagation database](src/db.rs) also reuses work after divergence.
For permutation groups of at most 64 cells, a cell query reports a bitset
of the values still possible in this group. The key is the resolved wire
and group size. On the first read in a revision, [the projection](src/integer_domain.rs)
clips the explicit interval to `1..=size` and clears excluded bits in
one pass. The database keeps just the mask and its checked and changed
revisions. In `--trace-draws`, `backdated` counts recomputations that
preserve the old change revision, including identical inputs. First reads
of new keys and repeated reads within one revision do not count.

In cached decoding, an `all_distinct` list can precede the permutation
that bounds its cells. The solver registers each wire in order and waits
until it has collected the bounds to expand the occupied values. Only
explicit endpoints inside `1..=64` justify dropping exclusions outside
that range. Other wires sharing the list receive every exclusion. These
bounded cells already have a finite window or a contradiction before
the decoder can reach the paid arithmetic fallback. Ordinary depth-first
search and cold decoding still expand the lists immediately.

A group query reads cells until every unoccupied value has at least two
supports. At that point no suffix can introduce a hidden single. On
replay, the same occupied values, the same prefix of cell identities
and unchanged masks on that prefix suffice to reuse the stable result.
A forced move or missing value needs the entire sequence. Recomputing
refreshes the dependencies even if the answer stays the same. `--cold`
disables both caches.

[Lean's replay theorem](formal/DynamicReplay.lean) covers a sequence of
edits to the bounds and ordered groups. The groups in one revision share
a single snapshot of the bounds. Each group consults cell masks. The
consumer takes the first forced move or missing value, skipping later
groups. Every revision returns the same action as a cold scan, even if
the skipped groups reappear in another order. A consumer could preserve
its change revision exactly when this action stays equal. Rust currently
timestamps the masks.

The Lean projection proves the interval and exclusion calculation,
including clipping signed bounds to machine indices. It assumes the
pool's sign, equality and index operations represent the supplied integers.
The Lean scan updates two 64-bit words. One records which values have
appeared. The other records unoccupied values with fewer than two
supports. [The mask invariant](formal/DynamicReplay.lean) gives the same
prefix and answer as counting each occurrence, including aliases. The
proof assumes unbounded revisions. Translating Rust to Lean and deriving
the initial bounds from solver state remain separate obligations.

The [decoder regression](tests/decoder.py) runs the
[native grid fixture](tests/fixtures/native-grids.no) with
`%query all sudoku _ 2` and `--draw --adaptive`. It compares the
complete output including every address against cold replay, then
compares the 288 solutions with ordinary depth-first search.
The [checked board](examples/grids.no) uses different clauses and can
assign different addresses to the same solutions.

## Weighted choices and restarts

```sh
no --bit-depth 2 --weight middle=2 examples/bits.no
no --luby 32 --seed 5 --weight y=3 examples/exchange.no
no --bits 110 --weight y=3 --proof examples/exchange.no
no --bits 1111 --weight y=3 --proof examples/exchange.no
```

In [exchange](LF.md#addressing-synthesis-choices), the two short
callers keep addresses `0` and `10`. Within the remaining quarter,
`--weight y=3` gives `f y x` three times the share of `f x y`.
The last two commands select those fully expanded callers.

Weights are local to a choice. Each surviving child starts at weight one.
Repeat `--weight NAME=N` to set positive 32-bit weights by rule label,
constructor name, local name in synthesis, or decimal value in a finite
domain. For example, `--weight -1=3` gives the value `-1` weight three
at each matching finite choice. The alternative for remaining literals
has weight one. Its sign, stop and digit choices use equal weights.
Additive introduction uses `pair-intro`. Projection heads use `fst`
and `snd`. A name applies at every matching choice. Other names have
no effect. In the first command the constructor weights are 1, 2, 1.
The premise of `middle` admits 20 and 21, so that half splits equally
and all four results have
probability 1/4 under fair input bits. These are
probabilities of reaching branches. Failure and time limits can affect
the distribution of returned proofs.

`--range` uses a [32-bit range decoder](src/range.rs). Weights and
`--luby` enable it automatically. All sampled paths use it. Unweighted `--bits` defaults to exact rational endpoints. The range decoder
rounds cumulative counts down, reserving one slot per remaining child.
It supports up to 2^30 children per draw. It rescales the lower, upper
and middle halves as soon as the selected interval fits. The reported
binary fractions are the global endpoints after rounding. The arithmetic
state has fixed precision. Recording a path and printing its endpoints
still take space proportional to the path.

`--luby UNIT` schedules runs of 1, 1, 2, 1, 1, 2, 4, … times UNIT
draws, following the [Luby, Sinclair and Zuckerman sequence](https://www.cs.utexas.edu/~diz/Sub%20Websites/Research/optimal_speedup_of_las_vegas_algorithms.pdf).
The first draw starts at the root. A local draw backs up to the deepest
prefix on the previous path that still has unexplored mass. Forced
transitions cost no draws. A draw needing zero random bits also leaves
the restart allowance unchanged. This implements the [rapid restart idea
in the Guanxi talk](https://www.youtube.com/watchV=D7rlJWc3474&t=1608s).

```sh
no --draw --trace-draws examples/bits.no
no --luby 1 --adaptive --mutate --seed 42 --trace-draws examples/bits.no
```

- `--adaptive` visits ancestors from deepest to shallowest. At each one,
  stay with probability equal to its surviving fraction of previously
  live mass. Otherwise back up another level. Only this heuristic and
  diagnostics use floating-point mass estimates.
- `--mutate` resamples one active fair bit and replays the others in
  execution order on a local draw, retaining any unused suffix. This
  resembles [the Bayes trace operations](https://github.com/ekmett/haskell/blob/37ad048531f5a3a13c6dfbf4772ee4325f0e4458/bayes/src/Bayes.hs#L40-L96).
  Locality and trace reuse change the distribution. Permanent deletion
  changes the support after every completed draw. No stationary MCMC
  distribution or Metropolis acceptance guarantee is assumed.
- `--trace-draws` prints the retained prefix length, its selection probability,
  removed mass, the removed share under that prefix, active mass, live
  prefix count, fair-bit count and mutation site to stderr. The share is a
  geometric quantity. With reused bits it need not equal proposal probability.
  A paused literal prefix stays live. The trace counts completed draws
  and skips pauses. After a pause the next draw retains no prefix.

The default seed is 0. A draw normally stops at the first complete success.
A query marked `all` continues until coverage, exhaustion or the
[limit on literal continuations](LF.md#addressing-synthesis-choices).
To replay a draw, pass the printed address to `--range --bits` with
the same weights.
Both `--proof` and `--proof-graph` export only verified evidence.

## Arithmetic sharing

```
%rule shift : between 2 4 (X + 1) -> shifted X
%rule square : (X + 1) * (X + 1) = 9 -> square_after_shift X
%query all shifted _
%query square_after_shift _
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
2 and 8 solve `between 0 10 X -> (X-5)**2 = 9`. When inverting `mul x x`
in a constructor index, search tries the nonnegative square root for
`x : nat` and both signs for `x : int`, subject to the other constraints.
An untyped input with no lower bound defaults to the nonnegative root.
Explicit bounds such as `between (-3) 3 X` allow both signs.
Zero has a single preimage. Exact arithmetic uses growable limbs.
