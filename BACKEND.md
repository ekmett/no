# A general proof checker for No

The [event checker](src/core/events.rs) implements a first fragment of this
design. [PROOFS.md](PROOFS.md) lists the existing algebraic proof systems.

## Public statement

The default goal is inhabitation relative to a checked signature. A proof
binds the checker version, signature, goal, external inputs and any requested
output. For a public result `r`, the goal can be a family applied to `r`.
A claim about a particular proof term additionally binds that term.

```
exists t. check(signature, context, t, goal, live) = empty
```

A solver may use propagation, handwritten code, a weighted walk or a
JIT to find `t`. The verifier supplies the statement and checks acceptance.
A claim about the first answer or uniqueness needs a different checker.
A refutation is an ordinary target type with its own positive witness.

A compact signature identifier helps only if the verifier already knows
which signature it accepts. Check imports, types, constructors, definitions
and trusted declarations before caching an interface. Canonical serialization
must bind names, scopes, bodies, primitive rules, grades and dependency
identities. Keep elaboration hints separate from definitional equality.
Untrusted witnesses cannot extend this signature.

The [checked import interface](src/core/modules.rs) lives inside one
checker process. A revision borrows the exact resolved module sources
in dependency order. Each fork requires the same ordered imports and
opens and checks its entry declarations and certificate independently.
It starts with the checked LF arena, direct name scope and remaining
verification budget. Discovery alone pays for projecting search clauses.
No proof can supply an interface or choose a cached revision.

## Fixed-width events

Given a checked source signature and an explicit [LF graph](LF.md#replaying-compiled-lf-evidence),
the [standalone checker](src/verify.rs) can expose and replay each step of
a typing derivation. Try `apply`, `swap`, `additive`, `dependent`, `push` or
[`transpose`](#erased-motives).

```sh
cargo build --release --locked
d=$(mktemp -d)
no=target/release/no
check=target/release/no-check
p=examples/apply.no
"$no" --proof "$p" > "$d/term"
"$check" --compile-proof "$d/term" "$p" > "$d/graph"
"$check" --events "$d/graph" "$p" > "$d/rows"
"$check" --verify-events "$d/rows" "$d/graph" "$p"
```

For a single `%synth` without queries, both event commands accept opaque declarations
and self-contained [`%data` blocks](#constructors-and-generated-cases).
They resolve the graph's constants against the source
signature and check that the canonical graph names the original goal.
The graph supplies the syntax of the proposed term. The `NO-EVENTS-2`
machine checks the term independently of LF proof-term inference. It
supports variables, object constants, lambdas, application, additive
pairs and projections, injections and case analysis. Types include atoms,
nondependent linear or unrestricted arrows, products `A & B`, sums
`A + B` and erased quantification `0 a : type. T`. A polymorphic
function can take a quantified type or an [indexed type](#natural-indices)
such as `vec n a` as its argument.

For [several bindings or typed queries](#event-rows-for-several-bindings),
the same commands use `NO-EVENTS-3`. A single explicit LF binding
also uses that format if the signature or goal has a braced object
parameter such as `{0 x : a}`, a named erased function such as
`(0 f : a -o a)`, or a family whose kind needs more than the two
ordinary parameter forms. Version 2 represents only anonymous
`nat ->` and `type ->` parameters on the way to `type`. A family
such as `p : a -> type` for a declared type `a`, `p : (0 i : nat) -> type`
or `p : {0 t : type} -> nat -> type` uses version 3.

An unused declaration counts. Regenerate tables for such sources
with `--events`, even when the proof graph is unchanged. In an
ordinary object signature, a named erased object such as `(0 x : a)`,
an erased natural, a type parameter or a natural-indexed motive
alone keeps the original format.

Each line after `NO-EVENTS-2` has seven fields.

```
rule code environment type left right footprint
```

`code` is the LF node index plus one. Other addresses refer to earlier
rows, numbered from one. Zero in an address field denotes absence or the empty list. The
checker executes the rules in a deterministic traversal and consumes each
canonical row before its result can be used. It rejects missing, altered
and trailing rows. Both commands charge the ordinary `--steps` budget.

| Rule | What the row establishes |
| --- | --- |
| `goal` | The type field points to the public goal. This row occurs once before the first term or binder. All other fields are zero. |
| `atom`, `tvar`, `all` | An atom's code identifies its declaration. A type variable's left field counts intervening type binders, starting at zero. A quantifier's left field points to its body type. |
| `arrow`, `with`, `sum` | The binary constructors use two type addresses. An arrow carries its grade in the type field, 0 for erased, 1 for linear and 2 for unrestricted. |
| `bind` | Extend the parent environment with the domain and grade of the expected arrow, recorded in left and right. The row address is the binder identity. |
| `tbind`, `intro` | Extend the environment with a type variable, lifting the types of outer objects. Check the body in that environment. The abstraction preserves its footprint. |
| `inst` | Specialize the polymorphic function on the left at the type on the right. Check the argument against the graph and the result by capture-avoiding substitution. Keep the function's footprint. |
| `var`, `const` | Resolve the code at this use. A variable's left address must be the binder selected by the de Bruijn index in this environment. A live linear read consumes its singleton footprint. |
| `use`, `merge` | A use cell links a linear binder to a tail of smaller binder addresses. Each merge step combines two disjoint ordered lists. Interning cells gives equal sets the same address, independent of consumption order. |
| `app` | The left premise has arrow type and the right premise has its domain type. Combine disjoint footprints. An erased argument contributes no reads. An unrestricted argument must capture no linear inputs. |
| `pair`, `fst`, `snd` | Both alternatives require identical footprints. A projection preserves the footprint of the pair. |
| `inl`, `inr` | Check the payload at the selected summand of the expected sum. Keep its footprint. |
| `handler` | Check the left premise against the required handler type, preserving its code, environment and footprint. For example, `A -o p (add 3 4)` checks against `A -o p 7`. |
| `arms` | Combine the two checked handlers at `A -o C` and `B -o C` in the same environment, with the same footprint. Record their common result type `C`. |
| `cases` | Check the left premise at `A + B`. Merge its footprint with the disjoint footprint of the `arms` row on the right. Both rows refer to the same case node. |
| `lam` | The body in the right premise uses the extended environment in the left. Discharge a linear binder exactly once. |

For example, in `cases s (u => join x u) (v => join v x)`, both
handlers consume the outer `x` and their own payload. After discharging
`u` and `v`, the common footprint is just `x`. The final row combines
it with `s`. Dropping `x` in one arm or reading `s` again in both arms
fails. These steps keep the event width fixed for a three-child term.

In a self-contained opaque signature without `%data`, an ordinary
named binder at grade zero may have a user-declared atomic type.
Its value cannot occur in the result type. For example,

```no
a : type
b : type
c : type
f : a -o c
take : (0 u v : c) -> a -o b
%synth use : a -o b
```

For `use = x => take (f x) (f x) x`, the first two occurrences of
`x` are erased. Only the last consumes the linear input. The graph
can share `f x`, but the event table checks each occurrence at its
own position. Both checkers derive erasure from the enclosing
application. No extra tag or field is supplied.

Erased object operands can use object variables, constants,
projections and ordinary object applications recursively. An erased
occurrence still requires the correct lexical binder, type and graph
node. [The replay theorem](formal/EventUsage.lean)
`No.IndexEvents.erased_typed` states these obligations. The whole
operand contributes one zero weight and count pair to the arithmetic
record. Natural indices, type arguments, motives and recursive
constructor fields retain their separate rules.

The graph indexes type and term binders together. In
`0 a : type, 1 x : a, 0 b : type. a`, the body of
`a x b => x` reads object `x` at graph index 1. Its type `a` has moved
under one type binder, while `x` is still the nearest linear resource.
The same graph index can occur as a type argument in a different scope.
Only the current environment determines which meaning is valid.

The final row must prove the original goal in an empty local environment
with an empty footprint. Its type and the `goal` type may use different
addresses when specialization exposes arithmetic that reduces to the
required index. A lambda, injection or case analysis takes its type
from the expected type. Its row must keep that exact annotation, even
when another type would reduce to the same result.
[The tests](tests/events.py) include a term with
65 linear binders and check shared syntax under different contexts. More
binders or deeper merges can add rows without adding fields. The host
checker reads the entire table and keeps earlier results in memory.
This experiment produces a public derivation, without a commitment or
succinct proof.

[IndexEvents.lean](formal/IndexEvents.lean) replays the rows against the
decoded source and graph. The [framing proof](formal/EventOrder.lean)
bounds the types assembled from rows and shows where a function or
subject supplies its own type. In particular a lambda needs an expected
type. Its binder row cannot stand in for that demand when the lambda
appears as the function of an application.

[The replay proof](formal/EventUsage.lean) recovers a reading of every
completed term with its normalized type and exact linear footprint.
At the root, `No.IndexEvents.canonical_reading` proves that the graph
annotator succeeds and yields that typed, scoped program. Event validation
therefore needs no second walk of the term. `No.IndexEvents.validate_eq`
proves this preserves the result for every source, graph and event string.
The arithmetic planner still uses graph annotation to build its equations.
Equivalence with Rust's parser, interning and traversal remains open.

### Event rows for several bindings

For a [sequence of relative LF goals](LF.md#checking-a-proof-relative-to-declarations),
use the same commands on the whole graph. The [Rust LF kernel](src/core/linked_events.rs)
checks each supplied body before later declarations can use it.
`NO-EVENTS-3` records one usage flow per binding, followed by one per
typed query. Queries use the completed signature in encounter order,
regardless of where they were written. Each occurrence of shared
syntax pays for its own use.

A fixed source `%check` after a binding also selects version 3.
Write the goal in full and supply either an earlier proof name or
`decide` for a supported natural comparison. For example, after
`%synth n : nat`, `%check decide : lt 36 n` checks the supplied value
of `n` at that point in the source. Later declarations cannot discharge
it. A fixed check adds no declaration slot, graph root or event row.
The `check` lines in a proof graph still belong to queries. Two
sources can therefore share a graph and table while requiring
different checks at replay.

| Row | Meaning |
| --- | --- |
| `skip` | The occurrence uses no linear resource. |
| `blocked` | The variable is unavailable for live use. |
| `read rank` | Read the zero-based linear rank, with the newest first. |
| `arg 0 child`, `arg 2 child` | Erased or unrestricted argument. |
| `bind 1 child` | Discharge a linear binder. |
| `seq left right` | Use the function and then its argument. |
| `alt left right` | Check both arms of an additive pair in the same linear context. |
| `root slot goal term flow` | Finish one binding or query at its original graph positions. |

Rows start at one after the header, including every `root` row.
Children and `flow` are earlier row numbers. Binding slots count
declarations and bindings starting at one. With `n` such entries,
the first query has slot `n+1`, the next `n+2`, and so on. These slots
identify answers without adding globals. `goal` and `term` are the
two graph offsets on the original `bind` or `check` line plus one. The table
ends with a newline. `--verify-events` checks the exact rows against
the source and graph.

An internal `fst` or `snd` keeps the usage of both arms. Each arm
of a live pair must spend the same linear inputs. The graph records
the selector, so changing `fst` to `snd` can change the public plan
even when the event rows are identical.

For an [open query](LF.md#checking-a-proof-relative-to-declarations),
the graph names both the pattern and the actual goal. For instance,
`%query edge X X` has the annotation `query (edge %0 %0)`, while
`%query edge _ _` has `query (edge %0 %1)`. The reader checks the
instantiation and its proof in the completed signature. Only the
proof contributes usage rows. Logical slots never become assumptions
or graph addresses.

A natural index uses canonical unsigned decimal syntax below `2^256`.
When `n : nat` and `f : nat -> nat` are checked names, the graph for
`%query p (f n)` keeps the application as written. Even if evaluation
gives `1`, the goal `p 1` cannot replace it. Every declaration recorded
by query lowering must already occur at a fixed position in the goal.
An opaque name needs no known value. Arithmetic setup steps and extra
integer inputs remain outside this format.

In a supplied `NO-EVENTS-3` proof, `add` and `mul` each have type
`nat -o nat -o nat`. The head produces a `skip` row and each application
produces a `seq` row. For example, `i => mul i 0` still consumes the
linear input `i`. An enclosing erased argument keeps its `arg 0` row
and all the child rows.

When types must agree, the LF checker can evaluate a fully applied
operation on two known naturals when both operands and the result
fit in 256 bits. Larger results stay as written calls. Identical
calls can still match, but no later step can use their numeric value.
This check adds no arithmetic rows to the usage table and leaves the
source and query grammars unchanged.
The [version 2 index rules](#natural-indices) still handle arithmetic
in natural indices separately.

In a [sequence proof](LF.md#checking-a-proof-relative-to-declarations),
`decide` contributes a `skip` only after checking its expected
proposition. Each use of a shared node must establish the indicated
`lt m n` or `ne m n` independently. A comparison can refer to a
literal in the range above, a declared natural or a parameter bound
with domain `nat`. The reader substitutes earlier arguments in their
binder positions, then follows checked natural bindings to literals.
The table supplies no truth flag.

In the [dependent comparison example](LF.md#checking-a-proof-relative-to-declarations),
`accept n decide` and `accept 2 decide` give identical usage rows when
`n = 2`. The graphs differ at the erased argument. The first points
to the definition of `n` and the second to the numeral. A Gold event
proof for one graph fails on the other. The two calls also give
distinct records on the same source-only plan.

A direct query such as `%query lt 1 n` has the annotation
`query (lt 1 (n))`. The graph declares the primitive with two
grade-zero natural arguments. It uses the original reference to
`n` even when a binding fixes its value. Both operands must be
present, with no open slots or arithmetic setup.

When a comparison is itself a type argument, its two applications
each retain the primitive's grade-zero operand. The enclosing
application keeps the grade of its own parameter.

For example, given `a : type`, `x : a`, `%synth first : a` and
`%synth second : a`, two uses of `x` can reference the same graph node.

```
NO-EVENTS-3
skip
root 3 2 3 1
skip
root 4 2 3 3
```

### Natural indices

In [dependent.no](examples/dependent.no), `build n p q` uses the linear
input `n` once. The same index occurs in the types of `p`, `q` and the
result. Those three occurrences specify which proofs are required or
produced. They consume no resources. Substitute `p=examples/dependent.no`
in the commands above to see the derivation.

An opaque family can take an ordered sequence of natural and type
arguments. It must be fully applied wherever a type is required.
In [push.no](examples/push.no), the constructor has type

```no
cons : {0 n : nat, 0 a : type}. a -o vec n a -o vec (add n 1) a
```

The graph records both inferred arguments to `cons x xs` and the
visibility of each binder. Only `x` and `xs` are consumed. Taking
`n = 0` gives `vec 1 a`. With a bound `n`, the checker compares the
open expression `add n 1` structurally. It folds closed subexpressions
of `add` and `mul`. Every literal and intermediate result must fit in
256 bits.

An `narg` row can also carry the [live expression](#dependent-natural-arguments)
`add (mul i 2) j`. At grade `1` each operand reads its own binder.
Even `mul i 0` reads `i`. Two edges to the same subtree read it twice,
so a repeated linear input fails. Grade `w` permits only reusable inputs.
Grade `0` checks scope and arithmetic with an empty footprint.

Natural domains bind indices with grades `0`, `1` or `w`. A type
argument can contain free indices. Substituting `vec n a` under a
natural binder shifts `n`, and substituting under a type binder shifts
`a`. Specializing `t -o t` at `nat` gives `nat -o nat`. The argument
of such a nondependent function can itself be a computation.

| Rule | What the row establishes |
| --- | --- |
| `nvar`, `nlit` | Left counts intervening natural binders. A literal's code points to the graph numeral, preserving the entire value. |
| `nadd`, `nmul` | Left and right point to the operands of an index expression. |
| `fiber` | Code identifies the family. Left points to its preceding application, or zero at the first argument. Right points to the next natural or type argument. |
| `num` | A numeral used as an object has type `nat` and an empty footprint. |
| `npi`, `nbind`, `nintro` | The product carries the grade and body. Extend the index scope, shift outer types and discharge a linear index exactly once. |
| `narg` | Left gives the exact ordered index tree. Right names the binder for a bare variable and is zero otherwise. The footprint lists all consumed linear binders, newest first. |
| `napp` | Substitute that index into the function's result type. Merge the function and argument footprints disjointly. |

For `k : 0 n : nat. p n`, both `k 0` and `k 1` have empty footprints.
Only `k 0` checks at `p 0`. [IndexTyping.lean](formal/IndexTyping.lean)
compares the family, each argument's sort and its value separately.
The [negative check](tests/event_proofs.py) keeps the goal fixed and
changes the argument to 1. The public plan then requires `1 = 0`, so
no private record can satisfy it.

### Constructors and generated cases

Take the `expr` declaration from [data.no](examples/data.no) and give
the checker a single goal.

```no
%data expr : type where
  lit : nat -o expr
  plus : expr -o expr -o expr
%synth mirror : expr -o expr
```

Use the following witness as the input to `--compile-proof`.

```no
mirror = e => case e of
  lit n => lit n
  plus l r => plus r l
```

The compiler elaborates the body to
`expr_case {expr} e <n => lit n, l r => plus r l>`. The checker
derives the case type from the ordered constructors. It checks the
constructor positions and counts, eliminator arity and binder visibility
in the LF graph. The existing rules for constants, applications and
additive pairs account for the linear subject and handlers.

Each block must have at least one constructor. Each constructor must
return the fully applied family, and recursion is allowed only through
direct fields. These checks also apply to unused constructors.

The indexed `vec` block in [data.no](examples/data.no) infers erased
parameters `A` then `N` for `cons`. A
[named order](LF.md#named-inferred-parameters) puts the length first.

```no
cons : {N A} -> A -o vec N A -o vec (add N 1) A
```

The event reader infers independent natural and type parameters in
constructor and ordinary object signatures. It checks the actual binder
order in the graph. Switching the order requires a new graph for a use
of `cons`. Even when two parameters have the same domain and the generated
case type stays unchanged, the plan binds their uses in constructor results.

Constructor fields become explicit handler arguments in declaration
order. For a family indexed by naturals, a dependent case may
return a type that varies with those indices. For example, use this source
with the [event commands](#fixed-width-events).

```no
p : nat -> type
z : p 0
step : 0 k : nat. p k -o p (add k 1)
%data box : nat -> type where
  empty : box 0
  seal : 0 i : nat. p i -o box (add i 1)
%synth use : 0 n : nat. box n -o p n
```

The proof can name the generated operator directly.

```no
use = n x => box_caseDep (i b => p i) {n} x <z,step>
```

The body of the motive ignores the erased subject `b`. The two arms
must return `p 0` and `p (add i 1)` at their respective constructors.
The graph retains the full generated type and both lambda binders.
The event checker projects the motive to a unary family only after
checking the declaration. It reads the body with the subject slot
still present, so that slot cannot be mistaken for a natural index.

The same projection supports induction. For example, replace the
`box` block and goal above with

```no
%data chain : nat -> type where
  end0 : chain 0
  more : 0 i : nat. chain i -o chain (add i 1)
%synth follow : 0 n : nat. chain n -o p n
```

Use this witness with the original `p`, `z` and `step` declarations.

```no
follow = n s => chain_ind (i x => p i) {n} s <z,i child ih => step i ih>
```

The method receives the child at grade zero and the hypothesis `ih`
at the child's original linear grade. Its type is `p i`. The method
produces `p (add i 1)`. Multiple children supply hypotheses in field
order after the original fields. The algebra is reusable, so its
branches cannot capture an outer linear variable. This rule for
erasing children is specific to the generated induction product.

Both operators require direct application to a motive with one lambda
per natural index in declaration order, followed by the erased subject.
For example, `point_caseDep (i j s => p m j i)` exchanges two indices
and captures an outer `m`. At `point a b` the result is `p m b a`.
With no indices, `token_ind (s => token)` takes just the subject lambda.
The same rule covers any number of natural indices within the graph
and event bounds. Motives that use the subject and families with type
parameters remain outside this fragment. Event acceptance checks typing
and resource use. For an exposed constructor, a separate
[step theorem](formal/ProjectedOpen.lean) types the immediate result
of `_caseDep` or `_ind` with the same linear usage. It selects the
registered handler and passes the original fields to it. Induction
also supplies a recursive call on each direct child, using the same
motive and algebra and that child's own indices. This theorem types
the expanded term. A new event table for that term still needs its
own annotations and bounds checks.

### Erased motives

Set `p=examples/transpose.no` in the [event commands](#fixed-width-events).
The synthesized proof passes a type family, called a motive, to the
library's indexed fold.

```no
transpose = n m a x =>
  fold x (i => vec m (vec i a)) (replicate m nil) (k => zipWith cons)
```

The checker specializes the binder `0 p : nat -> type` at the supplied
lambda. At the base, `p 0` becomes `vec m (vec 0 a)`. For the step,
`p k` and `p (add k 1)` describe columns before and after one row.
The result `p n` is `vec m (vec n a)`. The free width `m` and element
type `a` keep their meanings under the step binder. The fold consumes
the input `x` exactly once. The motive consumes nothing.

| Rule | What the row establishes |
| --- | --- |
| `mall`, `mbind`, `mintro` | Quantify over an erased family, extend the environment and check the body without changing the footprint. The right field of `mall` is zero for unary motives and `n+1` for any other arity `n`. The reader rejects the alternate unary spelling `2`. |
| `mref` | Left counts intervening motive binders. Right points to the next natural argument. The type field points to the preceding nonempty `mref` for the same binder, or zero at the start. A nullary occurrence has zero in both the right and type fields. |
| `minst` | Left identifies the function. Right describes the lambda body under the declared number of natural binders. Check it against the graph and substitute all arguments simultaneously at every occurrence of the bound family. |

An ordinary motive can take any positive number of natural arguments
within the graph and event limits. For example, a binary motive can
exchange the indices of an outer family.

```no
k : 0 p : nat -> nat -> type, 0 n m : nat. p m n
%synth use : 0 f : nat -> nat -> type, 0 a b : nat. f a b
```

The assignment `use = f a b => k (i j => f j i) a b` supplies one
lambda per index. The [checkers](tests/events.py) check every occurrence
against its own binder, even in an argument the callee discards. A
`type` parameter remains a type variable. Only the generated operators
above take an extra subject binder. A bare family name in place of
the lambda, mixed kinds and general LF conversion remain outside this
fragment.

The proof establishes typing and linear usage relative to the opaque
library declarations. For transpose, [the element law](LF.md#element-order-in-transpose)
also needs the five library operations to obey their list equations.
When the projection of the same graph normalizes to the column fold,
`No.VectorLaw.opened` derives every cell's position from those laws and
the accepted full or compact event opening. It needs no separate trace.

### Proving typing and linear usage

Continue with the graph, source and events above. The prover reads the
events. The verifier supplies the public graph and source and pins the
commitment root before checking the opening.

```sh
(cd formal && lake build no-lean)
cargo build --release --locked --manifest-path proof/Cargo.toml --bin no-replay
lean=formal/.lake/build/bin/no-lean
replay=proof/target/release/no-replay
"$lean" --event-plan "$d/graph" "$p" > "$d/plan"
"$lean" --event-values "$d/rows" "$d/graph" "$p" > "$d/values"
"$replay" --boundary "$d/plan" "$d/values" > "$d/open"
root=$("$replay" --commit "$d/plan" "$d/open" "$d/nonce")
claim=$("$replay" --prove-fri "$root" "$d/plan" "$d/open" "$d/nonce" "$d/proof")
"$replay" --verify-projection "$root" "$d/plan" "$d/open" "$d/nonce" "$claim" "$d/proof"
"$lean" --link-events "$d/graph" "$p" "$d/plan" "$d/open"
```

The [transpose test](tests/event_proofs.py) checks the default residual
layout and the `--expanded` layout against the same commitment, with
both full and compact openings.

For a single binding, [EventProof.lean](formal/EventProof.lean) builds
the plan from the public graph and [decoded signature](formal/EventText.lean). It resolves names
and binder indices, derives type annotations and records the graph bytes
as public constants. Each occurrence of a shared node has its own lexical
context. Swapping two global handlers of the same type can leave numeric
event addresses unchanged. The public graph still fixes their names.

When a graph uses `_case`, `_caseDep` or `_ind`, the planner packs
the graph and a declaration manifest into public constants. The internal
`NO-LF-CASE-1` frame gives each part's UTF-8 byte count before its
contents. The manifest lists the selected families in source order,
their parameter kinds and their constructors in declaration order.
It retains global names, binder forms, grades and result indices.
A motive binder and each use record the number of natural arguments
and keep them in declaration order. Unary forms omit the count.
Local names become de Bruijn indices. Without a generated case, the
planner packs the original graph alone.

The case type can omit constructor names and result indices.
For example, changing the result of `cons` from `vec (add N 1) A`
to `vec (add N 2) A` can preserve the graph and event rows for `vec_case`.
[The linker tests](tests/event_proofs.py) reject the old plan with
either opening. A proof using only `cons` can keep its plan when the
unused `nil` result changes, provided the block still checks.

The planner uses [EventTyping.lean](formal/EventTyping.lean) for the
core fragment and [IndexTyping.lean](formal/IndexTyping.lean) for
indexed graphs. Both compare the declared and required types at each
use of a variable or global by walking the two trees together.
Equality gates compare the tags for atoms, arrow grades, quantifiers,
products and negations. Indexed graphs also compare the family and
all its arguments. The graph expands
`A + B` to `not (not A & not B)`. Repeated pairs of
tags share one equation after lookup. For example, in a context with
`x : a` and `y : b` unrestricted, the bodies `x` and `y` both use no
linear resources. If the goal is `a`, the second plan requires the
distinct atom indices for `a` and `b` to be equal. Only the first plan
can pass. The types and addresses are public. Lexical lookup and
annotation still run on the host. So do substitution and normalization.
A type, index or motive application compares the instantiated result
with the demanded type. Abstracting over or supplying an erased type
or motive leaves the resource equations unchanged.

Each footprint carries a weight and a count. The nearest linear binder
weighs 1, the next 2, and so on. Application adds both numbers. Additive
arms require equal pairs, and unrestricted arguments and the root require
two zeros. A linear lambda with result `(w,n)` requires a body with
`(2w+1,n+1)`. Three uses of the nearest binder have the same weight as
one use each of the nearest two. Their counts differ.
[UseCount.lean](formal/UseCount.lean) proves that any carry causes a
deficit in the bit count that cannot disappear at the root.

`No.EventProof.values_evidence` proves that the record emitted by
`--event-values` decodes to the witness extracted from the rows for the
same source and graph. These inputs satisfy the plan's integer equations.

`--link-events` regenerates the plan and checks every integer equation
on the full or reconstructed record. `No.EventProof.text_evidence`
recovers the quantitative judgment for the public code relative to
the decoded declarations. Use `--verify-events` to check the
exact event serialization separately. The plan uses 256-bit
words and the ordinary 4,096-slot limit. For one fixed bounded opening
of an invalid core term, `invalid_count` allows a full linked trace for at
most one of any set of pairwise coprime characteristics of at least
\(2^{253}\).

For the reduced trace, `frequent_link` derives acceptance by the same
integer linker. It assumes a fixed prepared record, exact replay of
omitted definitions and [frequent acceptance](formal/SampledTrace.lean)
at two or more distinct certified primes. This last condition quantifies
over many outside challenges and authenticated query paths. One successful
`--verify-projection` run cannot establish it. The [projection model](SOUNDNESS.md)
assumes the opening and transcript are correctly linked. This experiment
reveals the assignment and the integer linker performs full replay.

The [Gold event verifier](proof/lean/README.md#checking-a-public-lf-graph)
checks the same public graph without receiving the record. Its writer
takes the original rows directly. The commands also interoperate with
`--prove-gold` on the exact event plan and full values, and with
`--verify-gold` on that plan. Only `--verify-gold-events` regenerates the
plan from the graph and source and reports the graph-specific LF claim.
Both modes retain the [sampling and binding assumptions](SOUNDNESS.md#lf-typing-for-a-public-graph).

For [several bindings or typed queries](#event-rows-for-several-bindings), the host checks
the declarations and supplied terms in order. The arithmetic plan
combines the usage flows in a [balanced tree](formal/LFRelativeJointFlow.lean).
Each binding and query must discharge its own linear obligations. The public frame
includes the graph and the full extracted source code, even unused
declarations. Direct replay can succeed when the plan exceeds its limits.

`--event-values` checks the rows and produces the integer record.
`--link-events` checks the regenerated plan and the record without
receiving the rows. A successful link establishes the judgment for the
public graph under the declared assumptions. It identifies no particular
row file.

### Linear applications from the source alone

The verifier can build a plan before the prover chooses a term.
In [route.no](examples/route.no), `finish` needs a chunk and a vector.
Only `pack` makes a chunk, from two more vectors. The result type
`out n a` fixes the erased length and element type for both operations.
The opening chooses which of `x`, `y` and `z` supplies each vector.
Each side of `out n a & out n a` can choose independently.

Use the tools and temporary directory above.

```sh
p=examples/route.no
echo 'route = n a x y z => <finish (pack x y) z, finish (pack z y) x>' > "$d/term"
"$check" --compile-proof "$d/term" "$p" > "$d/graph"
"$check" --verify-proof "$d/graph" "$p"
```

Give the prover the source and the compiled graph. Lean derives the
plan and assignment in memory. The verifier only needs the mode, the
original source and the proof.

```sh
proof/lean/build.sh
k=proof/lean/.lake/build/bin/no-lean-projection
"$k" --prove-gold-spine plain "$p" "$d/graph" "$d/route.gold"
"$k" --verify-gold-spine plain "$p" "$d/route.gold"
```

The verifier rebuilds the plan for `route` from the exact source bytes.
Under the [Gold assumptions](SOUNDNESS.md#lf-inhabitation-from-the-source-alone),
success establishes that some term meets the goal and its linear usage
requirements, assuming the declarations of `pack` and `finish`. It does
not identify the term or authenticate the graph. Experimental proofs
can disclose witness data.

For a disclosed opening, export the plan and assignment explicitly.

```sh
"$lean" --spine-plan "$p" > "$d/plan"
"$lean" --spine-values "$d/graph" "$p" > "$d/values"
"$replay" --boundary "$d/plan" "$d/values" > "$d/open"
root=$("$replay" --commit "$d/plan" "$d/open" "$d/spine.nonce")
claim=$("$replay" --prove-fri --stats "$root" "$d/plan" "$d/open" "$d/spine.nonce" "$d/spine.proof")
"$replay" --verify-projection "$root" "$d/plan" "$d/open" "$d/spine.nonce" "$claim" "$d/spine.proof"
"$lean" --link-spine "$p" "$d/plan" "$d/open"
```

Use `--spine-values` to check that the record reconstructs the
annotated term read from the proof graph, including its heads,
binder positions and erased arguments. With three files,
`--link-spine` rebuilds the plan from the source and checks that
the opening proves inhabitation under the declared assumptions.
The [tests](tests/spine.py) exercise all 36 orders under one plan.

Supply the proof graph as a fourth file to check which term the
opening represents.

```sh
"$lean" --link-spine "$p" "$d/plan" "$d/open" "$d/graph"
```

This form accepts a full or compact opening. It reconstructs the
integer inputs, projects the supplied graph through the same planner
and compares all the inputs. Exchanging two equal-typed arguments
can preserve the first check while failing this one.
[`Applications.graph_readback`](formal/Applications.lean) identifies
the checked annotation for Core and indexed terms. It makes no claim
that the annotation uniquely determines the graph bytes or sharing.
The [event commands](#proving-typing-and-linear-usage) check the
separate event transcript.

Keep the compiler revision with saved application records. Some small
cases formerly expanded one assignment at a time now share a symbolic
plan. For these cases, regenerate the plan and opening together from
the original source and proof graph, then renew any commitment and
sampled proof. A changed plan fails the text comparison. Even with
identical plan text, saved full and compact openings can still link
while selecting a different valid term. To attribute an opening to
a particular proof graph, use the four-file link with the same
planner and source.

#### Permutations within a type

For a fixed tree of premises, group the required arguments and supplied
linear variables by type. Each group must have the same number of
arguments as variables. Number variables from zero, nearest first,
keeping their ranks across groups. In a block of `n > 0` reads,
rank `j` supplies `z = 2^j` and `w = 2^(n-1-j)`. The equations are

```
z * w = 2^(n-1)                                    per read
sum of z for type A = sum of 2^j for inputs of A    per type
```

A factor of a power of two is a power of two. The right side of the
second equation has one set bit per supplied variable. A duplicate
would cause a carry and leave too few set bits. So the equations
characterize exactly the type-preserving permutations, even for sparse
groups. For inputs of types `a, b, a`, the two sums must be 5 and 2.
Checking only a grand total of 7 would allow a read of the wrong type.
Pooling additive arms would likewise let totals of 6 and 8 compensate.
[Permutation.lean](formal/Permutation.lean) proves the criterion.

The public product is the largest possible rank weight. Each arm of
[Route](examples/route.no) has three reads, so its factor pairs are
`(1,4)`, `(2,2)` and `(4,1)` in some order. Regenerate plans and
openings made with the old fixed product of `2^255`. The source
encoding and the 256-bit arithmetic limit are unchanged.

[PermutationTape.lean](formal/PermutationTape.lean) writes factor pairs
in the plan's argument order. A singleton compares its weight with
its mask. A larger group adds its weights, targeting the public mask
on the last addition. The compact opening omits intermediate sums.
For `n > 0` reads in `c` groups, of which `g` have at least two
members, a block costs `1 + 3n − g` slots and `2n − g` gates.
The full record holds `3n − c − g` values. Compact replay and the
field tape keep `2n` values, with `n + c` residual equations.
Each additive arm has its own block. The plan also includes one public
slot per 31 bytes of UTF-8 source, rounding up once for the whole file.

| Source | Slots | Gates | Full values | Compact values | Residual equations |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Exchange](examples/exchange.no) | 10 | 3 | 4 | 4 | 3 |
| [Route](examples/route.no) | 28 | 10 | 14 | 12 | 8 |
| [Route with head choices](#choosing-a-declaration) | 47 | 14 | 22 | 20 | 12 |

Regenerate plans and records that used the previous fixed-head
layout. At `afa71a2`, exchange needed 17 gates and a compact opening
of 10 values.

#### Choosing the tree

[Spine.lean](formal/Spine.lean) recognizes
`F -o T₁ -o … -o Tₙ -o R` with `F = A₁ -o … -o Aₙ -o R`, positive
arity, atomic inputs and result, and no object globals. The local
function is fixed and consumed once, outside the argument permutation.
For example, [exchange](examples/exchange.no) permits either order.
The source depth limit permits 254 atomic arguments. The graph depth
limit of 256 admits up to 127 under the leading lambdas.

The [indexed planner](formal/PlanTree.lean) follows leading binders
and additive pairs. Erased binders affect lexical scope and leave
the linear ranks unchanged. A linear input at an atomic type can compete with
reusable constants at that type. For other demands the planner can introduce
a binder, form a pair or try the global declarations. It first
[matches the result](formal/Pattern.lean) and can use exposed linear
inputs to determine missing erased arguments.
Declarations with the same multiset of linear premises share their
argument plans. Different trees can share the same linear inputs after
their intermediate premises are solved. The leaf types must agree with
multiplicity, including grades within those types. A declaration that
needs an unavailable input cannot contribute a filling. Cycles and
unresolved parameters can prevent a plan.

A declaration can interleave [dependent naturals](#dependent-natural-arguments),
ordinary inputs and erased arguments. A natural premise can move with
the ordinary inputs only if dropping its index binder and weakening
back recovers every later premise and the result.
The whole mixed plan shares a work budget of 16,384. If matching
fixes a parameter at `3`, a graph supplying `add 1 2` can pass LF
conversion but falls outside this plan.

#### Planning an ordinary generated case

```no
a : type
q : nat -> type
%data box : nat -> type where
  wrap : a -o box 3
%synth use : box 3 -o (a -o q 5) -o q 5
```

The opening for `use = x h => box_case {q 5} {3} x h` supplies
the addresses of `x` and `h`. The goal fixes the result type `q 5`.
The type `box 3` of the subject fixes the index `3`, which does not
appear in the goal. The [source declaration](formal/DataSignature.lean)
already supplies the checked type of `box_case`.

The same rule handles a user declaration whose result is a type
parameter or whose erased arguments occur only in the premises.
The planner matches ordinary domains against available linear types,
accounting for later binders when locating each parameter. A first-order
premise needs a matching input. An additive operand can also share
an exposed input across its arms. A choice
of specialization can determine several possible address orders.
Conversely, different erased arguments can yield the same input types
in different orders. Readback distinguishes the erased arguments and
recovers the original addresses independently.

#### Opening a polymorphic method

```no
o : type
sink : 0 a b : type. a -o b -o o
%data packet : nat -> type -> type where
  pack : 0 t : type, 0 i : nat, 0 p : nat -> type.
         p i -o t -o packet i t
%synth use : 0 n : nat, 0 b : type. packet n b -o o
```

The subject determines the two erased family parameters. The method
can introduce a fresh type, a natural and a family before binding the
two fields. Both terms open the same plan.

```no
use = n b x => packet_case {o} {n} {b} x (t i p u v => sink (p i) t u v)
use = n b x => packet_case {o} {n} {b} x (t i p u v => sink t (p i) v u)
```

Each opening fixes the type arguments of `sink` and the corresponding
order of the linear fields. The same rule works for user declarations.
The source must still determine every omitted argument before the
method opens. In particular, no method can invent a missing data index.

To check a method the planner first sets aside only the copies of
each type needed by every possible filling of its siblings. A sibling
that can use a constant might leave a linear input for the method.
The final permutation decides which input each operand consumes.
When a method returns the surrounding goal, recursive search resumes
only after some of the original resources have been spent. Fresh
binders can still support an immediate application of available
values.

#### Inferring a family argument from a premise

An ordinary input can fix the indices of a family argument further
along the telescope.

```no
o : type
tag : nat -> type
sink : 0 i : nat, 1 e : tag i, 0 f : nat -> type, 0 t : type.
       f i -o t -o o
%synth use : 0 n : nat, 0 p q : nat -> type.
             tag n -o p n -o q n -o o
```

The input `e : tag n` determines `i`. Two choices remain for the
family application `f i`. Each choice fixes the remaining type `t`
and the order of the fields.

```no
use = n p q e x y => sink n e (j => p j) (q n) x y
use = n p q e x y => sink n e (j => q j) (p n) y x
```

The opening records which specialization was used. Readback
restores the family argument between `e` and `t`. A lambda such as
`j => p n` has the same instance at `n` but fails this exact readback.

Several erased families can occur among ordinary inputs and erased
parameters. Each needs an application at distinct lexical naturals
fixed independently by the inputs or surrounding scope. The planner
can read that application from a whole premise, the result or a
type argument of a known family. If the only occurrence of an unknown
index is inside the family application, the planner leaves it unresolved.

#### Checking interacting family arguments

```no
pair : nat -> nat -> type
tie : type -> type -> type
o : type
k : 0 i j : nat, 0 f : nat -> type, 1 x : f i, 0 g : nat -> type.
    pair i j -o g j -o tie (f j) (g i) -o o
%synth use : 0 n m : nat, 0 p q : nat -> type.
             p n -o pair n m -o q m -o tie (p m) (q n) -o o
```

The proof can pass both families in one application.

```no
use = n m p q u e v z => k n m (i => p i) u (j => q j) e v z
```

The input `e` fixes the ordered indices. The type of `z` constrains
both family arguments at once. If several `tie` inputs are available,
each supplies one complete row. A choice of `f` rules out incompatible
rows before the choice of `g`. Two rows cannot lend each other fields.
The original telescope checks every occurrence, including applications
at repeated indices or literals once another occurrence determines
the family. An unused family has no such evidence.

#### Permuting erased indices

A family application can depend on the order of a whole class of
linear inputs.

```no
tag : nat -> type
o : type
sink : 0 f : nat -> nat -> nat -> type, 0 i j k : nat.
       tag i -o tag j -o tag k -o f i j k -o o
%synth use : 0 n m l : nat, 0 p : nat -> nat -> nat -> type.
             tag n -o tag m -o tag l -o p n m l -o o
```

The final input `w` keeps its type `p n m l` in both proofs.

```no
use = n m l p x y z w => sink (i j k => p i j k) n m l x y z w
use = n m l p x y z w => sink (i j k => p k i j) m l n y z x w
```

With `k` distinct marker indices, one operand plan can cover all
`k!` orders. Each digit chooses one of the remaining indices. The last
index is forced. The `k−1` nontrivial choices each cost an ordinal
and slack, independent of the input addresses. Readback recovers the
declared index order and the corresponding family body, then undoes
the exchange of the marker arguments.

A single index can carry several markers. Group positions by the
multiset of marker families attached to each one. For example, in

```no
sink : 0 f : nat -> nat -> nat -> nat -> nat -> type,
       0 i j k l m : nat.
       flag m -o tag j -o tag l -o flag k -o tag k -o tag i -o
       flag l -o tag m -o f i j k l m -o o
```

`i` and `j` carry just `tag`. The last three indices also carry
`flag`. The two groups admit `2! × 3! = 12` orders using three
nontrivial digits. Two occurrences of `tag i` count twice. The
choice of which occurrence reads which physical input remains
independent of the index order.

After a leading family binder and erased indices, the premises can
interleave unary markers and applications of the family. For
example, `f i j -o tag i -o f i j -o tag j -o o`
uses the same family body twice. Both occurrences need an operand.
If the family specializes to `nat`, the first marker crosses one new
binder and the second marker crosses two. They still refer to the
original `i` and `j`.

The family can take a subset of the marked indices in any declared
order. Suppose the five indices `i j k l m` receive `b d a c e` and
the observed premise is `f m j`. Its formal arguments receive `e d`.
To supply `p a b c d e`, use `(s t => p a b c t s)`. The first three
names stay ambient. Readback uses the declared positions to recover
the payload and checks the exact body. A repetition such as `f m m`
alone does not identify a unique abstraction.

Different tuples can still give the same abstraction. Suppose
`flag i` fixes `i` while the other marked indices can exchange.
Then `f i j` and `f i m` can share the body `(s t => p s z)` when
`z` is ambient. The planner checks every name that could occupy
either changing position.

Two different payloads can instead fix the positions. Suppose the
only remaining inputs are rigid `p b z` and `p e z`. The applications
`f i j` and `f i m` must then use `b` and `e` at `j` and `m`, in one
order or the other. Both observations give the body `(s t => p t z)`.

A swap in the tuple itself gives another possibility. The two
applications `f j m` and `f m j` can consume `p b e` and `p e b`.
The planner aligns free names in occurrence order and checks the
complete types under the proposed renaming. When both
slots move, it fixes their pair of names and keeps either placement
permitted by the markers. The remaining names can still exchange.

The same rule handles longer paths and cycles. With `f i j` and
`f j l`, the shared `j` links the two observations. If the available
types are `p a b` and `p b c`, the path `i → j → l` can take
`a → b → c` or the reverse. With `f i j l` and `f j l i`, the
positions instead form a cycle. Each permitted rotation can select
a different family body.

The planner follows matching occurrences of the free names through
the two types. A connected set of matches needs at most one starting
choice per moving position. Each choice determines the other linked
positions in both directions. A digit selects the surviving placement
and the other digits still permute the free names within their marker
classes. All placements in a given type order share one operand plan.

The two observations must be rigid and their tuples injective.
A renaming need only work in the direction that determines the
family body. For example, replacing `b` by `e` in `p b e` gives
`p e e`. Reversing the replacement would change both arguments.
The planner keeps the body from the uncollapsed observation,
even when it appears second. If both directions work, they yield
the same body.

With `f i l` and `f j m`, the changes form separate paths
`i → j` and `l → m`. If the remaining inputs are `p a c` and
`p b d`, the planner can assign `a → b` and `c → d` in either
order or reverse both paths when it reverses the inputs. An extra
`flag j` and the available `flag d` force `c → d` into the first
path. The comparison includes all the markers at each position, in
path order. One permutation exchanges entire matching paths, with
isolated indices as paths of length one. There is no list of all
combinations.

A closed path has a further choice of starting vertex. For instance,
`f i j l m` and `f j i m l` form two cycles. They can exchange if
their roles match, and each cycle can turn independently. The planner
compares cycles using the least rotation of their marker profiles.
The chosen names remain distinct even when multiple rotations have
the same profile. A four-cycle with alternating roles can start
at either of the two positions with the required first role.

The types need not expose every moving edge directly. Suppose the
declaration has two three-cycles and the observed changes are
`a → b → c` and `d → e → f`. Each possible start of the first
path requires `c → a`. The second path likewise forces `f → d`.
No particular start or component order has to be chosen.

The planner tries each starting slot for an observed component.
A placement must keep its names distinct and preserve their marker
profiles. After setting those names aside, a unique remaining name
of a given profile can also identify an endpoint. Each component
contributes only edges shared by all its viable placements.
An orientation with no viable start is impossible.

An unresolved position can be immaterial. For example, given
`f i j` and `f l m`, the observations `p a` and `p c` can use either
`i → l` or `j → m`. The other positions never occur in the family
body. With five names, either order of the two inputs and either
placement still allow all six orders of the remaining three names,
giving 24 proofs. The planner ranks those free names once. Changing
the observed placement carries the free names to their new slots
by an invertible exchange.

This rule checks every free name in the two observed types, including
unchanged names. A name must have a known position or a marker profile
that rules it out of every unassigned moving slot. Several paths can also cooperate. For each
free occurrence, one observed path must force its required image at
every viable start. The planner then checks that the chosen starts
occupy disjoint slots.

Suppose there are two directed triangles and the observations are
`p a d` and `p b e`. For one input order, the edge `a → b` has six
starts. Every choice blocks the three starts in its triangle. That
leaves three starts for `d → e`. The two remaining names can
exchange, so both input orders together give `2 × 6 × 3 × 2 = 72`
proofs. In two squares the first edge leaves five starts, including
the opposite edge of its own square. Requiring separate components
would lose those placements.

Each row lists the viable starts for one path. One digit per row
suffices when every earlier choice removes a fixed number of starts
from that row, and two compatible earlier choices never remove the
same start. The planner checks these conditions with exact slot
masks and masks of blocked starts. It reserves work for constructing
and comparing the masks before checking them. A successful check
keeps the original rows, digit order and budget.

If the check fails, the planner can make one support pass. A start
needs a compatible partner in each other row. The pass looks at the
retained earlier starts and the original later starts. It keeps their
relative order. For example, in a seven-cycle two markers can force
the edges `0 → 1` and `2 → 3`. Both block `1 → 2`. Removing that
start once leaves `4 → 5` and `5 → 6` for a third edge. Without the
markers, every edge has partners, but the first two choices can leave
one or two starts. A fixed radix still cannot describe that row.

Each pair of starts from different rows costs at most two slot
comparisons during the pass. The planner pays for the pass before
running it. Only changed, nonempty rows warrant another fixed-radix
check.

When the number of continuations varies, one ordinal can cover the
compatible placements together. In the unmarked seven-cycle, fix the
first edge at `0 → 1`. The second can start at 2, 3, 4 or 5. These
choices leave 2, 1, 1 and 2 starts respectively for the last edge.
There are seven rotations and two input orders, giving 84 proofs.
The planner counts completions under each prefix in source order.
Selection skips whole subtrees by their counts. Readback adds the
same counts for skipped siblings. The last row needs only a count
and its compatibility test. Free names keep their own order digits.

The planner reserves the full cost before building the tree. At
each depth, the product of the row lengths so far bounds the number
of candidates visited. Each candidate can require one slot-mask test
per earlier row. The bound can grow exponentially, even when few
placements survive. If the reservation fails, the tree is never built.
If any viable input order fails, the general matcher gets the original
types and the remaining budget. Work already done on either order
can leave too little for a general match that previously fit.

Every index must occur in the markers. A rigid family needs one
available occurrence per reference after reserving the markers
required by direct siblings. The planner checks one representative
for each distinct remaining payload type.

For example, a sibling requiring `tag n` reserves one occurrence
when every way to fill it reads that type. If there are two copies,
either address can still go to the sibling. If a closed proof of
`tag n` is also available, the minimum is zero. These counts constrain
linear use while all the original types remain visible for inference.

Two payloads can consume exactly the same markers. For example, a
closed proof of `p n` can fill the last operand while a sibling uses
the local `p n`. A closed proof of `q n` can do the same for `q n`.
The head and linear addresses alone do not distinguish these proofs.
Readback applies the recorded motive to its own ordered arguments
to recover the payload type. The chosen branch then checks the exact
motive body, including the distinction between a bound variable and
an ambient copy.

The family application can itself consume a marker. Suppose all
available inputs are rigid tags and the declaration takes four
markers plus one family application. With five distinct tags, any
one can supply the application and leave 24 orders for the other
four. Its index stays ambient in the family body. If the fifth tag
instead repeats one of the four, the family uses that formal and
either physical copy can fill the role.

With repeated applications of the same family, the planner reserves
one copy of the candidate type for each occurrence. It then compares
the remaining marker families at every index before replaying the
declaration. Equal totals cannot justify exchanging unlike labels.

If a producer can supply `tag`, one example of `tag n` suffices to
observe `n` at several premises. This also makes `tag n` itself a
candidate payload. The following query uses the three-index `sink`
above with a closed producer for each `tag`.

```no
fresh : 0 i : nat. tag i
%synth choose : 0 n m l : nat. tag n -o tag m -o tag l -o o
```

Both terms use the same order and the same family body.

```no
choose = n m l x y z => sink (i j k => tag i) n m l x y z (fresh n)
choose = n m l x y z => sink (i j k => tag i) n m l (fresh n) y z x
```

There are 36 choices across the six orders, three payloads and two
placements of the local read. Every operand must still be supplied
and each linear input must be read exactly once. The planner shares
an argument plan only when every exchange of observations preserves
the full multiplicities of its inputs. Other shapes keep the general
matching rules and their usual limits.

#### Inferring a dependent case motive

```no
p : nat -> nat -> nat -> type
%data point : nat -> nat -> type where
  origin : point 0 1
%synth use : 0 m a b : nat. point a b -o p m 1 0 -o p m b a
```

The producer can supply the following proof.

```no
use = m a b x h => point_caseDep (i j s => p m j i) {a} {b} x h
```

The subject `x` exposes `a` and `b` in declaration order. Abstracting
both variables in `p m b a` gives `p m j i`, with `m` still referring
to the outer binder. The motive ignores the erased subject `s`.
At `origin` it demands `p m 1 0`, exactly the type of `h`. A handler
can also be a fully applied constant with erased arguments fixed by
its type, such as `mark m` for `mark : 0 m : nat. p m 1 0`.

The source independently generates the projected declarations.
They can enter a plan only through a checked motive application.
When both `_case` and `_caseDep` work, the opening can select either
head while using the same input addresses. The planner spends the
remaining work budget on this combined search and keeps an ordinary
plan available if the larger plan cannot be emitted.

This rule abstracts distinct natural variables. Every occurrence of
each selected variable becomes a formal parameter, including inside
type arguments. A literal or repeated variable can admit different
motives with the same instance. The planner leaves such cases to
[graph-based checking](#proving-typing-and-linear-usage). The
source-only rule does not infer subject-dependent bodies.

#### Reusable operands and induction

```no
p : nat -> type
z : p 0
join : 0 i j : nat. p i -o p (add j 1) -> p (add i j)
%data tree : nat -> type where
  leaf : tree 0
  fork : 0 i : nat, 1 l : tree i, 0 j : nat, r : tree (add j 1).
          tree (add i j)
%synth use : 0 n : nat. tree n -o p n
```

The same source-only planner can check the following induction.

```no
use = n x => tree_ind (i b => p i) {n} x
  <z, i l j r a b => join i j a b>
```

The subject spends `x`. The handler bundle is reusable, so it must
consume zero outer linear inputs. Each method can bind its own inputs.
The recursive children `l` and `r` are erased in the method. Their
hypotheses inherit the field grades. The call to `join` uses `a : p i`
exactly once and can reuse `b : p (add j 1)`.

Ordinary declarations use the same rule. The planner exchanges
operands by **grade and type** together. Even at identical types, a
linear address cannot discharge a reusable premise. A reusable
function in scope and a lambda that calls it can give distinct
openings. Each reconstructs its own proof, including the argument
grades and lexical positions. A [dependent reusable natural](#dependent-natural-arguments)
keeps its original position in the telescope.

#### Sharing sites between locals and constants

```no
p : nat -> type
q : nat -> type
c : p 3
k : p 3 -o p 3 -o q 3
%synth use : p 3 -o q 3
```

Both `x => k x c` and `x => k c x` spend `x` once. The opening selects
which site gets the local. Only `x` has an address in the permutation.
A constant can fill any number of sites, and its erased arguments
must be determined by its result. A [dependent head](#dependent-natural-arguments)
can also compete directly if specialization finishes its application.
An argument that reads a linear index must still pay for that address.
A global that needs further argument search cannot compete directly
with a matching local.

For each subtree the planner groups fillings by the number of captures
of each type. Applications add the counts of their operands. A nested
pair requires the same counts in both arms and a [permutation of the
same addresses](#sharing-captures-in-an-additive-premise). A lambda
discharges one occurrence of its domain. At the root the required
counts are exactly those supplied by the linear binders.

When multiple splits yield the same total, an ordinal selects a split
and its internal choices. [Reading back](formal/PlanCounts.lean) the
first operand's live addresses recovers its counts. Subtraction then
gives the counts of the remaining arguments. For example, filling 64
sites from 32 locals of one type and two constants gives
`choose(64,32) × 2^32` choices of positions and constants, followed by
one permutation of the 32 original addresses.

Known totals also let the planner separate groups of arguments that
vary on disjoint types. It reserves the minimum required by every
argument and solves each group with its share of the remainder.
Independent groups keep separate ordinals even if the declarations
interleave their arguments. The planner restores declaration order
before applying the head. Coupled groups or unknown intermediate
counts can still exhaust the work budget.

#### Choosing a declaration

Insert these lines before `%synth` in [Route](examples/route.no).

```no
collect : {0 a : type, 0 n : nat}. vec n a -o vec n a -o chunk n a
seal : 0 a : type, 0 n : nat. vec n a -o chunk n a -o out n a
glue : 0 n : nat, 0 a : type. vec n a -o vec n a -o chunk n a
```

Each arm can now choose `finish` or `seal`, then `pack`, `collect`
or `glue`. Both the erased parameters and the linear premises can be
in different orders. With six ways to order the inputs, the two arms give
`(2 × 3 × 6)² = 1,296` choices. The [test](tests/spine.py) uses

```no
route = n a x y z => <seal a n z (collect x y), finish (glue n a z y) x>
```

Here the shared input order follows `finish`, with the chunk before the
vector. Choosing `seal` moves the entire chunk derivation to its second
argument. Repeated types match by occurrence, so the two inputs to
`collect` keep their relative order. The producer undoes the exchange
before writing the opening, which needs no additional words or gates
for the change of order.

For a table of `k > 1` eligible declarations, the opening supplies a
zero-based ordinal `j` in declaration order and a slack value. The
[checker](formal/ChoiceTape.lean) requires `j + slack = k − 1`.
Each occurrence costs three slots and one residual equation. A single
eligible declaration adds no slots, values or equations. Head choices
precede the input permutation in each arm. Above, the pairs are
`(1, 0), (1, 1)` on the left and `(0, 1), (2, 0)` on the right.
The opening reveals both the chosen declarations and the input order.
Even a goal with no linear inputs can have head choices. For example,
`x : p 0` and `y : p 0` give two openings for the goal `p 0`.
The mixed plan needs at least one nontrivial choice or an outer
linear read to produce an integer equation.

#### Sharing inputs across different application trees

Consider two ways to consume the same inputs.

```no
p : nat -> type
q : nat -> type
d : nat -> type
f : p 1 -o p 2 -o q 3
g : 0 n : nat. d n -o q n
make : p 2 -o p 1 -o d 3
%synth use : p 1 -o p 2 -o q 3
```

The terms `x y => f x y` and `x y => g 3 (make y x)` use different
immediate premises. The second tree goes through `d 3` and reverses
the two leaf types. Both openings list the same addresses in the
first tree's order. Only the ordinal and slack differ. The two reads
use four equations, and the choice adds one. The source and opening
determine the full tree.

Each group of heads with matching premises contributes a range of
ordinals. Groups follow their first occurrence in the source.
Independent choices within one group multiply its size. Alternative
groups add their sizes. The [test](tests/spine.py) adds a second
direct head, a second consumer of `d 3` and a second producer of `d 3`.
The six choices (`2 + 2 × 2`) still use five equations.

The opening supplies one ordinal and its slack for the entire choice
between trees. Within a group, the first head supplies the least
significant digit. Inactive trees add no private values or gates.
Planning fails if the combined range exceeds `2^256`. Choices outside
such a group keep separate ordinals, so their product may be larger.
This bound limits the encoding, and failure says nothing about
whether the source goal is inhabited.

#### Supplying a linear function

An indexed premise can require a function. If a matching local is
available, the planner uses that address. Otherwise it can introduce
a linear object or natural binder and solve the body in the extended
scope.

```no
a : type
b : type
p : nat -> type
pair : a -o a -o b
k : {0 n : nat}. (a -o b) -o p n
%synth use : a -o p 3
```

The two terms `x => k (u => pair u x)` and `x => k (u => pair x u)`
capture the same outer input. The opening selects which of the two
reads uses the fresh `u`. Both terms need one ordinal equation and
two equations for the outer read.

In general, one body leaf at the binder's type must read the new
local. The planner rejects an abstraction with no such leaf. A single
leaf is forced. More than one uses the same bounded
[ordinal](#choosing-a-declaration) as a declaration choice. The
remaining leaves join the outer permutation. Under the lambda, each
captured address increases by one and the local gets address zero.
Thus a captured weight and count `(w,n)` become `(2w+1,n+1)`.

Sibling lambdas discharge their own local independently, even if the
types coincide.

#### Applying a projected function

An indexed input can supply a function directly or through one or more
projections. For example, consider this ordinary signature.

```no
ticket : nat -> type
seat : nat -> type
refund : nat -> type
%synth redeem : 0 i : nat,
  1 d : (ticket i -o seat i) & (ticket i -o refund i),
  1 t : ticket i. seat i & refund i
```

In `i d t => <fst d t, snd d t>`, each arm spends the address of
`d` once and the address of `t` once. A projection can select a
function even when both sides have the same type. The record retains
the projection path and the chosen input position. A reusable offer
requires no linear address. A function accepting a reusable argument
still cannot take a caller that captures a linear input.

The planner considers these heads when earlier formation found no
plan, an eligible head was in scope, and work remains. It specializes
the selected function after projecting it. A graph cannot add another
choice to an existing plan. This example plans the requested type.
Checking the further [equations after synthesis](LF.md#checking-equations-after-synthesis)
in `ticket.lno` requires the original source and `--verify-closed`.

#### Natural and object addresses

Linear naturals and objects share one list of addresses. A natural
binder also shifts the natural variables in earlier types. For example,

```no
a : type
p : nat -> type
k : {0 n : nat}. nat -o a -o nat -o p n
%synth use : 1 i : nat, 0 n : nat, 1 x : a, 1 j : nat. p n
```

In `i n x j => k i x j` the three reads have ranks 2, 1 and 0.
The natural `j` and object `x` are each the nearest variable of their
own kind. The erased `n` has a natural index but no linear rank.
[Readback](formal/PlanScope.lean) uses both kind and index to recover
the address. A direct natural argument records its index and the
shifted codomain. A computed natural such as `make x` records the
application producing the value. The two can occur in one graph.

#### Dependent natural arguments

The source alone can plan [dependent.no](examples/dependent.no).
In `build n p q`, the result determines `n`. Applying `build` spends that
linear input before checking the remaining two premises at the chosen
index. References to `n` in their types have no additional cost in
linear inputs.

A result can also determine a whole expression.

```no
p : nat -> type
q : nat -> type
seal : 1 k : nat. p k -o q k
%synth use : 1 i j : nat, 1 x : p (add (mul i 2) j). q (add (mul i 2) j)
```

In `i j x => seal (add (mul i 2) j) x`, the first argument consumes
`i` and `j` in order. The final argument consumes `x`. Even `mul i 0`
reads `i`. The planner only tries such live expressions when the result
fixes their syntax and the earlier search formed no plan. For example,
adding `direct : 1 i j : nat. p (add (mul i 2) j) -o q (add (mul i 2) j)`
before the request keeps the plan for `direct i j x`. A graph for
`seal` cannot add an alternative to that plan.

The same natural can occur repeatedly at reusable sites.

```no
a : type
p : nat -> type
f : i j : nat. a -o p (add i j)
%synth use : n : nat, 0 z : nat. a -o p (add n n)
```

For `use = n z x => f n n x`, the result fixes both arguments at
`n`. The plan retains both lexical reads across the erased binder
`z`. Only `x` needs a linear address. A grade-one argument may also
take a reusable variable. An erased variable cannot supply either
kind of live argument.

A later premise can also determine the index.

```no
p : nat -> type
q : nat -> type
f : 1 n : nat. p n -o nat -o q 3
%synth use : 1 i : nat, 0 j : nat, 1 x : p i, 1 k : nat. q 3
```

Here the result leaves `n` open. No declaration produces `p`, so the
only possible argument of type `p n` is the local `x : p i`. The planner
fixes `n` at `i` before specializing the head, giving `i j x k => f i x k`.
Swapping the two natural inputs keeps their
total usage but breaks the dependency. A separate label for the
selected binder prevents this swap. Other natural inputs can still
share a permutation.

The declaration order can differ even when two heads use exactly the
same inputs.

```no
a : type
p : nat -> type
q : nat -> type
f : a -o (1 n : nat. p n -o q n)
g : 1 n : nat. p n -o a -o q n
%synth use : 1 i : nat, 1 u : a, 1 x : p i. q i
```

The openings for `i u x => f u i x` and `i u x => g i x u` share
the operand and address plans. The [telescope](formal/PlanTelescope.lean)
records where to apply `i` in each declaration. Only the ordinary
operands `u` and `x` change places in the shared list. The live input
`i` is reserved even when an earlier argument also needs a natural.
An earlier ordinary argument can still use a computation that produces
a natural from other inputs.

#### Resolving live indices from local premises

An input family with no global producer must draw its proof from the
available local labels. A polymorphic consumer can also produce
a family when its exposed arguments allow that result type. [PlanSupport](formal/PlanSupport.lean) matches
exposed natural variables and literal positions in those labels. If
a declaration could produce the family, the planner leaves the slot
open to avoid losing a global alternative.

For example, a sequence of premises `arc i j`, `arc j k` and
`arc k m` shares adjacent indices. Once the planner knows `j`, it
can narrow both `i` and `k`. It follows linked slots even if the
declaration lists them in a different order. A directed path can fix
all its vertices. Closing the path into a cycle admits every rotation
under a separate ordinal in the same plan.

A literal forced by the result or by every surviving local match
takes no linear address. Other candidates come from the lexical
variables permitted by the argument grade. Only a linear read removes
its level from the remaining choices. The planner never chooses among
competing numerals.
The full telescope still checks all specialized
types, and the permutation still checks the original resource ranks.
Searching, specializing and retrying with newly distinguished indices
share the work budget. A failed plan leaves inhabitation open.

#### Inferring a literal from arithmetic

```no
p : nat -> type
q : nat -> type
g : 1 i : nat. p (add i 1) -o q 0
%synth use : p 4 -o q 0
```

Here the only input has type `p 4`. The equation `i + 1 = 4` fixes
the proof `x => g 3 x`. The opening records the address of `x`. The
planner reconstructs the literal `3` from the source. A result type
can supply the same kind of equation directly.

The [inverse](formal/IndexInverse.lean) applies to a closed target
and a natural expression built from addition, multiplication,
literals and one unknown, which can occur repeatedly. For example,
`i*i + 2*i = 15` has the unique solution `3`. A missing value such as
`i*i = 8` rules out that match. The equation `i*0 = 0` leaves the
choice open for other premises.

The planner propagates forced literals before choosing live
variables. For `i+j = 7`, knowing `j = 4` leaves one unknown.
Without another constraint the planner does not enumerate pairs.
Open index expressions still compare structurally. The checked
application replays the original operations, including the 256-bit
limit on each closed intermediate.

#### Combining arithmetic constraints

A required input and the result can determine two live indices
together.

```no
p : nat -> type
q : nat -> type
g : 1 i j : nat. p (add i j) -o q (add i (mul 2 j))
%synth use : p 7 -o q 10
```

The only available proof of `p (add i j)` has type `p 7`. The result
requires `i + 2*j = 10`. Subtracting `i+j = 7` gives `j = 3`, so
the opening reconstructs `x => g 4 3 x`. The two indices take no
additional private words.

The [planner](formal/PlanLinear.lean) combines equations common to all
alternatives of each required input. A different observation on each
of two local labels cannot justify applying both equations to the same
slot. [Integer elimination](formal/IntegerRows.lean) can isolate a slot
while leaving others free. For example, `i+j+k = 10` and `j+k = 6`
fix `i = 4`. With that value, `i*j = 12` is a unary equation.

The planner records only forced natural values. Repeating the
equation `i+j = 7` gives no reason to choose one pair. A contradiction
can exclude one head while another still supplies a proof.
Elimination spends from the existing work budget, including the
cost of larger intermediate coefficients. Exhaustion leaves the
question open. Every selected application still replays the original
expressions and checks the 256-bit bounds on closed subterms.

#### Sharing captures in an additive premise

An indexed argument can also be an additive pair. The two arms must
capture exactly the same addresses, even when part of the ambient
context belongs to a sibling.

```no
a : type
b : type
c : type
p : nat -> type
f : a -o a -o b
g : a -o a -o c
k : {0 n : nat}. (a -o (b & c)) -o a -o p n
%synth use : a -o a -o p 3
```

In `x y => k (u => <f u x, g x u>) y`, both arms use the fresh `u`
and the captured `x`. The outer permutation reserves `y` for the
other argument. Replacing `g x u` by `g y u` fails even though the
number and types of the reads still agree.

The left arm supplies the capture list. The right arm starts with
the [same addresses](formal/Relative.lean) aligned by type. At each
position, choose among the remaining addresses of that type, move the
old first address into the chosen position and consume the selected
one. Each nontrivial selection uses the bounded ordinal equation.
With `m` identical types there are `m!` orders and `m-1` equations.
Each digit has at most 256 choices. The planner never builds a table
of orders. The example above gives eight proofs under one plan,
with two choices of capture and two orders in each arm.

#### Choosing among alternatives

Each read selects a binder of the required type and grade. Count
unrestricted globals after unrestricted locals and number both grades
from the nearest binder out. [Routing.restore_hit](formal/Routing.lean)
recovers the position in the combined context.

An **unrestricted read** contributes zero weight and count. Select
an ordinal in the [table](formal/ChoiceTape.lean) of matching positions.
With `k > 1` entries, ordinal `j` and activation `s`, require

```
j + slack = s * (k − 1)
```

An active read uses the same ordinal equation as a declaration choice.
An inactive read has just one encoding, with both values zero.
A single matching binder needs no equation or opening. For example,
in `a -> b -> a -> a` the two eligible positions are 0 and 2, reached
by ordinals 0 and 1. Unrestricted positions can extend beyond 255.

A **linear read** at rank `j` contributes weight `2^j` and count 1
when active. The mask has a set bit at each matching rank, so it
supports at most 256 linear positions. [ReadMask.lookup](formal/ReadMask.lean)
chooses the equations from the mask. A single matching position has
a known weight, scaled by activation for a conditional read.

For consecutive matching positions `l` through `l+d`, factor a
smaller power of two. An unconditional read uses

```
r * t = 2^d
z = 2^l * r
```

The factors are exactly `2^j` and `2^(d-j)` for `0 ≤ j ≤ d`, so
`z` denotes position `l+j`. A conditional read with activation `s`
uses `r * t = 1 + s * (2^d - 1)` and weight `(s * 2^l) * r`. The
only inactive solution is `r = t = 1`. Both layouts transmit just
the two factors. For example, the positions 1, 2 and 3 allow factor
pairs (1, 4), (2, 2) and (4, 1).

For masks with gaps, let `D` be the highest eligible rank across
all such reads in the tree, including alternative branches.
[ReadMask.selection](formal/ReadMask.lean) proves that `z` selects
a set bit of `M` exactly when there are naturals satisfying

```
z * w = 2^D
(2*h + 1) * z + lo = M
lo + 1 + slack = z
```

The first equation forces a power of two. The others force an odd
quotient and a remainder below `z`. For instance, masks 18 and 9
share the power 16 because the largest rank in either mask is 4.
A disabled read uses the unit mask, selecting rank zero and contributing
zero weight. A tree without sparse reads omits this shared constant.
Regenerate plans and openings made with the old fixed power.

For other monomorphic goals, [Applications.lean](formal/Applications.lean)
builds a bounded tree of typed alternatives. A branch can introduce a lambda
or additive pair, read a local or global, project a component or apply
a function. For example, `(a -o r) -o (a & b) -o r` needs a projection
inside the application `f (fst p)`.
A binary choice splits its activation into two natural numbers whose
sum equals the parent's activation. The root starts at 1. Exactly one
child of a selected choice is active. Both children of an inactive
choice are inactive. A disabled sparse linear read uses the mask 1.
All disabled reads contribute zero weight and count. Thus `fst p`
and `snd p` can have distinct openings even when `p` offers two
identical types.

An injection selects one summand. An additive pair checks **both** arms
with matching weight and count. A case first consumes a sum and then
checks both handlers with the same remaining resources. The source-only
planner can follow projections and applications from a linear binder
to a sum. For example, `cases (fst (k x)) f g` first consumes the
linear head `k` and any resources used by `x`. Nested cases may select
different binders of the same type. The planner counts each use of a
linear head while descending into its arguments and handlers. The read
tables retain every lexical address, and the equations check which
binder each occurrence actually uses. When a pair offers two values
of the same type, the plan chooses the projection before checking any
further applications or handlers. Both projections remain available
under a single copy of those checks.

Case subjects headed by an unrestricted local or global remain outside
the source-only planner. Such a head can be reused indefinitely in its
own handlers. The graph-based commands check a supplied finite term
in this situation.

Linear application adds the two footprints. An unrestricted argument
must use no linear resource. A linear lambda with activation `s` and
output `(w,n)` requires body `(2w+s,n+s)`. The root computes
`w+n` and checks it against zero. Over naturals this forces both
components to vanish. The sum is an affine output, so a plan like
`a -> a` with only forced reads has an empty compact opening.
[Routing.compiled](formal/Routing.lean) proves that an active
branch supplies typed evidence with its stated footprint and an
inactive branch has zero footprint.

This search allows four nested descents into arguments. For example,
`f x y` places both arguments at the same level, while `f (g x)` uses
two levels. Planning limits depth to 256 and visits to 16,384 across
goal and elimination searches. Each alternative costs slots even if
the opening disables it. Each read has the following cost.

| Matching positions | Unconditional slots | Gates | Conditional slots | Gates |
| --- | ---: | ---: | ---: | ---: |
| Unrestricted, one | 0 | 0 | 0 | 0 |
| Unrestricted, several | 3 | 1 | 4 | 2 |
| Linear, one | 1 | 0 | 2 | 1 |
| Linear, several consecutive | 5 | 2 | 8 | 5 |
| Linear, with gaps | 10 | 7 | 14 | 11 |

A binary choice adds four slots and three gates. The 4,096-slot cap applies to the
whole plan. Failure to produce a plan or encode a term says nothing
about uninhabitability.

`Applications.text_evidence` gives a quantitative judgment under the
decoded source assumptions. Products of two 256-bit
words raise the bound to 512 bits. `Applications.frequent_link` requires frequent
residual acceptance at **three** distinct certified primes for one
fixed prepared opening with exact omitted definitions. The same
authentication assumptions and single-run caveat above apply.

### From events to algebraic constraints

The [term AIR](proof/src/comparison/search/term.rs) has a column per atom and arrow,
three per additive type and up to twelve per linear variable. That makes
the current verifier simple and limits the size of its public input.
The general design uses variable numbers of rows in fixed-width tables.

| Table | Essential checks |
| --- | --- |
| Code and values | Immutable tagged DAG nodes, valid field counts, indices in scope, references to earlier nodes |
| Control | Program counter, opcode, stack or continuation, checked premises, return target |
| Environments | Persistent parent link, level, value, type and quantity. Extension introduces one fresh level |
| Usage | A live linear lookup consumes a present key. Each additive arm starts from the same version and returns the same residual |
| Conversion | Closures under saved environments, neutral spines, fresh levels, beta and case reductions, equality of heads and arguments |
| Arithmetic | Canonical nonnegative limbs, bounded carries, order and exact signs. Pointers to large values are local handles |
| Statement | Read-only public signature and goal, initial context, accepting state, empty obligations and residual |

Each lookup must be justified. One design emits an access record in
execution order and checks a second copy sorted by table, address and clock.
Enforce identical multisets with a challenge-dependent permutation argument.
Check initialization and read-after-write on adjacent sorted rows. Immutable
nodes require one consistent value at every read. Constrain the keys, sort
order, multiplicities and address bounds. Resource snapshots must have a
canonical comparison, since different update orders can return equal sets.

A general tape needs a rule for each opcode. A prover-supplied Boolean
claiming a successful conversion cannot replace the reduction witness.
The host and AIR should consume the same explicit event format. Compare
the host event checker to the LF kernel on small generated terms, then
mutate each table independently before measuring performance.

## Late choice of characteristic

The design target is to choose the characteristic **after** committing
to the exact integer data and **before** constructing the field trace.
[Zinc+'s projection step](https://github.com/mariari/zinc-plus/blob/55bf1150c9df471ddba4b53db27ee0a38c9d70e4/protocol/src/prover.rs#L355-L425)
shows the distinction between a transcript draw and a pinned prime.
The Winterfell experiments use a fixed Goldilocks field.
A cubic extension increases the challenge space and retains its characteristic.
The [CUDA residual prover](proof/bench/residual.cu) takes the late
prime at runtime. The [host](PERFORMANCE.md#residual-proofs-on-cpu-and-gpu)
still commits to the columns and runs the reverse tape and FRI.

The default `no-replay` executable uses [runtime field arithmetic](proof/src/field.rs)
with 254-bit test primes. See [the integrated path](PROOFS.md#parallel-replay-and-narrow-arithmetic-proofs).
The separate Python experiment checks both modulus sizes and a full coset
extension. The Rust fixture generator uses the default build.

Run this independent [functional experiment](proof/bench/projection.py)
from the repository root.

```sh
cargo run --locked --release --manifest-path proof/Cargo.toml \
  --example replay -- --freeze | python3 proof/bench/projection.py
```

The Rust pass emits 256 rows of an exact arithmetic tape. The largest
integer in this fixture has 937 bits. The reference checks all values,
commits to a canonical encoding of the gate graph, limits and integer
columns, and derives test candidates from that digest with SHAKE256.
It tests two 64-bit and two 254-bit moduli. Each is of the form
`q = k 2^t + 1` with odd `k < 2^t`. A [Proth witness](https://metamath.tirix.org/mpests/proththd)
certifies primality and yields an element of order `2^t`. The experiment
checks residue replay, inverse and forward transforms on every column,
and independent point evaluations of the final 32× extension.

The distribution is deliberately restricted for testing. Its bit length
does not specify a security level. A production protocol requires a justified
prime distribution, bounds for the integer relation and a succinct opening
which binds the reductions to the initial commitment. The full-data check
here cannot supply that opening.

[Projection soundness](SOUNDNESS.md) derives a conservative bound directly
from the finite counter budget. It gives the assumptions for the
integer assignment, the column challenge and transcript retries.

### Radix-two transform

[The Lean FFT](formal/FFT.lean) models a coefficient vector as an indexed
function, derives the evaluation identity and proves inverse recovery by
geometric sums. The coset extension multiplies coefficient i by the i-th
power of the shift, pads to four times the trace length and evaluates on
the larger subgroup. [The staged model](formal/Butterfly.lean) proves the
bit-reversal swap order and the result of increasing block-size passes.
[The in-place refinement](formal/InPlace.lean) tracks which pairs
have been written, proves the running twiddle invariant and shows that
all sweeps preserve those evaluations. The [Montgomery argument](formal/Montgomery.lean) proves the
encoded arithmetic. [Limb accumulation](formal/Limbs.lean) and
[borrow propagation](formal/Borrow.lean) cover the nine-word scratch
buffer and final subtraction over bounded naturals. Machine address
bounds and general correspondence to the compiled Rust loops remain
separate obligations. [Rust tests](proof/src/field.rs) also compare all
outputs with direct Horner evaluation on small domains.

### Testing the link between commitments

[The column check](proof/src/field/link.rs) compares two linear functionals on
the same physical sequence. Let \(a_i\) be the exact wires and \(b_i\)
the candidate reductions. Both use implicit zero padding to \(N=2^m\).
The replay command fixes the integer digest, derives \(q\), digests the
projected sequence and only then samples \(z\) outside the trace subgroup.

For the multilinear opening use low-bit-first coordinates

\[
r_j=\frac{z^{2^j}}{1+z^{2^j}},\qquad
D=\prod_{j=0}^{m-1}(1+z^{2^j}).
\]

The weight of index \(i\) in this multilinear basis is \(z^i/D\).
Consequently the proposed check is

\[
D\,\widetilde{(a\bmod q)}(r)=\sum_{i=0}^{N-1} b_i z^i.
\]

The [Lean proof](formal/Link.lean) establishes this identity by induction on the depth.
The left side uses independent 16-bit reduction and adjacent-pair folds.
The right side uses Horner evaluation over the projected entries in
reverse order. The trace entries are evaluations of the interpolant.
Evaluating that interpolant at \(z\) would compute a different functional.

The [independent test](tests/late.py) expands each basis weight by its
binary index. The Rust tests change one cell and swap two records.
Both sides currently read all their data. For a succinct protocol, the
integer commitment must certify the left opening at this correlated point,
and the STARK must enforce the Horner recurrence on its committed data
along with the endpoint equality. Neither the required opening theorem nor
zero knowledge follows from this algebraic identity. In particular the
printed diagnostic values and digests are public.

### Pulling an opening back to the wire vector

For the [sampled arithmetic proof](PROOFS.md#checking-the-link-to-the-plan)
the verifier needs five interpolated trace values. At the outside
challenge u let λᵢ be the Lagrange weight of row i. For data column c,
write `address(i,c)` for the original wire used in the row. Equality
uses a literal zero in its middle coordinate. Then

```
weight(c,j) = Σ { λᵢ | address(i,c) = j }
T_c(u)      = Σ_j weight(c,j) · wire_j
```

This is the reverse pass of the linear gather operation. An addition
gate and a multiplication gate have the same wiring rule. The quotient
checks which arithmetic operation relates their values. The two selector
openings require only sums over the public schedule. The [implementation](proof/src/field/deep.rs)
uses one batch inversion and keeps three accumulators per wire. Its
tests compare against explicit gathers and inverse transforms.
[The proof](formal/Wiring.lean) permits sharing and arbitrary use order.

The `no-replay` projection verifier evaluates the linear forms by reading
the whole bounded assignment. The [Goldilocks assignment proof](PROOFS.md#experimental-assignment-proofs-with-no-gold)
instead commits to the retained bytes before field selection and checks
the replies with a second sampled proof. The weights depend on both q
and u, so a cache of them needs both challenges in its key.

### Three requests on the integer opening

[WireOpening.lean](formal/WireOpening.lean) constructs one linear
request per data column for the residual layout. It scatters the
weights in gate order, runs the affine reverse pass and moves literal
contributions into a public offset. A word coefficient `c` becomes
`c, 256c, 256²c, …` in the chosen field, in the same little-endian order
as [the commitment input](formal/Encoding.lean). Header bytes and
eliminated destinations get zero weight. The two selector evaluations
come entirely from the plan and interpolation weights.

For example, let `a = 3x`, `b = a + a`, `c = b + 3`. Keep the rows
`c * x = w` and `w = c`. At the point 3 with roots 1 and −1, the row
weights are 2 and −1. The first column opens to `2c − w = 12x − w + 6`.
The verifier can add 6 itself. Only `12x − w` needs a reply. Both uses
of `a` contribute to the coefficient of `x`. The nonlinear cut `w`
remains in the request even when compact transmission omits it.

The [Rust tape](proof/src/tape.rs) uses the same reverse sweep for two
consumers. An ordinary opening multiplies each retiring weight by its
input. The experimental coefficient consumer instead receives a wire
number and its three accumulated weights. It needs no assignment. The
public offset still includes literal contributions, and the selector
values come from the row weights alone.

The callback runs at the first forward use of each private tape input
read by a ring gate. A repeated operand contributes at every occurrence
and retires once. A live input with zero weight still has a callback.
Inputs read only by comparisons, unused inputs and affine destinations
have implicit zero coefficients. For wire `i`, expansion starts at
`headerSize + i × (width / 8)` in the original integer message. This
uses the declaration number even after compaction and slot reuse.
Consumers can expand one block at a time and discard it. A failed
sweep invalidates any callbacks already received.

[WireStream.lean](formal/WireStream.lean) proves that the emitted
coefficients and public offsets equal the three linear requests
pointwise, with the same emission order in each column. It also proves
that reading the corresponding byte blocks of a disclosed record gives
the dense reply. The [independent test](proof/src/field/wire_tests.rs)
still runs the tape on zero and on every private basis input, including
nonlinear cuts. It compares every byte coefficient, then checks all
five values against Horner openings. [Lean](formal/WireCases.lean)
checks Rust's physical colors, ordered word triples, byte displacements,
projection log and replies on rational lifts of the roots and outside
point. It also checks both [prepared layouts](PROOFS.md#preparing-a-verifier-for-repeated-checks)
against Rust's retained slots, offsets and field values, then evaluates
each layout twice at different points. The test compares modulo the
selected prime by cross-multiplication with nonzero denominators.

```sh
(cd formal && lake build WireBlocks)
cargo test --locked --release --manifest-path proof/Cargo.toml --lib \
  field::wire_tests::compare_byte_requests -- --exact --ignored --nocapture
cargo test --locked --release --manifest-path proof/Cargo.toml --features bench --lib \
  field::wire_tests::coefficient_cost -- --exact --ignored --nocapture
```

The [benchmark](proof/bench/coefficients.rs) holds one residual equality
and a 512-bit word width fixed while extending an affine prefix. One
chain keeps adding a literal. The other adds a fresh private input each
time. These are seven-run medians on an i9-12900K after warmup. Each
time includes forming the interpolation weights. Byte expansion includes
the single sweep. Plan compilation, field selection, reply evaluation
and proof checks are outside these timings.

| Prefix | Private inputs | Basis probes | One sweep | With byte expansion |
| --- | ---: | ---: | ---: | ---: |
| 1,024 literal additions | 1 | 71.7 µs | 37.0 µs | 43.3 µs |
| 256 private additions | 257 | 7.94 ms | 14.4 µs | 1.40 ms |
| 1,024 private additions | 1,025 | 113 ms | 42.1 µs | 5.65 ms |

All three use 320 bytes for interpolation prefixes and live adjoints.
Storing three dense vectors adds 96 bytes per message byte, or 12,603,360
bytes in the last case. The test materializes those vectors only for
comparison. This experiment adds no request to a proof and provides
no [authentication of external replies](SOUNDNESS.md#linear-answers-on-the-fixed-bytes)
against the pinned integer record.

### Gold verification with one residual row

A long chain of unrestricted additions can retain every output in Gold.
Omission must be safe even on arbitrary payload bytes. To isolate the
affine prefix, [gold.affine](benchmarks/gold.py) builds a balanced 64-bit
sum and checks its total against a literal. That equality bounds the
inputs. Every addition fits on replay, leaving just the equality.
The shared case repeats one input of value 33. The fresh case uses
distinct inputs of value 23 each. These choices keep every input at
two retained bytes for any power of two from 16 through 2,048 leaves.
Padded mode adds 192 bytes of reserve keys.

Run from the repository root on Linux with an available CPU. To compare
builds, pass a second executable after `no-gold` on the Python command
line. Each check includes process startup, plan parsing, admission, proof
reading and both verification stages. Generation and proving are outside
the timer. The filesystem cache can be warm.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --features experimental-gold --bin no-gold
PYTHONPATH=benchmarks taskset -c 2 python3 - proof/target/release/no-gold <<'PY'
from gold import verify_affine
from sys import argv

for n in (16, 2048):
    for fresh in (False, True):
        print(n, "fresh" if fresh else "shared", verify_affine(argv[1:], n, fresh))
PY
```

The table reports median CLI CPU milliseconds for verification on an
i9-12900K with Rust 1.91.0, seven checks after one warmup. The paired
builds differ only by the
[public transform](proof/src/field/gold/agreement/sampled.rs) change
against `ca45e5a`. Each pair reads the same file. Fresh proofs can change
field selection time, so compare builds on identical packets.

| Inputs | Adds | Retained bytes | Plain before → after | Padded before → after |
|---|---:|---:|---:|---:|
| Shared | 15 | 2 | 7.32 → 7.21 | 33.53 → 33.01 |
| Shared | 2,047 | 2 | 8.27 → 8.20 | 36.17 → 35.31 |
| Fresh | 15 | 32 | 9.64 → 9.59 | 35.22 → 34.63 |
| Fresh | 2,047 | 4,096 | 30.35 → 28.83 | 65.53 → 64.15 |

In a separate instrumented baseline, the shared plain reverse sweep
grew from 3 to 82 µs. At 2,047 additions, preparing the ring and retained
layout, including the cap check, took 636 µs. With fresh inputs
the early domain also grew from 256 to 8,192 rows in plain mode.

### What the compact verifier reads

The [pinned verifier](proof/src/opening/fresh.rs) runs exact checks and
feeds every declaration to the integer commitment, including unused
inputs. Its field cache projects each distinct wire in the retained rows
once. A separate [test consumer](proof/src/field/wire_tests.rs) takes
the coefficient stream and reads a disclosed message by original byte
address. It loads each addressed byte once for all three data columns.
These counts describe different operations on the same record.

[WireReads.lean](formal/WireReads.lean) identifies the requested words
as the supplied inputs used by ring gates plus the reconstructed product
cuts. This includes live inputs with zero weight. The blocks do not
overlap. At width `b` the consumer reads `b/8` bytes per requested word,
after the 85-byte header. The verifier hashes the header and `b/8`
bytes for **every** declaration. Exact operand loads count repeated
reads, including comparisons. A fresh definition computes its destination
instead of reading it.

| 512-bit additions before one equality | Compact words | Exact operand loads | Bytes hashed | Field projections | Words requested | Bytes requested |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 with a literal | 1 | 34 | 1,237 | 1 | 1 | 64 |
| 1,024 with a literal | 1 | 2,050 | 65,749 | 1 | 1 | 64 |
| 16 with fresh inputs | 17 | 34 | 2,261 | 1 | 17 | 1,088 |
| 1,024 with fresh inputs | 1,025 | 2,050 | 131,285 | 1 | 1,025 | 65,600 |

Both shapes end with the same wire on both sides of the equality,
so its second use hits the cache. The test counts logical loads and
message bytes. It excludes parsing, proof bytes and machine-level
memory traffic.

```sh
cargo test --locked --release --manifest-path proof/Cargo.toml --features bench --lib \
  field::wire_tests::verifier_reads -- --exact --ignored --nocapture
```

Given a successful compact replay and pin comparison, the verified
slot assignments, field encoding, domain and outside point,
`WireReads.disclosed` shows that reading those blocks from the matching
message gives the same five openings as the forward verifier. It
requires agreement on every requested byte. The test also changes an
unused input, a nonce and a late comparison. Each change fails verification
even when the same addresses were read. The read counts alone give no
way to authenticate a reply or skip exact replay.

### Verifying three local replies

The [test-only reverse verifier](proof/src/opening/replies.rs) and
[resident forward verifier](proof/src/opening/prepared.rs) share one
preparation procedure. Every declaration enters the integer hash in
order. A compact opening checks every gate. A full residual opening
checks the omitted affine equations and exact side conditions.
The reverse collector copies the requested private blocks directly
from the bytes entering that hash, including reconstructed product cuts.
The field is selected only after the supplied pin matches. A failed
check discards the entire preparation.

Each later verification derives the outside point from the proof again.
The reverse sweep decodes each requested block once, accumulates the
three replies together and adds the public offsets. Those five values
enter the [ordinary verifier](proof/src/field/fri.rs), including both
selectors. The test obtains a report only after the opening comparison
and the remaining sampled checks succeed. This experiment accepts no
external replies and adds no proof fields.

[WireBlocks.lean](formal/WireBlocks.lean) proves that each requested byte
is recovered from its original declaration. The same packed blocks give
the forward projection's five values for every admissible later query.
The result assumes the supplied pin test. It does not establish when the
record was fixed, authenticate a remote answer or supply the sampling
hypotheses in [WireOpening](formal/WireOpening.lean).

```sh
cargo test --locked --release --manifest-path proof/Cargo.toml --features bench --lib \
  field::wire_tests::resident_replies -- --exact --ignored --nocapture
```

The [benchmark](proof/bench/coefficients.rs) increases the affine prefix
from 16 to 1,024 additions at 512 bits. Each chain ends in an equality
reading the same wire twice. The last shape squares the sum before the
equality, leaving two residual rows. Each time is a median of seven
runs after warmup on a pinned i9-12900K thread with Rust 1.91.0.

| Additions | Field trials | Forward / reverse setup µs | Pinned stream µs | Forward / reverse verification µs | Forward / reverse retained bytes | Reverse bytes read |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 literal | 10 | 72 / 71 | 213 | 140 / 128 | 314 / 752 | 64 |
| 1,024 literal | 573 | 4,616 / 4,620 | 4,810 | 153 / 154 | 314 / 8,816 | 64 |
| 16 fresh inputs | 286 | 2,229 / 2,231 | 2,404 | 149 / 135 | 314 / 1,904 | 1,088 |
| 1,024 fresh inputs | 18 | 445 / 440 | 589 | 146 / 246 | 314 / 82,544 | 65,600 |
| 1,024 literal then square | 102 | 978 / 971 | 1,131 | 150 / 155 | 356 / 8,888 | 128 |

Setup includes tape compilation, compact validation, hashing and field
selection. Compare within each row since different pins change the field
search. Pinned streaming includes fresh preparation. Both resident times
include deriving the outside point and verifying the complete proof.
Storage counts each object and its owned arrays, excluding the shared
plan, temporary work and allocator metadata. Reverse reads count the
requested private bytes per query. The separate reverse interpolation
prefixes and live adjoints take 320 bytes for one row and 352 for two.

With 1,024 fresh inputs the reverse query alone took 113 µs against
14 µs for the forward query. The forward store retains a single projected
word for the equality. The reverse path still has to read every private
input contributing to it. The normal verifier keeps the forward path.

## Two forward passes

1. Evaluate over exact No naturals. Freeze the selected control path,
   addresses, sharing and witness. Comparisons and indexes are exact.
2. Evaluate the polynomial gates over the proof field. Retain the residue
   columns required by later checks. Bind every control decision back to the
   input through range checks, lookup consistency and appropriate branch rules.
3. Commit to the main trace. After deriving the relevant transcript
   challenges, compute and commit auxiliary columns for lookups or batching.
   A checkpoint can regenerate a committed column exactly. It cannot choose
   new values after seeing a challenge.
4. Interpolate columns over the trace subgroup, extend onto a larger coset,
   evaluate constraints, commit and run the low-degree protocol. The
   [padded Gold experiment](SOUNDNESS.md#repeated-attempts-on-one-plan)
   models masking for a fixed public statement. Hiding arbitrary LF
   execution and its control flow remains a separate research goal.

Residue replay preserves ring operations. It cannot establish arbitrary
natural equality, order or a memory address by itself. Keep limb witnesses
or independently justified bounds where an integer fact matters.
Reverse accumulation can batch constraints over shared inputs after
their weights are known. The AIR still has to enforce the original gates.

## First acceptance test

Use the existing `apply.no` and `swap.no` proofs, then a nested lambda
and the implicit vector constructor from `data.no`. Grow the number of
binders and constructors without adding columns. Reject a redirected
environment link, a repeated linear key, unequal branch residuals, a
fabricated type, a wrong constructor reduction and a changed public goal.
Require fixed-width commitments and a verifier that reads the statement
or an agreed digest plus the proof, with no linear pass over the trace.
The [transpose example](#erased-motives) now runs through both event
checking and arithmetic replay using an opaque vector library.

[Measurements](PERFORMANCE.md) separate arithmetic replay from the field
transforms. Neither microbenchmark is a proof of general LF checking.
