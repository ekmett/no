# Language semantics in No

The target is to express a language in LF, execute its judgments, and
check metatheorems about all derivations in a specified context. The
starting point is Pfenning's [natural semantics in Elf](https://www.cs.cmu.edu/~fp/papers/elp91.pdf).
The further target is [Twelf's totality judgment](https://twelf.org/wiki/percent-total/)
with quantitative hypotheses.

## An executable preservation relation

Run the [ordinary](examples/stlc.no) and [linear](examples/linear-stlc.no)
call-by-value examples from the repository root.

```sh
d=$(mktemp -d)
for name in stlc linear-stlc; do
  target/release/no --proof "examples/$name.no" > "$d/$name.proof"
  target/release/no --verify-proof "$d/$name.proof" "examples/$name.no"
done
```

The metatheorem we want is

```text
For every E : eval M V and D : of M A in the specified world,
produce D' : of V A and a derivation of pres E D D'.
```

Induct on E. The literal case uses the literal typing rule. The lambda
case returns the original typing derivation. In the application case,
invert the typing of the application and use the three smaller evaluation
derivations.

```no
pres e1 d1 (ofLam db) ->
  pres e2 d2 dv ->
  pres e3 (db v dv) dw ->
  pres (evApp e1 e2 e3) (ofApp d1 d2) dw
```

The first call exposes the hypothetical derivation `db`. The second
obtains the argument typing `dv`. Application `db v dv` substitutes both
the value and its typing derivation. The third call supplies `dw`.
This is why the body should be an LF function. Neither a de Bruijn
substitution lemma for the object language nor a special evaluator opcode
appears in these clauses.

The first example computes the result typing of `(λx. x) 42`. Its
certificate includes `presApp presLam presLit presLit`. The second
evaluates `(λf. f 0) (λx. x)` with linear typing hypotheses. Each
of these checks an instance. Neither checks that the clauses cover
every derivation. In particular, proving preservation conditional on E
allows the object evaluator to be partial.

[The Lean reference](formal/Stlc.lean) proves this theorem for the
de Bruijn model with a fixed signature and arbitrary typing contexts. The function `preserve` returns the output
derivation together with the preservation proof, by structural recursion
on the evaluation. `total_linear` proves that an input with one use
of each bound variable retains this property. `unique` establishes
uniqueness of the value for a fixed choice of local results, independently of typing. These results depend
on exactly the constructors of the reference model. A general checker
must recover the same case analysis from a user's LF signature and
justify the representation of binders. [Differential tests](tests/stlc.py)
compare both LF signatures with the Lean function on six input terms and
check the output derivation as live evidence.
[The resource theorem](formal/StlcUsage.lean) connects each de Bruijn
typing derivation to an explicit quantitative certificate. The
`open_preservation` theorem starts with an arbitrary list of object
types and an arbitrary live budget. Given evaluation and a successful
typing check, it produces a typing derivation for the result that returns
exactly the same residual. The context uses one kind of linear block.
Arbitrary user-defined worlds remain open.

For `(λz. z) (λx. f x)` in the context `[f : base → base, y : base]`,
evaluation produces the open closure `λx. f x`. Both typings consume
`f` and leave `y` live. The proof uses the substitution equation
`uses(body[v/0],i) = uses(body,i+1) + uses(body,0) * uses(v,i)`.
A linear bound variable contributes one copy of the argument's demand.

[The HOAS resource projection](formal/HoasUsage.lean) puts each
`x : tm` and `h : of x A` in adjacent lexical slots. Object index `i`
uses proof index `2*i`. The checker still sees exactly `i` younger
linear hypotheses. The projection proves the same residual theorem
for this doubled telescope. The [open examples](examples/linear-stlc.no)
use `hf` under another lambda and keep `hy` for a later premise.
Erased indices do not contribute to this resource projection.

### Adequacy for the canonical signatures

[Hoas.lean](formal/Hoas.lean) distinguishes object application from LF
application of the constructors. It shows that LF beta reduction of
`F V` implements capture-avoiding object substitution, and reflects and
preserves evaluation on the image of the encoding. [Adequacy.lean](formal/Adequacy.lean)
proves that the canonical explicit typing trees are precisely the images
of de Bruijn derivations, with hidden indices represented in the judgment.
The encoding reflects equality on typed terms. The linear theorem starts
from a canonical HOAS typing and evaluation, and produces an output typing
with the very same residual set of LF levels.

These results fix the grammar of constructors and assume canonical forms.
Relating No's entire LF signature, elaboration and normalization to this
grammar remains open. The [comparison](tests/stlc.py) generates LF input
syntax from the Lean encoding, then compares the complete explicit typing,
evaluation and preservation trees and replays them in No.

### Substitution in the third request

Two LF applications compute the input proof for the last premise of
`presApp`. [HoasSubstitution.lean](formal/HoasSubstitution.lean) proves
that applying `λx. λh. db` to the value and its typing proof yields
exactly the encoding of `Of.apply`. Moving under one object lambda
shifts a free proof variable by **two** LF binders. Shifting by one
would point to the erased term. Before the third evaluation runs, the
instantiated typing already returns the same live levels as the original
application. An ambient hypothesis reserved for another premise stays live.

[HoasSchedule.lean](formal/HoasSchedule.lean) links the two computed
columns of the [projected request](#indexed-clause-schedules) to the
typed interpreter. The `ofLam` match identifies the body and its
hypothetical derivation. The next call supplies the value and the returned
typing. Moving a parameter declaration changes its level, so `link`
reads all four levels from those calls. For any two answers to that
clause, `follows` locates the third request in the continuation. Given
canonical interpretations of the four fields, it identifies `F V` and
`db v dv` with the term and typing of the interpreter's third input.

### Canonical typing fields

A closed application can still be ill typed. For instance,
`(λx. λh. x) (lit 7) ofLit` returns `lit 7` where a typing proof is
required. [HoasQuote.lean](formal/HoasQuote.lean) starts from canonical
terms and typing derivations. It quotes constructors with their implicit
arguments and puts abstractions in a finite table shared by the calls.
References to this table occur only in ground substitutions. Reading
the quotation recovers the exact object syntax and explicit proof.

[HoasTyping.lean](formal/HoasTyping.lean) identifies the three typing
constructors by their indices, arities and field types. It checks the
two local arguments of the hypothetical field in order. The first is
an erased term. The second is evidence for that term at the argument
type. Its grade agrees with the grade of the hypothetical field.
The usage trace computed from these declarations coincides with the
one for the canonical lambda proof. In the linear case successful
checking of the parent implies exactly one use of the bound evidence.

For the empty preservation world, [HoasPremise.lean](formal/HoasPremise.lean)
supplies the first two quoted answers to the projected continuation at
their required result indices. It proves that replacing the two computed
columns by quotations of their substitutions preserves their meaning.
The new typing column is canonical at the new term index. The proof
uses typed inputs, a table containing their required abstractions and,
for the linear signature, a successful live check of the parent. A
schedule without those witnesses cannot establish the same conclusion.

### Transporting a normalized request

[Transport.lean](formal/Transport.lean) separates the meaning of a
request from the syntax that the scheduler inspects. A replacement
must preserve the interpretation of the column. When application
respects this equality, every larger expression built from the row
has the same interpretation. Executing its graded resource trace gives
the same result on every input budget, including failures.

The scheduler also needs the original expression in the column used
for descent and in every column referenced by the output family.
For example, reducing an LF identity applied to `lit 7` preserves the
value but shortens the measured expression. A result type that mentions
the expression can change syntactically as well. The theorem therefore
protects these columns from replacement. A compatible answer to the
normalized request can then resume the original continuation with the
same evidence and all previously observed bindings intact.

For `presApp`, the two replacements are the source term and its typing
proof. Descent uses the evaluation proof. The output family uses the
result term and its type. The [substitution proof](formal/HoasPremise.lean)
establishes the two replacements at any distinct positions in an open
request. The interpretation forgets erased constructor arguments.
For example, the two quotations of `ofLit {7}` and `ofLit {8}` differ
but both yield the explicit proof `ofLit`. Equal interpretations alone
cannot establish LF conversion or typing. The STLC instance separately
proves that the new evidence is canonical at the required indices.

In an open linear context, the function receives the caller's budget
and the argument receives exactly the function's residual. The third
premise starts from the caller's original budget because its evidence
substitutes the first two answers. It leaves exactly the same levels as
the parent application. [The resource law](formal/HoasSubstitution.lean)
characterizes each remaining level. Its input bit must have been live,
and its object variable must occur zero times in the checked term.

For example, `(λh. λx. f (h x)) (λy. g y)` consumes `f` and then `g`.
In four repeated blocks with proof levels `7, 5, 3, 1`, start with
`7, 5, 3` live. The function leaves `5, 3` and the application leaves
`3`. The already spent level `1` stays unavailable. Under both `x` and
`y`, the proof of `g` has de Bruijn index 6. Missing a block shift gives
index 4, captures `f` and attempts to spend it twice. The [open request
theorem](formal/HoasPremise.lean) uses the supplied evaluation and typing
of the substituted term to justify its canonical input.

## What runs today

[LF resolution](src/relational.rs) carries one substitution across
premises. Solving `eval M (lam F)` and `eval N V` supplies the unknowns
in `eval (F V) W`. A hypothetical premise opens fresh locals. The
elaborator defers constraints on unsolved younger holes and forbids
escaping local variables. Alternatives restore the substitution and
discard temporary syntax. Completed terms go through ordinary elaboration
and quantitative checking. Query answers are printed and rechecked
against the original query.

Ordinary `%synth` and direct single typed queries try higher-order
resolution before first-order search. It handles implicit indices,
arrow premises and local hypotheses. Use a named LF definition for a
lambda in a query. Supply an implicit prefix of the family positionally
in the query. A certificate prints those fields in braces.

The elaborator retries deferred equations in order as holes acquire
solutions. For an application of an unknown function to become a
pattern, its arguments must be distinct locals introduced after the
function. At the original depth no such locals exist. If the opposite
side has a rigid head, the equation can therefore wait until the
function itself is solved. Each visit still costs a step. Other
equations retain ordinary retry behavior. This applies to the
elaboration of both discovered and supplied proofs.

The checked projection records which active declarations may need
higher-order resolution, including those contributed by opened modules.
Bare aliases can forward a known family identity. Query-local reduction
exposes the remaining binders and result heads, including hidden products.
The same traversal reads local hypotheses and instantiates selected rules.
Only signature identities survive backtracking. An unclassified open
result leaves coverage incomplete. A complete higher-order miss can report
`no_answer` even when the family has no first-order projection.

Each search indexes visible declarations by result family in source
order, extending the index only as needed. A local hypothesis is
considered in its own context. Before allocating an instance, the
resolver can rule out a declaration whose result and the current goal
use distinct rigid constructors in corresponding fields. It saves the
continuation only if another head might match. It never reads ahead
into the unvisited suffix for that test. Looking ahead among indexed
rivals costs at most as many steps as copying the continuation.

The resolver searches by the depth of the proposed proof syntax.
Each application and lambda adds a layer. When a matching alternative
needs more depth, the next pass doubles the allowance up to the
[LF reconstruction limit](src/core/lf.rs). Rejected alternatives and
repeated passes consume the same fuel. `budget_exhausted` reports
discovery running out of steps. Replaying a candidate against the
original query has a separate checking budget.

Higher-order search does not enumerate derivations or implement general
higher-order unification. A first-order projection can still supply a
checked answer. If it cannot account for an unexplored rule, a failed
projection reports `unresolved`. This also applies to `%query all`,
which uses the first-order projection. Decoded search reports an error
when a higher-order rule lacks a projection that preserves its blocked
obligations. A retained suspension lets first-order guards rule out its
branch. Ordinary predicate callbacks still use first-order application.

## Modes

Both examples now include the short declarations

```no
%mode eval +M -V
%mode pres +E +D -Result
```

[Mode checking](src/core/modes.rs) treats `+` as known on entry, `-` as
determined on return and `*` as imposing neither condition. These
labels describe the explicit arguments. The checker recovers hidden
indices through the types of known arguments. In `pres`, the type of
`E` determines the term and its value. The type of `D` supplies the
object type. The two input derivations together therefore fix all three
implicit indices.

The checker analyzes clauses in the signature, including those added
after the directive. Modes, worlds and termination expose the products
and result of each clause by weak-head reduction. For example, given
`through : color -> color -> type = x y => r x y`, a clause returning
`through red red` has to respect the mode of `r`. A premise `r x x` in
mode `+X -Y` requires `x` to be known before the call. Otherwise output
coverage could treat a fixed value as a fresh answer.

A premise must have its inputs before the checker credits any of its
outputs. Reversing the order of the three calls to `pres` fails because
`db` and `dv` have not been produced yet. Modes do not control search
order or change the grade of a binder. In particular,
`%mode eval +M -V` does not promise that every term evaluates.

[The Lean data-flow theorem](formal/Modes.lean) considers two assignments
that agree on the observed inputs. They must agree up to conversion on
the inputs of the first call. If its outputs also agree, they must agree
on the next call's inputs, and so on. This conditional formulation allows
nondeterministic relations. It uses an abstract pattern language with
explicit constructor cancellation laws. Extracting patterns and inferring
the implicit modes from LF types are outside the theorem.

This first fragment supports direct heads with arrow premises, one
mode per family, and no local world extension inside a premise.
Declare the mode of each participant before checking its mutual
calls. The checker follows transparent aliases of the premise and
result heads. Higher-order mode reconstruction and simultaneous
inference of modes remain outside the analysis. The checker does not
use a mode declaration to justify a theorem.

## Graded context blocks

[The linear example](examples/linear-stlc.no) describes the context for
a typing judgment with a [block](https://twelf.org/wiki/percent-block/).

```no
%block bind : some {A : tp} block {0 x : tm} {1 h : of x A}
%worlds (bind) (of _ _)
%worlds () (eval _ _) (pres _ _ _)
```

The typing context can grow by any number of these blocks.
The erased parameter `A` must be well typed before the block starts.
The variable `x` may occur in types. The evidence `h` must be used
once in a live derivation. Write `{h : of x A}` for unrestricted use.
Each brace group in a block binds one name. The `some` parameters are
erased, and the `block` fields default to unrestricted. A block supplies
a schema only. It adds no evidence to the global signature.

[World checking](src/core/worlds.rs) walks the direct arrow premises of
constructors. The callee must admit the caller's block names and the
hypothetical extension must split into complete permitted blocks.
`%worlds (a | b) (p _)` admits mixtures of the two blocks. The
algorithm retains every reachable field boundary, since a short
matching block may prevent a match later. At each boundary it
reconstructs the `some` arguments, checks them in the preceding
context and compares the instantiated graded telescope by conversion.

[The Lean model](formal/Worlds.lean) proves that the reachable-boundary
algorithm accepts exactly the extensions generated by whole blocks and
that inclusion transports the caller's prefix. It assumes the individual
block matching judgments. This is a conservative world check. It uses
literal inclusion of block names and direct family heads. It does not
infer subordination, prune irrelevant hypotheses or prove coverage
of arbitrary local assumptions. The examples declare an empty world
for preservation. The [repeated-block variant](#preservation-under-a-repeated-block)
uses the same signatures in open contexts.

## Descent on derivations

The examples also check a simple [termination order](https://twelf.org/wiki/percent-terminates/).

```no
%terminates E (pres E _ _)
```

This selects the first explicit argument. It must be an input.
For each direct recursive premise, No checks that its corresponding
argument is a parameter strictly underneath a rigid constructor in the
head. Matching uses levels so that the parameter can occur at different
de Bruijn indices on the two sides. No rechecks the order on later
clauses.

A single directive can group several relations, as in
[`%terminates N (even N _) (odd N _)`](#mutually-recursive-rule-trees).
Each relation selects a position in its own explicit arguments.
No checks the caller's selected input against the callee's selected
input, including when those positions differ. Every call must stay
inside the group and decrease strictly. No installs the whole order
only after checking every member. A decrease only around an entire
cycle remains outside this check.

In `presApp`, the measures are `e1`, `e2` and `e3`, each a subtree
of `evApp e1 e2 e3`. Choosing the second input instead fails on the
third premise. The proof `db v dv` is constructed by substitution.
Likewise `%terminates M (eval M _)` fails on the new object term
`F V`. This test cannot decide termination in general.

[The Lean theorem](formal/Descent.lean) proves the recursive call
relation well-founded for the abstract pattern grammar and handles the
three evaluation subtrees directly. It assumes free constructors.
It does not establish termination of elaboration, implementation
correspondence or exhaustiveness of the proof search strategy.

### Lexicographic descent

In [Ackermann's function](examples/ackermann.no) each individual
coordinate fails as a structural measure. The first premise of
`asS` leaves `s m` unchanged. The premise of `asZ` increases the
second input from `z` to `s z`. The pair works in this order.

```no
%terminates {M N} (ack M N _)
```

Every named coordinate selects a distinct explicit input in each
member of the group. Compare the coordinates in brace order, even
when a callee takes them in another order. An equal prefix must have
the same rigid constructor structure, literals and parameter levels.
At the first difference the recursive argument must be a parameter
strictly below a rigid constructor of the corresponding head input.
All later arguments may change, subject to the usual mode and type
checks. In `asS`, from head inputs `(s m, s n)`, the first call
`(s m, n)` decreases the second coordinate. Its answer `k` supplies
the second input of `(m, k)`, where the first coordinate decreases.
No bound on `k` is necessary.

For a direct recursive relation with the [schedule](#indexed-clause-schedules)
projection, check the order independently of coverage.

```sh
d=$(mktemp -d)
p=examples/ackermann.no
target/release/no --schedule ack "$p" > "$d/plan"
target/release/no-check --verify-schedule ack "$d/plan" "$p"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --termination
```

The schedule header lists the measured positions in the full telescope,
including any offsets for implicit parameters. The [Lean check](formal/ScheduleOrder.lean)
verifies their membership in the explicit input axes, the scope and
order of available answers, and strict descent of every projected call.
It proves the resulting relation well-founded under arbitrary clause
substitutions. Each edge may use a different substitution.

Removing the base clause leaves a terminating relation with a missing
case. [Recursive checking](#recursive-inputs-from-earlier-answers)
also requires coverage and a justification for each recursive input.
The local and normalized modes and the rule-tree interpreter require
a single measure. [Grouped schedules](#mutually-recursive-schedules)
also allow lexicographic descent across families.

## Stable families

The examples use `%freeze tp tm of eval pres` after the rules. Like
[Twelf's freeze directive](https://twelf.org/wiki/percent-freeze/),
the [checker](src/core/freeze.rs) prevents a subsequent signature from adding
a constructor to a frozen family. A checked definition can still name
an existing derivation. The check unfolds transparent aliases to find
the result head.

For ordinary products the dependency graph has an edge from the result
family to each argument family. Domains that are themselves products
contribute edges too. Once `p` is frozen, a new family may depend on
`p`, but `p` cannot acquire a new dependency, even through another family.
[The Lean graph theorem](formal/Freeze.lean) proves this property for
the computed transitive closure. It assumes the extracted graph.

Freezing fixes direct constructor heads and these product dependencies.
It does not rule out arbitrary postulates, impredicative elimination,
or indirect evidence obtained from other connectives. A coverage theorem
must separately justify that its canonical cases are exhaustive for
the permitted fragment.

## Input coverage

In both examples, `%covers pres +E +D -Result` checks one layer of
[constructor coverage](https://twelf.org/wiki/percent-covers/). No splits
the two explicit inputs on the heads of their frozen families. They
share a source term index. This leaves the following cases.

| Evaluation | `ofLit` | `ofLam` | `ofApp` |
| --- | --- | --- | --- |
| `evLit` | `presLit` | clash | clash |
| `evLam` | clash | `presLam` | clash |
| `evApp` | clash | clash | `presApp` |

[The checker](src/core/coverage.rs) instantiates the constructors with fresh
parameters, refines the shared indices and rules out rigid clashes. It
then treats the remaining case parameters as rigid. Only parameters of a
candidate rule may be solved. For example, a rule for `lit 42` cannot
cover the case of an arbitrary literal. A rule that repeats a variable
cannot cover two independent fields.

The check requires a declared mode, a declared empty world for the
relation, and frozen constructor families for the relation and the
explicit inputs. It supports first-order indices, including an
eta-expanded family parameter. It can reject valid deeper splits.
Unresolved equations and unsupported syntax are errors. The projection
assumes canonical constructor-headed evidence. The first-order
[Lean certificate checker](formal/Coverage.lean) proves soundness of
refining equations and fitting a clause to a case. It also proves the
STLC head matrix exhaustive in the reference model.

A supplied matrix needs two checks. Give `no-check` your own LF
source and imports. It checks the declarations, resolves the requested
family and compares the regenerated projection byte for byte with the
matrix. Then `no-lean` checks coverage of that same matrix.

```sh
(cd formal && lake build no-lean)
d=$(mktemp -d)
p=examples/stlc.no
target/release/no --coverage pres "$p" > "$d/input.cases"
target/release/no --proof "$p" > "$d/proof"
target/release/no-check --verify-coverage pres "$d/input.cases" --evidence "$d/proof" "$p"
formal/.lake/build/bin/no-lean --coverage "$d/input.cases"
```

Both `no-check` and `no` support `--verify-coverage` and
`--verify-output-coverage` without discovery. Generated bindings
such as the `%synth` definitions in [stlc.no](examples/stlc.no) require
`--evidence`. If supplied, the text or explicit LF graph must replay
every binding and query. A query alone needs no evidence to regenerate
the projection.

`NO-COVER-1` records the unsplit inputs, the full constructor choices
per explicit input, and the rule patterns. Variables in different
rules are local to their rules. Instance variables are shared across
the inputs and constructor axes. [The Lean verifier](formal/CoverageMatrix.lean)
constructs the Cartesian product itself. For each tuple it proposes
a sequence of equation refinements and checks it independently.
`all_cases` proves that for every choice of one constructor per axis,
all satisfying substitutions are covered by a rule. It does not assume
the proposal algorithm finds a certificate whenever one exists.
The executable limits the product to 4,096 tuples across 16 axes and
bounds refinement and expansion. Exceeding a bound cannot prove coverage.

A [pruned matrix](tests/schedule.py) can pass Lean and fail source
comparison. A faithful projection of an incomplete relation can pass
comparison and fail Lean. The Lean theorem assumes the decoded matrix.
The Rust projection, text reader and adequacy of the constructor
fragment remain outside that theorem.

Standalone input and output matrices now number constants by declaration
order so text and graph replay agree. **Regenerate older matrices for
exact comparison.** Success establishes equality of projected problems.
Adding a constructor to an axis or changing its arity changes the
choices. Renaming the relation or a constructor, or changing the type
of an unindexed field, can leave the matrix unchanged.

A matching input head says nothing about the success of its premises.
For instance, an intentionally looping rule may cover an input and
fail the descent test. The lambda result of the first recursive call
in `presApp` requires the additional output inversion check below.

## Output coverage

Check the recursive result patterns independently.

```sh
d=$(mktemp -d)
p=examples/stlc.no
target/release/no --output-coverage pres "$p" > "$d/output.cases"
target/release/no --proof-graph "$p" > "$d/graph"
target/release/no-check --verify-output-coverage pres "$d/output.cases" --evidence "$d/graph" "$p"
formal/.lake/build/bin/no-lean --output-coverage "$d/output.cases"
```

The [output projection](src/core/coverage.rs) builds one matrix per call.
The fragment requires direct self-calls, an empty declared world,
frozen constructor families and one explicit final output. The case
columns start with the variables already known at the call site.
The rule must reproduce those columns before matching the returned value.
In `presApp`, the first call's result has type
`of (lam F) (arr A B)`. Its only compatible constructor is `ofLam`,
which exposes the body derivation. The other two calls have fresh outputs.

[The output theorem](formal/CoverageMatrix.lean) proves that each accepted
matrix fits the returned constructor without changing any known parameter.
[Two negative controls](tests/record.py) reject a call demanding a fixed
color and one demanding an output equal to its input. Both relations
pass input coverage and descent. This is the distinction addressed by
[Twelf's output coverage check](https://twelf.org/wiki/coverage-checking/).

The list of calls in `NO-OUTPUT-1` comes from the verifier's projection.
The theorem does not prove that the projection found every call, or that
the matched fields themselves have well-typed inhabitants. Passing these
checks does not install an LF theorem.

## Indexed clause schedules

A clause also needs a value for **every parameter**. Add
`{0 impossible : of (lit 0) (arr base base)}.` to the start of
`presApp`. Both matrix projections above stay byte-for-byte identical.
But the only typing constructor for a literal gives it type `base`.
The extra parameter cannot be filled in a canonical application of
the clause. The [schedule tests](tests/schedule.py) also place this
parameter between recursive calls.

Regenerate the schedule from the intended source and its imports.

```sh
d=$(mktemp -d)
for name in stlc linear-stlc; do
  p="examples/$name.no"
  target/release/no --schedule pres "$p" > "$d/plan"
  target/release/no --proof "$p" > "$d/proof"
  target/release/no-check --verify-schedule pres "$d/plan" --evidence "$d/proof" "$p"
  formal/.lake/build/bin/no-lean --schedule "$d/plan"
done
```

The [projection](src/core/schedule.rs) uses the checked mode, declared
world, structural order and frozen constructor families. It
records all erased parameters, all direct unrestricted recursive calls
in telescope order, their full argument lists and the conclusion. Each
parameter keeps its original level even across a premise proof. The
reader derives each call's result type by substituting its inputs into
the callee's output schema.

For `presApp`, the first result has type `of (lam f) (arr a b)`.
Only `ofLam` can match. The match supplies `db`, the second result
supplies `dv`, and the third request uses both in `db v dv`.
An additional typing for a lambda at `base` is impossible at the first
call's indices. An additional typing at `arr a b` can invalidate
the inversion even when input coverage still passes.

[The schedule theorem](formal/Schedule.lean) and its
[text entry point](formal/ScheduleText.lean) give a local rule tree
satisfying `Ready` and `Builds` for every closed input instance whose
constructor choices satisfy the projected index equations. The tree
follows a matching clause. Each request is closed and decreases on
the selected argument. Every compatible constructor returned at a
call must extend the current substitution without changing any earlier
bindings. At a leaf, one substitution fills all parameter slots and
instantiates the conclusion and each premise.

The Rust projection supplies the statement. `--verify-schedule` checks
that the supplied bytes agree with the projection regenerated from
the named family, its source and the current imports. When declarations
use synthesis, supply `--evidence` to replay all required bindings
and query answers without discovery. A query alone creates no binding
needed by the projection. For one relation the default Lean command
reports **local** acceptance and shows which recursive inputs need a
separate proof.

### Mutually recursive schedules

Choose any member of the termination group as the entry point.
For [parity](examples/parity.no), one schedule includes both `even`
and `odd`. Check it against the source, then ask Lean to establish
descent alone or recursive coverage as well.

```sh
d=$(mktemp -d)
p=examples/parity.no
target/release/no --schedule even "$p" > "$d/plan"
target/release/no-check --verify-schedule even "$d/plan" "$p"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --termination
formal/.lake/build/bin/no-lean --schedule "$d/plan" --recursive
```

The `NO-SCHEDULE-GROUP-1` header names the entry point. One symbol
table covers the entire group. Each `member` section names a relation
and lists its measured positions, followed by its own axes, result
choices, fields and clauses. Each `call` names its callee after the
premise level, including calls within a member. All members require
declared empty worlds and frozen signatures. Changing an imported
sibling or selecting another root can invalidate the saved projection.
Single relations retain the `NO-SCHEDULE-2` format.

The [group checker](formal/ScheduleGroup.lean) tracks the family and
the full input row together. `--termination` checks every member. It
compares the caller's selected coordinates to the callee's in their
respective orders. They must have equal measure widths, though their
input arities and measured positions can differ.

`--recursive` checks coverage for every member. Each call must match
every constructor its callee can return at the requested indices.
The enclosing clause then builds an answer of its own result type.
It may forward an answer directly when the return patterns, instantiated
types and constructor choices agree. There are three ways to establish
that recursive requests are legal.

* [Inherited inputs](#inherited-recursive-inputs) take each callee
  argument from a direct field of a caller input. Argument positions
  and result types can differ between the two families.
* [Constructor trees](#recursive-inputs-from-earlier-answers) allow
  different input arities. All members use the same free, unindexed
  sort for every argument and answer. The callee determines the number
  of arguments. Each one must be a complete tree after substitution.
* [Typed requests](#indexed-answers-as-inputs) use the frozen first-order
  signature. A later premise can use an earlier answer at its actual
  indices, even when the callee takes its arguments in another order.

The [schedule tests](tests/schedule.py) exercise all three. In one
group `q n` returns a bit `b` and `p (s n)` wraps it in `tag {(s n)} b`.
In the reverse direction `q (s n)` matches `tag {n} b` from `p n` and
returns `flip b`. Adding another constructor for `mark n` leaves descent
intact but makes the match incomplete. The two different answers to
`q z` are both allowed.

In another group the answer `a` from `long (s n) n a` supplies an input
to the next premise `long (s a) n r`.
Both calls occur in a clause for `short (s n) r`. The two arguments of
`long` are checked at its own input positions. The return match binds
the same constructor tree that the callee produced, so applying `s` to
it builds a well-formed argument for the next call.

The first two rules give a result and a projected derivation for every
canonical input. The typed rule gives them for every input row that
checks against the member's telescope. Removing `oddZ` preserves descent
but loses coverage even when the entry point is `even`. The local and
normalized modes accept single relations only.

## Inherited recursive inputs

In [tree-zip.no](examples/tree-zip.no), `zip` takes two trees at the
same shape index. At a fork it pairs the left children at shape `l`
and the right children at shape `r`. The local checks alone would allow
a malformed schedule to pair the left child of one tree with the right
child of the other. The LF type checker and the recursive schedule check
both rule out that substitution.

```sh
d=$(mktemp -d)
target/release/no --schedule zip examples/tree-zip.no > "$d/zip"
formal/.lake/build/bin/no-lean --schedule "$d/zip" --recursive
target/release/no --proof examples/tree-zip.no > "$d/proof"
target/release/no-check --verify-proof "$d/proof" examples/tree-zip.no
```

In [paired-parity.no](examples/paired-parity.no), `left` consumes a
length-indexed path and a clock, while `right` takes them in reverse
order. A step passes both children to the other relation, which returns
a third sort, `side`. The path child has the shorter length index. The
clock child may start with any clock constructor, even `pause`, which
never starts a recursive call itself. The checker therefore matches
all possible constructors, including the grades and indexed domains
of their direct fields, across the two lexical namespaces.

The projected input constructors carry their recursive fields, their
types and their grades. The checker matches the parent constructor,
its indices, the child and the requested child indices together.
[Inheritance.lean](formal/Inheritance.lean) proves that this match
recovers canonical evidence for the child from the parent's evidence.
When every recursive input passes, induction on the checked call relation
gives an output and a projected derivation for every canonical finite
input. Canonical inputs carry matching constructor evidence down all
direct recursive fields. Other fields remain opaque. This theorem does
not check the resource use of arbitrary LF proof terms.

### Recursive inputs from earlier answers

In [Ackermann's function](examples/ackermann.no), the second premise of
`asS` uses the result `k` of the first. There is no field for `k` in
the parent. The [recursive checker](formal/AnswerInduction.lean)
strengthens the induction hypothesis to require a complete constructor
tree as the answer. This justifies using `k` in the next request.

```sh
d=$(mktemp -d)
p=examples/ackermann.no
target/release/no --schedule ack "$p" > "$d/plan"
target/release/no-check --verify-schedule ack "$d/plan" "$p"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --recursive
```

This route through `--recursive` uses one free, unindexed sort for
every input and the result, in an empty world. Each constructor may
take any number of direct fields of that sort. For a well-shaped
constructor pattern, [substitution](formal/ConstructorForm.lean)
yields a complete tree exactly when every variable in it supplies a
complete tree. Reading the pattern of an actual returned answer gives
this property for each new variable. Building a later request uses the
same law in the other direction. Earlier bindings stay fixed.

Coverage and descent are independent. Dropping `az` breaks input
coverage. Requiring the first answer to match `s k` misses the zero
case of output inversion. Both changes preserve termination. The
[schedule tests](tests/schedule.py) also construct a new binary tree
from an earlier answer and a retained input, and reject a partially
applied constructor in the same position.

Both routes through `--recursive` prove existence of a projected
derivation for every canonical input. This says nothing about uniqueness
or the time needed by a particular search strategy.

### Ground replay with several inputs

For a free constructor sort, append one canonical tree per input to
`--recursive` to produce an LF certificate. Here the two arguments are
2 and 1. The answer is 5.

```sh
d=$(mktemp -d)
p=examples/ackermann.no
target/release/no --schedule ack "$p" > "$d/plan"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --recursive \
  '(s (s z))' '(s z)' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$p" > "$d/graph"
target/release/no-check --verify-schedule ack "$d/plan" --evidence "$d/graph" "$p"
```

In `asS`, the first call returns `k`. The proof supplies this value twice,
as a hidden argument of `asS` and as the second input of its next call.
The [producer](formal/FoldReplay.lean) matches the returned tree before
starting the next premise. The same substitution supplies the visible
and hidden parameters when it fills the original clause telescope.
Each proof occupies its own premise level, even when two calls have
identical results. A mutual call may permute the measured coordinates
or change the number of inputs.

[FoldGround.lean](formal/FoldGround.lean) proves that a checked schedule
in this fragment has a ground proof for every member and every correctly
sized list of typed input trees. It obtains the types of all parameters
from those trees and the earlier answers. `Fold.certified` in
[FoldReplay.lean](formal/FoldReplay.lean) gives the scheduled derivation
for the exact proof and answer printed by a successful run. The Rust
checker binds the plan and proof to the source and its query.

The compact format suffices when the frozen declarations share one
unindexed object sort and every constructor field is a visible,
unrestricted subtree. Even if all inputs and outputs are trees,
`leaf : bit -> tree` needs the declaration table below to check its bit.
A hidden recursive field also needs the table. The schedule marks it
with `implicit` on its `field` line and the certificate uses braces even
at grade `many`. Both replay paths use empty worlds.

The command accepts up to 16 inputs with the same canonical spelling
and per-tree limits as [rule-tree replay](#replaying-a-computed-fold).
Pending calls have depth at most 256 and at most 2,048 telescope slots
along one path. Each charged object has syntax height at most 256.
A shared budget of 262,144 units pays for expanded requests, answers
and proof arguments. On exhaustion the command reports which limit
was reached, the amount needed for the next operation and the amount
left. It prints no certificate. Increasing the call, slot and expansion
allowances of a [successful run](formal/FoldLimits.lean) preserves
the proof and answer and leaves the extra expansion units unused.

### Ground replay with dependent inputs

In [paired parity](examples/paired-parity.no), the first path step
and clock tick switch from `left` to `right`. The pause then returns
`bob`. Pass the hidden length as a separate input in declaration order.
Within each constructor application, put braces around its hidden
fields. The source has two queries, so isolate the intended one before
checking the certificate.

```sh
d=$(mktemp -d)
p=examples/paired-parity.no
sed '/^%query/,$d' "$p" > "$d/one.no"
echo '%query left (more (more zero)) (step (step stop)) (tick (pause idle)) bob' >> "$d/one.no"
target/release/no --schedule left "$d/one.no" > "$d/plan"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --recursive \
  '(more (more zero))' '(step {(more zero)} (step {zero} stop))' \
  '(tick (pause idle))' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$d/one.no" > "$d/graph"
target/release/no-check --verify-schedule left "$d/plan" --evidence "$d/graph" "$d/one.no"
```

The optional `signature` section after `symbols` records sorts,
constructors, relations and rules. Each `bind` line gives the level,
grade, visibility and domain of a parameter. Levels count premise slots
too. A binder's domain can refer to earlier levels, and a result can
refer to all its parameters. Rust follows the frozen declarations
through the entire first-order signature, including sorts used only
for erased indices. Leaving `length` open prevents ground replay of
this example. The ordinary coverage and termination checks remain
available without the table.

[DependentPattern.lean](formal/DependentPattern.lean) proves that
substitution in a checked pattern succeeds exactly when each occurring
variable has its instantiated type. The checker recovers the child
of `step` at the shorter length and checks the next call at that
length, even when the callee takes the clock first.
[MixedGround.lean](formal/MixedGround.lean) proves existence of typed
ground evidence for every legal input row of each checked member.
[MixedReplay.lean](formal/MixedReplay.lean) ties the printed inputs,
answer and proof to the scheduled derivation.

[MixedUsage.lean](formal/MixedUsage.lean) derives resource use at each
printed application from its declaration. Clause parameters have grade
`0`, premise proofs have grade `many`, and constructor fields retain
their own grades independently of the braces. Replacing any one argument
flow while keeping its siblings fixed has exactly the effect of the
declared grade. For a linear read, grade `0` leaves the budget untouched,
grade `1` consumes the slot and grade `many` rejects the capture.

The proof, the answer on its own and the annotated query each preserve
every ambient budget. These are closed terms in the checked projection.
The result does not establish resource transport across open worlds.
Rust independently binds the plan to the source and checks the LF proof.

### Live objects under repeated assumptions

In [linear-mirror.no](examples/linear-mirror.no), `leaf` has a linear
payload, `tag` has an erased label and a linear payload, and `shared`
requires a reusable argument. Reversing the children exchanges their
uses of two distinct linear assumptions. A second live read of the same
assumption fails. Repeating it as an erased label costs nothing.

A single-member schedule can retain its typed signature in a nonempty
world of first-order blocks. Fields can have indexed sorts, and all
the relevant declarations must be frozen. This includes a sort
that occurs only in a block. To see a grade change on the ordinary CLI,
run the following after building both binaries.

```sh
d=$(mktemp -d)
p=examples/linear-mirror.no
sed 's/^leaf : coin ⊸/leaf : coin ->/' "$p" > "$d/reusable.no"
target/release/no --schedule mirror "$p" > "$d/one"
target/release/no --schedule mirror "$d/reusable.no" > "$d/many"
target/release/no-check --verify-schedule mirror "$d/one" "$p"
diff -U 1 "$d/one" "$d/many" || test "$?" -eq 1
# This comparison must fail.
! target/release/no-check --verify-schedule mirror "$d/one" "$d/reusable.no"
```

Only the `leaf` binder changes from `1 visible` to `many visible`.
Earlier plans without the table fail this comparison too. If a block
sort remains unfrozen, the smaller projection is still available.
Two sources with different nonrecursive payload grades can then have
identical bytes. Verification of that projection gives no live-use
claim.

[ScheduleWorld.lean](formal/ScheduleWorld.lean) checks the table against
the frozen graph and the block fields observed in the kernel. It admits
whole blocks repeatedly, retaining the grade and position of each
occurrence. [ScheduleBalance.lean](formal/ScheduleBalance.lean) compares
the demand on each clause level on two sides. One side adds the input and
all recursive results. The other adds the final result and all recursive
inputs. Equal demands for recursive calls cancel, so balance survives
substitution and recursion.

[ScheduleUsage.lean](formal/ScheduleUsage.lean) connects this calculation
to the live LF levels. An erased field contributes zero, a linear field
one copy and a reusable field two copies. Two copies already fail for
any captured linear slot. The law compares the input and answer as
standalone live objects. For an existing single-input execution at the
checked types, both fail or leave precisely the same residual levels,
even if some were spent initially. The [full differential
law](tests/bench/schedule.rs) exercises all three grades and rejects
typed rules that lose or duplicate a sibling's payload. Balance assumes
an existing execution. The [coverage check](#covering-local-payloads)
below adds a sufficient condition for existence.

### Inferring a block parameter from its fields

[Typed mirror](examples/typed-mirror.no) stores a typing derivation in
each leaf. Its first-order signature uses the same binding pattern as the
linear STLC example.

```no
%block bind : some {A : tp} block {0 x : tm} {1 h : of x A}
%block shared : some {A : tp} block {0 x : tm} {h : of x (arr A A)}
```

Each occurrence introduces two fields. The erased parameter `A` comes
from the typing hypothesis. A shared block admits `arr base base` but
rejects `arr base (arr base base)`. A type from an older block is legal.
A type introduced in the current block or later cannot justify that
occurrence. With two `bind` blocks the typing proofs have separate
linear slots even if both instantiate `A` to `base`.

[ScheduleBlock.lean](formal/ScheduleBlock.lean) matches the complete row
of field domains using [the schedule matcher](formal/ScheduleFit.lean).
Every parameter must occur in that row. `specialize_iff` checks its type
in the preceding context, assigns the actual local field addresses, and
reconstructs the telescope with [the same instantiation
operation](formal/OpenBlocks.lean) used for preservation. `instance_at`
recovers a complete block around any admitted field. Its parameters are
unique for the selected schema and start. Other segmentations may exist.
`older` rules out references to a later field through either route.
`fixed_iff` recovers the original slice comparison for parameter-free
atomic blocks.

The [full comparison](tests/bench/schedule.rs) retains the actual graph
address and grade of every block domain, including the parameter prefix.
The signature in `no --schedule mirror examples/typed-mirror.no` records
two erased arguments of `leaf` before its live field. Replacing
`of x a ⊸ tree` by `of x a -> tree` changes that third grade and
invalidates the prior plan. Higher-order rules continue to use their
existing projection.

### Covering local payloads

[Linear mirror](examples/linear-mirror.no) splits a tree into its
constructor cases. A local coin can fill a leaf without adding a new case
for trees. A local tree is different. The variable itself is a typed input
and none of the constructor patterns match it. Even a local assumption
that only adds a new **result** can invalidate a return inversion.

[AmbientSlots.lean](formal/AmbientSlots.lean) gives every local slot a
distinct temporary constant of its own type. Its address is beyond every
source symbol, including relations and proof names. `close_typed` and
`recovered` transport typed objects in both directions. Reopening restores
the original lexical addresses and argument visibility. These internal
symbols never appear in the exported schedule or in a certificate.

[AmbientCoverage.lean](formal/AmbientCoverage.lean) checks the unchanged
clause patterns and constructor splits against this larger signature.
The original scopes and symbols must remain valid, and every recursive
request must satisfy typed re-entry. The well-founded schedule supplies a
derivation, which `reopen_derivation` turns into an open execution.

[AmbientWorld.lean](formal/AmbientWorld.lean) gives one sufficient check
for all repetitions. Each field's sort must have a rigid head outside
the input and output splits. Specializing the block parameters preserves
that condition. For a source-linked, balanced unary schedule passing this
check, `complete` gives a typed answer and an execution for every typed
input in every admitted context. Whenever the input is live, the answer
leaves exactly the same levels available. This applies to both mirror
examples.

The default `--schedule PLAN` command checks this condition and live
balance for a typed unary plan with a nonempty world. Check the same
bytes against the source to establish which declarations they describe.

```sh
d=$(mktemp -d)
for example in linear-mirror typed-mirror; do
  p=examples/$example.no
  target/release/no --schedule mirror "$p" > "$d/plan"
  formal/.lake/build/bin/no-lean --schedule "$d/plan"
  target/release/no-check --verify-schedule mirror "$d/plan" "$p"
done
```

The Lean verdict says `coverage and live balance for admitted blocks,
source unchecked`. Two plans with different field grades may both have
this property. Only the matching one passes source verification. A
source with an outstanding synthesis request also needs `--evidence`
as in the [continuation example](#linking-a-supplied-open-execution).
This check neither runs an open query nor selects a proof.

Removing the leaf rule leaves the resource equations and termination
intact but loses coverage. Adding an overlapping leaf rule can instead
give two distinct answers. The theorem requires no chosen derivation
and promises no unique answer. It does not run a search or change
the empty-world restriction on `--recursive`.

### Linking a supplied open execution

[Linked continuation](examples/linked-continuation.no) asks for a
function whose last argument `k` has type

```no
tag (wrap c) (mark c) -> valid (wrap c) -o valid (wrap c)
```

Both `mark c` and `other c` have the right type for the linear
argument. You can check both against the same source and schedule.

```sh
d=$(mktemp -d)
p=examples/linked-continuation.no
target/release/no --schedule tag "$p" > "$d/plan"
formal/.lake/build/bin/no-lean --schedule "$d/plan"
for v in mark other; do
  echo "take = c k => k (make {c}) ($v c)" > "$d/proof"
  target/release/no-check --compile-proof "$d/proof" "$p" > "$d/$v.dag"
  target/release/no-check --verify-schedule tag "$d/plan" --evidence "$d/$v.dag" "$p"
done
```

Only the first supplies the answer mentioned by `make`. The [full
comparison](tests/bench/schedule.rs) checks this additional property
on the actual binding graph. [OpenExecution.lean](formal/OpenExecution.lean)
recovers the typed arguments of each supplied rule, following every
recursive premise at its original position. [ScheduleCursor.lean](formal/ScheduleCursor.lean)
checks the surrounding products and lambdas. The binder for `k`
shifts all earlier indices by one. Its two application edges must point
to the supplied proof and the particular answer indexed by that proof.

[OpenContinuation.lean](formal/OpenContinuation.lean) proves the link
for a single explicit binding of this shape under an admitted sequence
of blocks. The live input and answer consume all initially available
linear fields and agree on every partially spent budget. Rust still
checks the whole LF binding and the canonical graph. This is a check on
a supplied derivation. A later eligible clause is allowed, and the result
does not imply first-match search or coverage of open inputs.

### Replaying the first open answer

A proof can have the right answer while using a later clause.
[AmbientOrder.lean](formal/AmbientOrder.lean) runs the ordinary bounded
interpreter on the input with temporary constants for the local slots.
On success, `chosen` reopens its exact rule tree. Every recursive call
still uses the first matching clause. Any match for an earlier clause
would close to a match for that same clause in the run.

To check both judgments, use the plan and graph from the
[continuation example](#linking-a-supplied-open-execution) above.

```sh
target/release/no-check --verify-schedule tag "$d/plan" --evidence "$d/mark.dag" "$p"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --ordered "$d/mark.dag"
```

The first command verifies the LF binding and checks the plan against
the source. The graph alone can omit unused rules. The second command
checks ordered evidence **relative to the supplied plan**. It accepts
a single explicit continuation binding of the form above, for a
one-input schedule that passes the uniform open coverage check.

[OrderedContinuation.lean](formal/OrderedContinuation.lean) recovers
the input from the graph and runs the plan on that input. `ordered_ok`
ties the comparison to both argument positions of `k`. The answer and
the entire rule tree, including implicit arguments, must agree. The
`other` graph fails the continuation link. Adding a second copy of
`make` named `also` gives two valid linked proofs for `mark c`. Only
the earlier rule passes the ordered check. Swapping their declarations
swaps which proof passes, as exercised by the [CLI tests](tests/schedule.py).

The [full comparison](tests/bench/schedule.rs) also projects the checked
goal before a proof exists, then asks Rust to compile and replay the
generated assignment. In [typed mirror](examples/typed-mirror.no) with
two copies of the leaf rule, substituting the second rule under one child
of `mirNode` leaves the answer unchanged. The ordered check requires
the first rule at both children.

[Ambient.outcome](formal/AmbientBudget.lean) distinguishes the
two possible outcomes for the same checked inputs. Either the bounded
run returns a typed ordered proof and answer with the original live
residuals, or it reports the resource, amount left and greater cost
that blocked a step. [MixedRun.lean](formal/MixedRun.lean) proves this
operational bound once for signatures that name and emit every typed
object. The original closed program and the extension by local slots
both meet that requirement. Once the plan and continuation are linked,
`linked_outcome` shows that `--ordered` either completes the comparison
or reports that shortfall. Exhaustion never licenses a later proof.

For example, start with `leaf a` for a linear coin `a` and append
`leaf bill` on the right with `node` eighty times. The bounded run
exhausts its expansion allowance. The LF checker can still verify a
supplied mirror proof. Expanding a proof during execution and checking
an LF graph have separate costs and limits.

### Indexed answers as inputs

In [lamp echo](examples/lamp-echo.no), `echoStep` calls `pulse x p y`
and then `pulse y p t`. The callee takes the lamp before the path. Both
calls descend to the same shorter path `p`. The first call returns a
lamp at that path's depth, exactly the type required by the second.
In the example the red lamp becomes blue, then green.

```sh
d=$(mktemp -d)
p=examples/lamp-echo.no
target/release/no --schedule echo "$p" > "$d/plan"
formal/.lake/build/bin/no-lean --schedule "$d/plan" --recursive
formal/.lake/build/bin/no-lean --schedule "$d/plan" --recursive \
  '(s (s z))' '(step {(s z)} (step {z} stop))' \
  '(cover {(s z)} (cover {z} red))' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$p" > "$d/graph"
target/release/no-check --verify-schedule echo "$d/plan" --evidence "$d/graph" "$p"
```

The [induction](formal/Inheritance.lean) preserves each binding's type
under every substitution agreeing on the observations so far. Extending
the substitution keeps the earlier request and its matched result fixed.
The [clause checker](formal/MixedClause.lean) instantiates the next
callee's telescope with the new request. Changing the hidden depth alone
can therefore preserve termination while invalidating replay.

This route still requires empty worlds, coverage of every input and
return case, and structural descent at every call. Several answers may
satisfy a relation. The [matcher](formal/ScheduleFit.lean) chooses the
first clause whose input row admits a substitution. It checks repeated
variables for agreement and leaves future levels unassigned. Matching
an answer extends just the observed levels.

After the typed schedule and canonical input row pass their checks,
[`Data.outcome`](formal/MixedReplay.lean) gives two possibilities for the
actual producer. It returns an LF certificate following declaration
order at every premise, or a checked resource shortfall. Exhausting an
earlier matching clause never triggers a cheaper later one. The
[operational proof](formal/MixedRun.lean) follows the interpreter's
left-to-right calls and justifies the parameter values printed on
return. The general coverage theorem still permits other derivations.

#### Checking the frozen declarations

Changing the second pulse to use the original lamp still gives a typed,
terminating schedule. It changes which rule the source declares. The
[full differential law](tests/bench/schedule.rs) asks the Rust kernel for
the whole frozen group before schedule export. It visits every opaque
declaration in order, including the rules absent from the example proof.
The resulting `NO-LF-1` declaration rows and the checked entry point and
descent positions supply an independent reference for the schedule.

[ScheduleSource.lean](formal/ScheduleSource.lean) checks each relation,
sort, constructor and rule against that reference. The link follows the
actual product and application edges, converting each parameter level
to a de Bruijn index at its use. Thus an intervening premise still takes
a slot. `Source.first` locates the chosen clause in the source order.
`Source.certified` ties the printed certificate to the same declarations.

[ScheduleReplay.lean](formal/ScheduleReplay.lean) follows the actual
claim and proof roots of the graph compiled by Rust. The graph uses its
own addresses. At each recursive premise, `ordered_calls` retains the
selected rule's position in its family and in the full declaration list.
It checks the complete telescope at both addresses. `linked` connects
the resulting execution to the printed certificate and the original
query annotation supplied by the Rust checker.

[ScheduleDescent.lean](formal/ScheduleDescent.lean) checks the columns
that the [termination checker](src/core/modes.rs) actually compares.
The full test observes each premise's ordinal, position in the telescope,
and path to the smaller argument. Only the equal prefix and first strict
coordinate are visited. A callee can put those arguments in different
positions. `Compared.instantiated` proves that the earlier arguments stay
equal and the same path reaches a proper child after substitution.
`linked` carries these comparisons through the ordered execution and
identifies the lexical level in both declaration graphs. Any valid path
to that level suffices.

Removing a base clause can leave every comparison unchanged and destroy
coverage. When rules overlap, strict descent by itself says nothing about
which matching rule the interpreter uses.

Swapping `pulseRed` and `pulseGreen` leaves the example's proof graph
byte-for-byte unchanged because it uses neither rule. The full declaration
prefix still detects a stale schedule. Conversely, two eligible rules may
give the same answer. Both proofs can pass LF replay, but the ordered
check accepts only the proof using the first eligible rule.

This comparison covers first-order schedules with empty worlds and
ordinary opaque declarations. It trusts Rust elaboration, freezing,
visibility of the exported constants, and extraction of the graph and
descent metadata. The command-line source check remains
`no-check --verify-schedule`.

### Re-entering the schedule after substitution

The STLC examples inherit `e1`, `d1`, `e2` and `d2` directly.
The third request uses two computed fields. Its evaluation proof `e3`
has source index `F V`. Its typing proof is the application `db v dv`.

[EvalScope.lean](formal/EvalScope.lean) recovers the roles of the
evaluation constructors from their argument positions, result indices
and graded recursive fields. The first premise of the application rule
identifies the lambda constructor. The checker compares the parent
and all three requests using one assignment of the clause's lexical
levels. Renaming every symbol preserves the match. Rewiring the function,
argument or evaluation proof can invalidate it. For a canonical application,
theorem `transport` computes the substitution under the lambda binder.
It keeps the same proof `e3` at the resulting source index.

[ScopedPremise.lean](formal/ScopedPremise.lean) checks both axes against
one role assignment and follows the selected continuation with the two
answers from the typed STLC interpreter. Given a canonical closed parent
evaluation and typing, theorem `scheduled` establishes that the normalized
third row meets the schedule's full input condition. The linear case
also requires the parent's live resource check.

`no-lean --schedule PLAN` labels these two conclusions as conditional.
A plan records the clauses and their indices. It does not supply the
canonical parent judgments or a live resource check. The third request
is not inherited. The [constructor-tree rule](#recursive-inputs-from-earlier-answers)
requires a single free sort and cannot justify these indexed inputs.
Consequently `--recursive` declines both STLC examples.

## Normalized schedules for closed STLC

Use `--normalized` to check the complete preservation relation under the
canonical STLC interpretation. Both inputs to the theorem are derivations,
one of evaluation and one of typing. No proof that all programs evaluate
is required.

```sh
d=$(mktemp -d)
for name in stlc linear-stlc; do
  target/release/no --schedule pres "examples/$name.no" > "$d/plan"
  formal/.lake/build/bin/no-lean --schedule "$d/plan" --normalized
done
```

[Normalized.lean](formal/Normalized.lean) compares the full argument
lists for the literal, lambda and application rules, including every
recursive result and the final answer. For example, a forged lambda
clause that returns `ofLam f` in place of `ofLam d` still has the expected
outer constructor and type indices. It passes local coverage but fails
this comparison. Each rule must match under one assignment of its slots.
The match depends on the structure of the declarations and survives
renaming.

Theorem `certified` gives a projected derivation of the exact answer of
the typed interpreter for every canonical closed input. One finite table
holds the quoted terms across the entire derivation, including nested
substitutions. At a computed premise, [transport](formal/Transport.lean)
preserves the descent argument and all columns used by the result type.
In the linear interpretation the parent typing must pass its live usage
check. The final typing passes the same check at its declared grade.

This is an existence theorem. Overlapping clauses can supply other
answers. The normalized interpretation uses the substitution laws of the
canonical STLC model. The source link still depends on regenerating the
LF projection.

## Preservation under a repeated block

Use the existing `bind` block as the world for all three judgments.
The standalone `%covers` directive checks empty worlds only, so omit it
from these variants and check the complete normalized schedule instead.

```sh
d=$(mktemp -d)
for name in stlc linear-stlc; do
  sed -e 's/%worlds () (eval/%worlds (bind) (eval/' -e '/^%covers /d' \
    "examples/$name.no" > "$d/input.no"
  target/release/no --schedule pres "$d/input.no" > "$d/plan"
  formal/.lake/build/bin/no-lean --schedule "$d/plan" --normalized
done
```

The projection checks that the relation and every input and output
family share the same nonempty set of blocks. The order in a declaration
does not matter. Each `world` row starts a separate telescope. Its erased
type parameters belong to the prefix. Each occurrence adds an erased
object followed by evidence for its type.

The same check accepts mixtures. For example, in `linear-stlc.no`, add
a reusable alternative next to `bind`, remove `%covers` and replace both
world declarations. Keep the declaration for `of` before its constructors
and the second declaration after the preservation clauses.

```no
%block shared : some {B : tp} block {0 v : tm} {d : of v B}
%worlds (bind | shared) (of _ _)
%worlds (shared | bind) (eval _ _) (pres _ _ _)
```

To restrict reusable evidence, replace `shared` by a more specific
alternative. For example, this block permits functions whose argument
and result have the same type.

```no
%block shared : some {B : tp} block {0 v : tm} {d : of v (arr B B)}
```

[OpenBlocks.lean](formal/OpenBlocks.lean) checks each telescope against
the recovered constructors. Type patterns may use any nesting of the
base type, arrows and erased parameters. A closed pattern such as
`of v base` needs no `some` prefix. Every declared parameter must occur.
A hypothesis fits precisely when its grade matches and a substitution
of object types instantiates the entire pattern. Repeated parameters
must receive the same type at every occurrence. The proof recovers
the parameter values and instantiates the actual fields in order.

The world checker scans the projected fields in de Bruijn order.
With one grade and one destination mark per ambient type, the scan
succeeds exactly when complete blocks cover all fields and the lookup
table contains every local object and typing reference. The [segmentation proof](formal/Worlds.lean)
locates a matching block around each field. Table order and duplicate
entries do not matter.

The generic `bind` block still matters. Even a pair of alternatives
covering `base` and every `arr A B` cannot match the fresh type variable
introduced by `ofLam`. An open schedule requires a generic alternative
at the constructor's grade. [The extension theorem](formal/Normalized.lean)
then permits the binder at any object type.

The projected evaluation constructors alone cannot evaluate a bare
variable. [Joint inversion](formal/HoasTyping.lean) excludes a local
typing at an evaluated head or its immediate subcalls unless a block
also supplies [local evaluation](#evaluating-a-local-variable).
A lambda body can still capture ambient hypotheses.

The [normalized theorem](formal/Normalized.lean) takes a canonical
evaluation, its input typing and a successful resource check of that
typing. Its proof uses [the mixed budget](formal/HoasBudget.lean).
An ambient hypothesis of grade `w` occupies a lexical level and can be
used any number of times. Only grade `1` contributes a bit to the
available budget. In the linear signature the argument receives the
function's exact residual. In the ordinary signature the premises
themselves must be reusable, so a closure cannot capture linear evidence.

In both signatures the substituted typing and the final result leave
exactly the levels left by the parent. Each linear level remains if and
only if it was initially available and the input term never used it.
For example, under an outer linear `y` and an inner reusable `f`, the
[closure](tests/schedule.py) `x => app f (app f x)` uses the evidence
for `f` twice and leaves the evidence for `y` available. Giving `f`
grade `1` makes that typing fail.

An empty world still requires an empty context.

### Evaluating a local variable

An ordinary variable block supplies typing alone. To also make the
variable a value, give it a reusable evaluation and a reusable proof
that this evaluation preserves the very same typing. In
[`linear-stlc.no`](examples/linear-stlc.no), remove both `%worlds`
declarations and `%covers`. Insert the following before `%terminates`.

```no
%block value : some {A : tp} block
  {0 x : tm} {1 d : of x A} {e : eval x x} {h : pres e d d}
%worlds (bind | value) (of _ _) (eval _ _) (pres _ _ _)
```

The new block can refer to `pres` because it follows the declaration
of that family. The checked symbol table resolves this reference by
the family in the schedule header. Renaming both occurrences together
preserves the link. The ordinary `bind` remains necessary for `ofLam`,
which introduces only an object and its typing proof.

Consider `app id x`. Its second evaluation premise uses `e`. After
substituting into the body of `id`, the third premise again uses `e`.
In each request `h` returns `d`. These two references to `d` are in
types. The resulting live typing consumes the one linear slot for `d`
exactly once. The [source checks](tests/schedule.py) use the evidence
twice and verify that a second live use of `d` fails at grade `1`.

[`EvalAt.Licensed`](formal/Stlc.lean) requires permission at every local
leaf, including leaves reached only after substitution. Each such leaf
requires an entire matching block at its own index.
[`Installed`](formal/Normalized.lean) records the actual instantiated
telescope, including the target and both typing references. The level calculation projects each block onto its object
and typing fields. The two local rule fields are reusable and need no
linear bits. A bare hypothesis reads its own grade even in the ordinary
signature, where the premises of an application must be reusable.

The same rule can relate two different variables. Both typing fields
must then be reusable. Replace the `value` block and the world above by

```no
%block step : some {A : tp} block
  {0 x : tm} {dx : of x A} {0 y : tm} {dy : of y A}
  {e : eval x y} {h : pres e dx dy}
%worlds (bind | step) (of _ _) (eval _ _) (pres _ _ _)
```

[The lexical read law](formal/HoasSubstitution.lean) is exact. Given a
successful read of `dx`, a read of `dy` leaves the same live levels if
and only if the addresses coincide or both hypotheses have grade `w`.
With two distinct linear slots available, each read removes a different
level. With only one linear slot, just one read changes the budget.

At `A = arr base base`, consider `(λz. λb. f (z b)) x`. The second
request uses `e` and `h` to return `dy`. The third request types the
result `λb. f (y b)` after substituting `y` and `dy` in the body.
[The checked example](formal/Normalized.lean) consumes the same linear
`f` before and after evaluation and leaves another linear slot live.
This derivation needs no evaluation of `y`. In contrast, applying
identity to `x` would demand a further evaluation of `y`, which the
block does not supply.

The [world checker](formal/OpenBlocks.lean) takes one destination per
variable in de Bruijn order. The mark `none` grants no evaluation.
A self-evaluation points to its own slot. A `step` occupies two
consecutive slots, represented at the innermost end by
`[none, some 0]` for `y` and `x`. A single segmentation validates all
these choices. No position can double as the target of one block and
the source of another. Extending the context under a lambda shifts
both endpoints and grants no evaluation to the fresh binder.

The theorem requires a licensed canonical evaluation and a successful
input resource check. Determinism holds for a fixed destination map.
Arbitrary result expressions, missing preservation fields and recursive
local rules remain outside this interpretation.

### Checking a concrete preservation context

The normalized verdict concerns the plan. An LF function can still bind
a reusable typing where the plan grants a linear one, or insert a second
evaluation with the same type. Both changes can preserve ordinary LF
typing. The [full comparison](tests/bench/schedule.rs) checks whether the
function's own binding graph supplies the context assumed by preservation.

For `app id x`, the named fields are `x, d, e, h` before the linear
continuation. In the type of `h`, the source and target must both be
`x`, the evaluation must be the immediately preceding `e`, and both
typing references must be `d`. The [cursor](formal/ContextCursor.lean)
checks the product and lambda at each position, including the binder
grade and visibility. It follows the application of the continuation
under those binders. With two such blocks, changing the second
preservation field to refer back to the first evaluation and typing
still checks in LF. The cursor rejects this change even though the
binder count and every grade stay the same.
[ContextGoal.lean](formal/ContextGoal.lean) checks
every block against a single substitution of the erased parameters.

The [projection](formal/ContextRows.lean) removes each reusable pair of
local evaluation and preservation fields. The typing and its erased
object stay together. Their lexical addresses can change, but a linear
read keeps its position in the availability bits. The directed example
above recovers `[none, some 0, none]` for `y, x, f` in that order.

Theorem `Contextual.preserved` discharges the world premise of
normalized preservation. It still takes canonical evaluation and
typing evidence, permission at each evaluated local leaf and a successful
resource check of the input. It does not reconstruct these judgments
from arbitrary LF terms. The LF checker verifies the source, the full
continuation type and its body independently.

### Matching the live typing derivation

A continuation can receive two different proofs of exactly the same
typing judgment. In ordinary STLC, consider the function
`λz. (λf. x) (λu. u)` under `x : base`. The ignored argument can have
type `base → base` or `(base → base) → (base → base)`. Either choice
gives the whole function type `base → base`. Both proofs also have the
same erasure. But `presLam` returns the particular typing supplied as
its input. Theorem [same_erasure](formal/ContextEvidence.lean) exhibits
this distinction in the canonical model.

The [full comparison](tests/bench/schedule.rs) compiles both proofs at
the same LF goal. The stronger check follows the sixth argument of
`pres` in the type of `k` to the live argument in `k proof answer`.
It checks the result subject and type under each intervening arrow, then
checks the complete derivation under the additional binder for `k`.
Only the original derivation passes.

[ContextSyntax.lean](formal/ContextSyntax.lean) retains hidden arguments,
keeps the actual graph addresses of global references and visits each
use of a shared term at its own depth. The comparison supports variables,
numerals, LF abstractions, applications and references to declarations.
It uses syntactic equality after weakening, so a distinct alias for the
same definition can also fail. This extra check validates the connection
between the two positions in a supplied graph. Canonical preservation
and ordinary LF verification keep their separate premises.

### Comparing a continuation after conversion

A definition can change the syntax of a proof without changing what
it computes. For example, consider these two functions in the linear
signature.

```no
through : 0 x : tm, 0 a : tp. of x a -o of x a = x a t => t
reuse : 0 x : tm, 0 a : tp. of x a -> of x a = x a t => t
```

For a linear hypothesis `d : of x base`, the live argument
`through x base d` reduces to `d`. The exact syntax check distinguishes
them. The [conversion check](formal/ContextConversion.lean) accepts
them by unfolding `through` and applying its three arguments.
The expression `reuse x base d` would reduce to the same result, but
the LF checker rejects the unrestricted use of `d` in the original
application. Conversion alone says nothing about that usage.

The full comparison runs the [kernel evaluator](src/core/nbe.rs) on
the actual binding and independently compares the graph terms in Lean.
For each of the three typing domains and the final live operand,
`Contextual.converted` supplies two [forward reductions](formal/Positivity.lean)
to a common term. Both operands must be in scope before reduction.
[ContextReduction.lean](formal/ContextReduction.lean) opens only closed
definitions with earlier references in that graph. It substitutes under
lambdas and retains the complete arguments to every rigid head, so the
two hidden choices above still disagree.

This sufficient check can decline when the step or expansion bound is
reached, or when equality needs operations outside beta reduction and
definition unfolding, such as eta expansion. It leaves source replay,
resource checks and the public schedule modes unchanged.

## Totality of a typed rule tree

[Totality.lean](formal/Totality.lean) separates a missing branch, a
completed output, and a recursive call whose continuation depends on
the returned evidence. This gives two obligations per rule tree.

* `Ready` excludes missing branches, requires a smaller argument at every
  call and checks the continuation for every typed output that could
  come back.
* `Builds` justifies each completed output. It can assume the claimed
  relation for a returned output when checking the rest of a rule.

Given these obligations for all inputs, `No.Totality.total` proves that
the executable interpreter succeeds and establishes the relation whenever
its depth budget exceeds the input rank. Each sibling call has its own
smaller rank. Depth bounds the call stack, not the total work.

The STLC instance uses the size of the evaluation derivation as its rank.
`Schedule.complete_linear` proves that running this schedule returns a
typing derivation, preservation evidence and exactly the original residual
in every modeled context. The [comparison](tests/stlc.py) executes both
this generic interpreter and the direct preservation function.
`Pres.functional` proves that the relation determines its output
derivation given the two input derivations. Consequently `Schedule.agrees`
identifies the interpreter's output with the direct function at every
sufficient depth, including in open contexts.

## Rule trees from frozen signatures

For structural recursion on a free constructor family, No can extract
an entire rule tree from LF declarations. The [example](examples/tree-fold.no)
maps colors to leaves, drops unary wrappers and swaps the children of
every fork. Run both checks on the same file.

```sh
d=$(mktemp -d)
target/release/no --rule-tree fold examples/tree-fold.no > "$d/fold"
target/release/no-check --verify-rule-tree fold "$d/fold" examples/tree-fold.no
formal/.lake/build/bin/no-lean --rule-tree "$d/fold"
```

The [Rust projection](src/core/rule_tree.rs) requires an empty world,
`%mode R +X -Y`, descent on `X` and frozen families `R : I -> O -> type`,
`I : type` and `O : type`. The two sorts may coincide. Each constructor
takes zero or more unrestricted arguments of its own sort. The plan
records the complete constructor lists, clause names and telescope levels,
including the visibility of erased parameters and the position of every
unrestricted recursive call. In `atFork`, calls at levels 4 and 5 return
values at levels 2 and 3. The result uses them in order 3, 2.

`no-check` checks the source and its imports and compares the regenerated
plan byte for byte. It can confirm a faithful projection even when a
clause is missing. The [Lean checker](formal/RuleTree.lean) reads
`NO-RULE-TREE-1` and derives both obligations from the same declarations.
Every input constructor must have a clause with distinct parameters
for all its fields. Each recursive call takes a direct child and binds
a fresh result. This makes output matching exhaustive for every typed
return value. The clause returns a call result or a constructor applied
to call results.

`No.RuleTree.checked` proves that for **every finite input tree** of
the decoded signature, the interpreter succeeds at depth one greater
than its node count and produces an output with a derivation from the
projected clauses. Overlapping clauses are allowed. The interpreter
chooses the first matching clause and makes no uniqueness claim.
[Tests](tests/rule_tree.py) distinguish a valid plan for a different
source from a faithful plan with uncovered cases or aliased outputs.

### Mutually recursive rule trees

The [parity example](examples/parity.no) makes the input smaller on
every call and switches the relation. Its termination order is

```no
%terminates N (even N _) (odd N _)
```

Both relations have mode `+N -B`, input sort `unary` and output sort
`bit`. The base clauses return `yes` for `even z` and `no` for `odd z`.
At a successor, `even` delegates to `odd` and conversely. The interpreter
computes `even (s (s z)) yes` via `odd (s z) yes` and `even z yes`.

```sh
d=$(mktemp -d)
p=examples/parity.no
target/release/no --rule-tree even "$p" > "$d/group"
target/release/no-check --verify-rule-tree even "$d/group" "$p"
formal/.lake/build/bin/no-lean --rule-tree "$d/group" '(s (s z))' > "$d/proof"
target/release/no-check --verify-proof "$d/proof" "$p"
```

Every member must have an empty world, the same free input and output
sorts, and a frozen signature. The `NO-RULE-TREE-1` header names the
entry relation. Each additional participant gets a `member` line before
the inputs. A `head` names the relation it proves and each `call` names
the relation it requires. The singleton format is unchanged.

[`RuleTree.checked`](formal/RuleTree.lean) covers every combination of
member and input constructor. The recursive request carries the
callee and the selected child. Its rank is the child's node count,
independent of the callee. The same depth bound works for every member.

Removing `oddZ` leaves the specific three-step proof above intact.
The group certificate fails because `odd z` is then uncovered, even
if `even z` has two clauses. Conversely, changing `evenS` to call
`even` on its child yields another total fold. The original signature
rejects that altered projection and the [replay tests](tests/rule_tree.py)
reject its proof even when the final answer is the same.

### Ground applications

[RuleGround.lean](formal/RuleGround.lean) checks what a derivation means
in the canonical, fully applied fragment of the projected signature.
A ground proof applies a named clause to one argument per binder,
including implicit parameters and recursive proofs. This argument list
is the substitution for the whole clause. The input and output patterns
must instantiate to the given trees. Each premise proof must use the
input and output at the two earlier levels named by its binder.

For example, `atFork` on `fork red (wrap blue)` takes four hidden
arguments `red`, `wrap blue`, `left` and `right`, followed by proofs of
`fold red left` and `fold (wrap blue) right`. Applying the same
substitution to the conclusion gives `pair right left`.

`No.RuleTree.adequate` proves both directions. For valid clauses, a
derivation of a given input and output exists exactly when a ground
proof application exists. This equivalence needs no exhaustiveness
assumption. `checked_ground` adds input coverage and gives existence of
a ground proof for the output computed on every finite input in every
member. Each premise must prove the family named by that call.
`Ground.family_unique` recovers the relation from the outer proof
constructor. `Ground.unique` recovers the relation and both objects from
a fixed proof term. Overlapping clauses can still give different proofs
and results on the same input.

The Rust translation still supplies the link from LF to the projected
signature. General LF normalization and conversion, indexed output
inversions such as `ofLam`, and transport through open contexts remain
outside this fragment.

### Replaying a computed fold

Pass a concrete input as the last argument to `no-lean --rule-tree`.
The input uses the exact names from the plan and ordinary LF syntax
with every nonempty application parenthesized. The command emits an
ordinary `%check` certificate with all arguments present. Replay it
against the source containing the intended query.

```sh
d=$(mktemp -d)
target/release/no-check --rule-tree fold examples/tree-fold.no > "$d/plan"
formal/.lake/build/bin/no-lean --rule-tree "$d/plan" '(fork red (wrap blue))' > "$d/proof"
target/release/no-check --verify-proof "$d/proof" examples/tree-fold.no
```

[RuleReplay.lean](formal/RuleReplay.lean) computes a proof alongside
the result. `No.RuleTree.Replay.certified` proves that each emitted
statement has the requested input, the same output as the total
interpreter, and a ground proof with exactly the printed argument
spine. The example returns `pair right left`. The LF checker resolves
the names, elaborates the printed proof and checks the original query
independently. As with any supplied proof, replay proves one answer.
A changed query or unavailable name can invalidate it.

Family selection respects direct imports and `%open`. An exported plan
includes the entire frozen family, even when a clause was supplied by a
transitive dependency. Naming that clause in a certificate requires its
module to be directly imported by the replay source.

The concrete command accepts canonical inputs up to 128 constructors
and 65,536 bytes. A separate work budget charges for all recursive
calls and expanded trees, including duplicated outputs. Running out of
budget produces no certificate and says nothing about totality.

### Matching a schedule to a ground proof

For the free constructor fragment, Lean can check the recursive
schedule and rule tree together. Supply the input to emit a proof, or
omit it to check only the two projections.

```sh
d=$(mktemp -d)
p=examples/parity.no
target/release/no --schedule even "$p" > "$d/schedule"
target/release/no --rule-tree even "$p" > "$d/rules"
target/release/no-check --verify-schedule even "$d/schedule" "$p"
target/release/no-check --verify-rule-tree even "$d/rules" "$p"
formal/.lake/build/bin/no-lean --schedule "$d/schedule" --rule-tree "$d/rules" \
  '(s (s z))' > "$d/proof"
target/release/no-check --compile-proof "$d/proof" "$p" > "$d/graph"
target/release/no-check --verify-proof "$d/graph" "$p"
```

In `evenS`, the first two arguments are hidden. For this input they are
`s z` and `yes`. The third argument must prove `odd (s z) yes`. Redirecting
the call to `even` can preserve the final bit while changing that premise.
The combined check compares the entry point, families, constructor
arities and grades, and every clause's name, telescope, head and return.

[ScheduleGround.lean](formal/ScheduleGround.lean) proves that for any
typed input and output trees, a derivation of their scheduled patterns
exists exactly when there is a ground proof of those trees in the
specified family. Reading the argument spine recovers the substitution
at every parameter level. For any finite tree of the input signature,
the checked constructor declarations establish canonical evidence at
each child. Recursive coverage then supplies a ground answer. A sort
with only a unary constructor has no finite tree, so this result does
not imply that every sort is inhabited. When clauses overlap, the proof
emitted by the existing fold has a schedule derivation for its own answer.

Both projections use the same single input and single output interface,
including in a mutual group. The Lean result is about the parsed plans
and proof term. Rust checks the source declarations against both
projections and independently elaborates and verifies the LF graph.

## What a totality checker must verify

The table links to Twelf's reference for each obligation. No currently
checks the mode, regular block, structural descent, freezing and
single-layer input coverage fragments above. The independent checker
also handles output inversion and totality for the recursive fragments
described above.

| Obligation | No requirement | Regression to reject |
| --- | --- | --- |
| [Modes](https://twelf.org/wiki/percent-mode/) | Track which indices and proofs are known at clause entry, what becomes known after each premise and what must be produced. Infer hidden indices from checked dependencies. | Use `db` before the first recursive call produces it. |
| [Blocks](https://twelf.org/wiki/percent-block/) and [worlds](https://twelf.org/wiki/percent-worlds/) | Quantify over contexts generated from typed blocks, including the empty world. Record allowed dependencies, fresh names, substitution and resource transport. | Use an extra assumption of `of X A` that the world never introduces. |
| [Signature stability](https://twelf.org/wiki/percent-freeze/) | Bind every coverage result to the participating families, their constructors, definitions and worlds. Invalidate the result if an import adds a relevant constructor. | Add a new evaluation rule after the proof of preservation. |
| Input coverage | Split on canonical input derivations, including applicable local hypotheses. Check impossibility by justified constructor clashes or contradictory constraints. | Remove the lambda case while retaining a successful literal example. |
| Output coverage | Justify refinements of each call's output using indices and inversion of the closed signature. | Demand a lambda typing when the result can also be a literal. |
| Termination | Check a structural decrease on derivations, including mutually recursive and lexicographic calls. Bound search separately. | Repeat the application call on the original `evApp` proof. |
| [Totality](https://twelf.org/wiki/percent-total/) | Check the complete case tree, calls, output derivations and context transformations independently of search. | Present a finite list of examples or a search timeout as coverage. |
| [Uniqueness](https://twelf.org/wiki/percent-unique/) | State whether outputs, proof terms, or observations must agree. | Infer determinism from the first successful branch. |

## What changes with quantities

Modes and quantities are independent. A known input can be linear
and an output can be erased. Keep the lexical telescope for dependencies
and a separate budget of live assumptions. A metatheorem ranges over
legal instantiations of both. State the required output usage as part
of the theorem.

For the linear example, a context extension contains an erased object
variable `x : tm` and a linear typing assumption `h : of x A`.
Application routes disjoint portions of the live budget into its
subderivations. A pair of alternatives must agree on the residual.
Substitution for the local hypothesis transfers the argument's usage,
scaled by the hypothesis grade. In particular, a reusable binder cannot
duplicate a derivation depending on a live linear input. A theorem about
a closed instance alone never exercises this condition.

A proof appearing solely as a quantity-zero index can be checked in
the erased phase. For a theorem promising computational evidence, recover
the output and check it again at its asserted grade in the requested
context. Do not infer this property from the well-formed type of
`pres E D D'`. [Resource correspondence](formal/Lexical.lean) is
available for explicit core certificates. General world transport and coverage
proofs remain to be developed.

## Trust boundary

Start with a closed canonical LF fragment and a checked certificate
for each totality assertion. Use pattern unification for inference.
Suspend non-pattern equations and distinguish lack of information from
impossibility. [Conversion injectivity](formal/Injectivity.lean) is
proved for the core constructor grammar. A general family, quotient
or arbitrary evaluator needs its own justification for inversion.
In particular, a free occurrence test on unreduced program syntax is
insufficient.

No also has impredicative quantification, arithmetic decisions, data
elimination, first-class refutation and quotients. Extending coverage to
those forms requires explicit canonical-form and inversion results.
Keep a theorem's accepted fragment and dependencies visible. A STARK
for a finite certificate can attest the checker run once its semantics
are connected to the trace. Totality still comes from the correctness
of the checked case tree.
