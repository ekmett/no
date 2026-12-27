# Checked specifications

Run `./formal/check.sh` from the repository root with Lean 4.24.0 and Bash.
It builds the `No` library with warnings fatal and checks each specification's
`#print axioms` reports. [Audit.lean](Audit.lean) also follows the dependencies
of every declaration in the compiled library, including private definitions
and unprinted proofs. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Register each new specification in the `No` roots in [lakefile.toml](lakefile.toml)
and include a `#print axioms` command for its principal result. Reserve
`*Cases.lean` for standalone test programs. Run `lake build` in this directory
to compile the library and the executable checker together.

[Kernel.lean](Kernel.lean) models the [eliminator result sorts](../LF.md#eliminator-result-sorts).
It abstracts over context lookup, substitution, normalization, handler
typing and resource use. It proves the sort boundary for this model.
Proving consistency and correspondence with the executable checker
remains open.

[Eliminators.lean](Eliminators.lean) reconstructs all three
[generated products](../src/core/data.rs) on the mixed de Bruijn syntax
of [Explicit.lean](Explicit.lean). Each constructor must return the
saturated family. Every field either omits that family or applies it
directly to indices free of the family. The check descends under binders
and into erased arguments. The motive ends in `type` and takes only erased
arguments. A dependent branch uses the constructor's result indices.
An induction hypothesis uses its child's indices and inherits its grade.
The original child is then erased. The proof tracks free references
through weakening across later fields and earlier hypotheses.

[EliminatorScope.lean](EliminatorScope.lean) derives closure of the three
products from a closed family kind and the constructor check.
`ArmUse` also checks that each occurrence of the motive receives
the full argument list. This includes every hypothesis shifted
across the remaining fields and earlier hypotheses. Its
[specialization law](Positivity.lean) lifts pointwise reduction
of those applications through the entire method tuple.
For [subject-dependent LF graphs](SubjectCertificate.lean), beta
reduction gives the exact method type at each earlier declaration,
including the original child argument at each hypothesis.

Run
`python3 tests/eliminators.py target/release/no target/release/no-check`
to compare against the declarations in canonical `NO-LF-1` graphs.
The [test reader](EliminatorCases.lean) checks the declarations of
`nat`, `add` and `mul`, identifies other globals by graph position
and drops product visibility. Both Rust entry points check
the graph against the source. The Lean laws start at decoded signatures
with distinct, rigid globals.

[EliminatorStep.lean](EliminatorStep.lean) checks a single saturated
application on a known constructor at its actual result indices. The
handler tuple can refer to the motive but cannot refer to the current
indices or subject. Its type is therefore unchanged on a recursive call.
For open fields the proof equates repeated substitution of weakened
arguments with simultaneous instantiation from the preceding fields.
It identifies each child call's scrutinee type and induction hypothesis
at the child's indices. Applying the projected branch to the fields and
child calls gives exactly the original instantiated conclusion.

[CaseConversion.lean](CaseConversion.lean) permits a different spelling
of the caller's open natural indices. For example, `add k (add 1 5)`
and `add k (mul 2 3)` both reduce to `add k 6`. The method is instantiated
under the caller's telescope, while each induction hypothesis still
uses its own child's indices. `checked_conversion` gives common forward
reducts for the subject types and for the instantiated motive results.
`matchesCase_sound` applies this law under outer lambdas to the ordinary
case, dependent case and induction comparisons in the graph test.

[EliminatorUsage.lean](EliminatorUsage.lean) reorders the field flows and
the selected handler using disjoint linear footprints. The induction
algebra must run with an empty budget. This follows from the original
application even when no child is recursive. A successful step preserves
the exact residual for any starting budget. The comparison includes
well-typed wrong projections, swapped fields and hypotheses, and a child
with a different algebra. It compares the open terms with both Rust
evaluators and asks Lean to check the single step before normalization.

These are equations on the generated products and application flows.
They assume the supplied operands have the required types and flows,
with the ordinary rules for application and additive projection.
Deriving those premises from LF checking, general subject reduction
and refinement of Rust evaluation remain open.

[Positivity.lean](Positivity.lean) proves that forward computation of
an accepted family kind and constructor preserves acceptance, grades
and the positions of recursive fields. The general theorem assumes
declaration order. A transparent body is closed and mentions only
earlier globals.
A previous eliminator has checked constructors whose signatures precede
it. This matters because an induction step may introduce stored child
indices absent from the call. Declaration rank is separate from graph
position. The fresh family and earlier constructors in its block have
no definition bodies.

[DataOrder.lean](DataOrder.lean) discharges this premise for the event
reader's opaque signatures. Each registration records the slots of its
constructors and ordinary case operator, preserves earlier slots and
tracks the global references in constructor types. A new family key
must be fresh for those references. The resulting `Header.history`
supplies `History.ordered` and `History.forward` at any split of the
decoded declaration list.

The proof allows finite sequences of beta reduction, unfolding,
projections, case selection, unpacking, double negation, natural sums
and products, earlier exact-index constructor steps and the installed
quotient equation, including under binders. An independent field
and a direct recursive field cannot reach the same reduct. Two accepted
signatures with a common reduct agree on their recursive positions.
Reverse steps and later substitution of the family for a type parameter
have checked counterexamples. Termination and confluence remain open.
Eta comparison, cut commuting conversions and signed computations
remain outside this relation.

[IndexPositive.lean](IndexPositive.lean) follows the same check through
the indexed type reader. A direct recursive premise can depend on the
new family at its outer head only. Its arguments and the other fields
are independent of that family, including type arguments supplied to
older relations. This matters because those relations can inspect
propositions without any monotonicity assumption.

[FamilyModel.lean](FamilyModel.lean) uses the natural and proposition
arguments of `Index.holds` as fiber addresses. Nullary declarations
use the empty address at the key of their base atom. Indexed heads
have disjoint keys in the same interpretation. A constructor produces an
address by choosing quantified values, satisfying its object premises
and evaluating its result indices. Enlarging the recursive relation
can only add addresses. Each block takes the least fixed point of this
operation in declaration order. Later blocks preserve the earlier
operators and leave unrelated interpretations unchanged.

[CaseModel.lean](CaseModel.lean) proves the registered constructors,
ordinary cases and projected cases and inductions true at their global
slots. Every member of a fiber comes from a constructor, whose fields
supply the arguments of the corresponding handler. The motive
receives the exact list of natural indices produced by those fields,
in declaration order.

For induction, `Realizes.induction` intersects the recursive family
with the proposed motive. [InductionArm.lean](InductionArm.lean)
uses both components at each child. The family supplies the original
premise and the motive supplies the hypothesis. The methods establish
closure of the intersection, so leastness gives the motive for every
member of the family.

**For data-only indexed signatures**,
accepted event rows need no external object assumptions. They cannot
inhabit `0 a : type. a` or any fiber in a block whose constructors
all require a recursive child. Other source objects retain explicit
validity premises. The model interprets object types as propositions
and forgets proof identity and usage. The theorem does not justify
elimination into a universe or subject-dependent motives.

### Remembering constructor witnesses

Two constructors can produce the same index. Retaining only the fact
that this fiber is inhabited cannot distinguish which one was supplied.
[SubjectModel.lean](SubjectModel.lean) takes the least fixed point over
pairs of addresses and finite constructor trees. Each node records
the family and constructor slots, the ordered fields, and each direct
child at its evaluated address. Independent object premises still
require the original proposition and retain their grade. This model
gives no identity to an arbitrary opaque proof.

`erase_layer` recovers the original constructor image for any proposed
recursive relation. `erase_member` commutes existential erasure with
the least fixed point. [SubjectMethods.lean](SubjectMethods.lean)
interprets a motive on both the address and the witness. For induction
it supplies the hypotheses at the actual children in declaration
order. The grade of each request agrees with the original field.
For motives ignoring the tree, `address_methods` recovers exactly
the old proposition in a realized world.

[SubjectInstances.lean](SubjectInstances.lean) distinguishes two live
subjects at every depth, including arbitrarily many identical wrappers
around distinct leaves. [SubjectRead.lean](SubjectRead.lean) connects
closed constructor applications to these trees. It checks every
natural operand and nested direct child, rejecting a child at the wrong
address. [The field alignment proof](SubjectOpen.lean) recovers
the declaration slot, field count and grades from that readback.
Constructor fields requiring other evidence have not been assigned
a default interpretation.

### Subject-dependent calls on LF graphs

[SubjectCertificate.lean](SubjectCertificate.lean) checks a separate
bounded fragment of `_caseDep` and `_ind` against the original source
and a Rust `NO-LF-1` witness. A predicate can mention both the natural
indices and the subject. For instance, `q 0 yes` and `q 0 no` have
different subjects even though `yes` and `no` inhabit the same fiber.
The hypothesis for a child `x` is `q i x`, with the child's own index
and grade.

[SubjectSource.lean](SubjectSource.lean) shares the header parser
through a single data block. A temporary natural goal reserves
the original binding name. The suffix supplies a predicate, one opaque
method per constructor in order, and the actual goal. Each method
must match its full generated branch after substitution of the
predicate. [SubjectGraph.lean](SubjectGraph.lean) checks earlier type
addresses, product visibility and generated metadata. The root must
use exactly those declarations at the indicated subject. The proof
reduces the generated result to the predicate at that same subject.

The subject reader accepts a named or braced quantity-zero constructor
field when its type is the same family at all its natural indices.
The [header guard](EventText.lean) still excludes erased proof fields
in ordinary event input containing data declarations, even in an unused
constructor. An unrelated object type cannot stand in for a direct child.

A braced child can have exactly the same raw type as a named one.
`SubjectHeader.at_slot` validates each hidden position against its
constructor slot after adding inferred parameters. The source checks
braces at the outer field positions. `Declared.object` checks the same
positions against the graph's product tags, including any products
inside field domains. For a fixed type, `same_fields` recovers field
visibility from those tags. Generated methods expose the original
hidden arguments explicitly.

For such a child, Rust still constructs the recursive argument of
`_ind`. Its hypothesis has quantity zero as well. `ArmGrades.zero_child`
locates both positions in the declared method and the application
at the original child. Neither binder can be read live, even under
later binders. `erased_runs` proves that replacing that field's flow
by a blocked read leaves the complete resource runs before and after
the step unchanged. The semantic rule still requires the child to
belong to its declared fiber.

For an open subject the conclusion ranges over all constructor trees
in the fiber. For a fully applied constructor under its own telescope,
[SubjectOpen.lean](SubjectOpen.lean) evaluates the written indices in
the ordered fields of the witness and recovers the binder grades.
Closed subjects use the bounded constructor reader above. `certified`
derives the semantic conclusion from explicit validity premises for
the named methods. It also recovers the address-only rule when the
predicate ignores the tree. The event format and ordinary
event replay remain unchanged.

[SubjectDispatch.lean](SubjectDispatch.lean) proves progress for
these named methods. A variable subject blocks dispatch. For every
other accepted goal, `observe_iff` checks the first method application
under the original lambdas. It keeps every field and recursive call
before projection of the method tuple. Closed subjects recover the
evaluator's arithmetic keys from their actual fields. The selected
declaration gives the result at that constructor, and each induction
hypothesis is at its own child. The [Rust evaluator
controls](../tests/bench/method.rs) distinguish this step from
projection, swapped children and reordered hypotheses.

[SubjectFlow.lean](SubjectFlow.lean) checks the input and the immediate
method against the *same* graph declarations and target. It extends
[application checking](RawSpine.lean) to additive method tuples and
their projections. If the goal is `q 0 yes`, the method at `q 0 no`
fails even though its index and resource use match. Projecting the
right method too soon can type-check, so the exact dispatch check
remains necessary.

[SubjectReplay.lean](SubjectReplay.lean) puts the two open bodies in
an additive choice under one copy of the caller's linear binders.
The source and both graphs occupy public slots in the existing event
plan. A `$values` or `$boundary` opening checks the resource equations.
Every path spends each linear slot once and preserves the remaining
budget. The graph checks establish the types, method identity and
order of recursive calls independently of the supplied numbers.

This Lean library result covers a direct predicate applied to the
indices and subject, with one opaque method per constructor. Its
interpretation still assumes those methods are valid. The
[evaluator tests](CaseMethodCases.lean) compare both record forms
against the first Rust method step. The inspector and the ordinary
event checker continue to use their existing acceptance rules.

[SubjectTag.lean](SubjectTag.lean) also handles a predicate computed
by an ordinary case on the subject. For example,
`p (hue_case {nat} x <43,<7,43>>)` gives the first and last constructors
the same result even though a direct predicate can distinguish them.
The method declarations supply the numbers in constructor order.
[SubjectTagSource.lean](SubjectTagSource.lean) compares the selector in
an open goal and [SubjectTagProof.lean](SubjectTagProof.lean) checks the
one in the witness. A numeral in a goal requires an actual constructor
at the indicated indices. The proof reduces the generated arm at that
constructor's fields to the method's declared result. The `factors_iff`
theorem characterizes when a direct predicate can be expressed using tags. It must give
equivalent answers on every two inhabitants carrying the same tag,
even at different indices.

The selector lives in the erased motive. A constant tag can ignore
a linear field there, and the same selector can fail as a live LF
term. In induction a recursive child becomes an erased field of the
method. Its hypothesis receives the child's original grade. The type
of that hypothesis computes the tag on the child at its own indices.
`MethodAt.hypothesis` checks both positions and the generated recursive
call. It recovers the same type under arbitrary earlier hypotheses,
even when the children have identical indices and tags. The semantic
rule uses the direct induction telescope with this computed predicate.
Opaque methods remain explicit semantic premises.

[SelectorFlow.lean](SelectorFlow.lean) checks the ordinary case in a
computed motive. Each lambda in the selector tuple receives its
product from the ordinary case declaration. A numeral can replace a
selector in a compared type only after checking the ordinary operator,
the entire tuple in constructor order, the constructor fields and
the indices. A selector on an open child keeps that child.

For instance, let both `yes` and `no` have tag 23. A proof at
`q 23` can type-check after exchanging those closed children.
[SelectorReplay.lean](SelectorReplay.lean) also checks the actual
first method step. `Program.unique` fixes the full application at
the original projection, including hidden fields and erased
hypotheses. Changing one of them fails replay even if the altered
graph still passes LF checking. Both predicate forms use the same
linear context and record checks. For computed predicates the
semantic premise for each named method asks for the result at its
own tag, given its fields and its children's hypotheses.

[SelectedSpine.lean](SelectedSpine.lean) carries this evidence
through projection of the method tuple. The successful additive
check gives the chosen arm the same residual. The application proof
keeps each argument at its original product and grade, including
the erased children and the separate recursive hypotheses.
[SubjectChoice.lean](SubjectChoice.lean) identifies the actual
declaration at the constructor's ordinal. The original opening
suffices for typing and linear use of the selected application.
A later graph supplies the observed term and a matching declaration
at its own address. Neither a fresh annotation nor another resource
record is needed.

[CallerSpine.lean](CallerSpine.lean) recovers the fields from the
incoming LF application under its original binders. Lookup at a
constructor key recovers the product from the checked [graph
dictionary](SubjectGraph.lean). Each domain uses the earlier arguments
in their original order. For `_caseDep` the method has the same
domains and grades, so the same operand derivations apply after
changing the terminal type.

For `_ind`, [ChildOperand.lean](ChildOperand.lean) derives the recursive
calls from those fields. The [constructor trace](ChildProjection.lean)
identifies natural slots in the mixed telescope. This lets a computed
index read an earlier natural across intervening child binders.
The caller's motive and reusable handler are applied at the child's
own indices. Opening each hypothesis crosses every later field and
every earlier hypothesis. `Routes.child` identifies the two positions
of a child in the method application. Its original field is erased.
The recursive call has that field's run and receives its original
grade, including zero.

[`Site.pass`](DependentBranch.lean) takes the incoming check, its exact
linear run and the declaration, projection and result conversion facts
for the dispatched branch. It derives typing for the projection and
the selected application at the caller's goal. Both preserve the
caller's open resource run on every input. This theorem has no
receipt or outgoing typing premise. The two `Program.passed` corollaries
specialize it to direct and computed predicates. The existing receipt
still checks both graphs, and the joint record supplies the incoming
run through its left alternative.

The [Rust comparison](../tests/bench/method.rs) writes an erased
outer index as `1` and as `add 0 1`. The two callers yield identical
method and selected graphs. They still require different public plans.
Swapping closed children at the selected head can preserve typing,
but changes the arguments observed at that same declaration. In an open
control, exchanging an erased child and a linear child still fits both
domains. It consumes the wrong resource. The use check fails both
before and after selecting the named method. For induction the
comparison exchanges each child together with its recursive call.
Even the computed hypothesis domains still match, so the failing
linear use distinguishes this exchange.

#### Checking a selected method body

[MethodBody.lean](MethodBody.lean) allows a computed predicate's
selected method to have a closed definition. The ordinary opening
still covers the opaque caller and its immediate step. The extra
inputs to `Receipt.opensBody` are the defining source, its real caller
graph and the graph after applying the body. The source tokens on
both sides of the declaration stay fixed. The [graph reader](SubjectGraph.lean)
checks the additional body edge in postorder and compares the same
caller and goal at their new addresses.

The definition has an explicit lambda prefix followed by an application
of variables or earlier objects. A local binder shadows a global of
the same name. Every global used by the body has to be available in
the original graph and precede the selected slot. The LF checker checks
the body at its declared product with an empty linear budget.
`Tag.Program.body` moves that derivation under the caller's binders
and applies the operands recovered by `Program.passed`. The returned
graph must contain the exact capture-avoiding substitution.

[MethodReplay.lean](MethodReplay.lean) checks the application before
beta independently in Core. The translation handles object telescopes
with natural types, nullary type atoms, concrete predicate tags and
arrows over these types. It keeps each object slot, including an
erased one. Actual terms use variables, earlier globals, applications
and lambdas. Unsupported global slots keep their ordinal and cannot be
referenced. The Core and LF applications agree on every open budget.
[Method beta](MethodBeta.lean) identifies the substituted term and
[graded preservation](GradedPreservation.lean) supplies Core evidence
for it with the same verifier result on every budget.

The comparison defines a method between two other declarations.
Its two possible bodies permute a pair of linear fields. Both type-check
and use the same record. Exchanging either the defining graph or the
observed result between the two runs fails the link.

#### Substitution for direct predicates

[DirectMethod.lean](DirectMethod.lean) keeps the subject and all its
indices in LF. `Replay.programWith n` admits `n` opaque premises after
the predicate and before the constructor methods. They take their
own declaration slots and stay outside the handler tuple. The usual
`Replay.program` and source inspection use zero extra premises. Each
premise domain and conclusion has to check at `type` in its lexical
context, using the predicate and earlier objects visible in the
original graph. Their logical validity remains an assumption.

For instance, a premise can take erased `i`, `x` and `y` and a linear
proof of `P (add i 1) (left i y x)`, and return a proof of
`P (add i 1) (right i x y)`. The method for `right` supplies that
proof by applying the earlier method for `left` to the reversed
children. Reversing both argument lists changes the subject to
`right i y x`. It still consumes exactly the same resources.
The comparison checks that proof at its own goal and rejects it
at the original goal. Two different transport premises of the same
type cannot exchange their definition graphs. Changing their
declaration order requires a new plan.

`Replay.Program.direct_body` covers both `_caseDep` and `_ind`.
[Simultaneous substitution](MethodSubstitution.lean) uses the operands
of the actual method call. At each field the earlier arguments
instantiate its domain. The full list instantiates the body and its
result type. The proof transports the original comparisons through
substitution, including beta steps under binders and reductions of
arithmetic indices. A computed index and a written numeral can agree
without changing the caller's spelling of an erased operand.

[OperandAction.lean](OperandAction.lean) maps the formal linear slots
to the footprints of the actual arguments. The caller's successful
budget bounds their combined use. The substituted term has the
same resource run on every input. Both the application and the
substitution have the caller's LF goal, and closing the caller's
telescope leaves no free variable. Only the declaration body is
checked. It must be applicative after the lambda prefix, and the
types of its referenced globals must be closed. The arguments can
themselves contain open recursive calls.

The [comparison](../tests/bench/method.rs) supplies two distinct
leaves and the erased index `add 0 0` to a closed case. Replacing
that index by `0` can preserve LF typing but changes the observed
substitution. An open induction example passes its two recursive
hypotheses in reversed order to an earlier method. Both calls
still retain the original definition. Replacing that definition
by an opaque declaration fails replay.

The [fixed-tag translation](MethodReplay.lean) cannot represent a
constructor-headed predicate argument. With an ordinary monomorphic
Core arrow, two applications of the same variable have one result
type. A faithful extension needs a codomain whose subject changes
under term substitution, together with a preservation law for that
substitution. This direct result remains an LF judgment.

#### Following earlier definitions

A substituted method can expose an earlier helper at the head.
[`Continuation.resume`](MethodSubstitution.lean) preserves the
declaration, typed argument order and final result conversion from
the original derivation. It checks the helper at its declared product,
then applies simultaneous substitution again. The next application
has the same LF goal and the same resource run. It carries the same
evidence for a further step.

[`Replay.Program.follows`](MethodContinuation.lean) starts with the
original direct opening. Each additional source supplies one earlier
definition. All other declaration tokens stay fixed. A single ordered
table links the completed source to the original caller graph and the
last observed graph. A declaration may disappear when it is no longer
reachable. A surviving reference must still carry its checked body.
The new head must be a saturated global written in the preceding body.
A function supplied through a variable has no such order guarantee.

`Live.descend` proves a strict decrease in object slot for each step.
Separately, the [expansion guard](RawBounds.lean) counts every copy
of every argument before substituting, including unrestricted uses.
`Live.prefix_bounds` limits each accepted intermediate tree, with
the caller's lambdas, to 32,768 nodes and depth 256. The readers keep
their per-document limits. These bounds do not measure total CPU time
or heap consumption across the source sequence.

The [native comparison](../tests/bench/method.rs) follows two earlier
helpers. The first exchanges two erased operands and forwards the
linear proof. Two implementations of the second have identical types
and use. Crossing their caller or result graphs fails. A further
control nests two small duplicating expressions. Both declarations
check separately, but the next substitution exceeds the tree limit.

#### Inspecting the method obligations

Run `no-lean --inspect-subject DAG SOURCE` on the same two files as
`no-check --verify-proof DAG SOURCE`. The Lean report identifies the
binding, registered operator, predicate and named method required
for each constructor, in declaration order. Computed predicates also
show the selector and each tag. A match is conditional on the
interpretation of those methods. Run the independent Rust LF check
for typing, conversion and resource usage.

```sh
(cd formal && lake build no-lean)
d=$(mktemp -d)
cat > "$d/hue.no" <<'LF'
%data hue : type where
  green : hue
  red : hue
q : hue -> type
light : q green
dark : q red
%synth use : 1 x : hue. q x
LF
echo 'use = x => hue_caseDep (v => q v) x <light,dark>' > "$d/witness"
target/release/no-check --compile-proof "$d/witness" "$d/hue.no" > "$d/graph"
formal/.lake/build/bin/no-lean --inspect-subject "$d/graph" "$d/hue.no"
target/release/no-check --verify-proof "$d/graph" "$d/hue.no"
```

`inspect_erases` proves that forgetting the report recovers exactly
the two existing subject checks. The `report_at` lemmas tie each method
name and tag to its checked constructor slot. Event replay remains
separate.

After building `SubjectTagProof`, run
`python3 tests/subjects.py target/release/no-check` from the repository
root. Append `formal/.lake/build/bin/no-lean` to exercise the native
inspection command too. The [differential suite](../tests/subjects.py) includes equal
and distinct tags, swapped same-index children, and changes to a
hypothesis, its grade or a hidden binder.

[Quotient.lean](Quotient.lean) checks the Leibniz equality definition
and the [formation, introduction and elimination products](../src/core/foundation.no)
against mixed LF syntax. The [same graph test](../tests/eliminators.py) compares
principal `lift` steps with conversion and normalization by evaluation.
The proof exposes aliases at the two heads and derives a `Forward`
step using the installed `(lift,classOf)` pair. The declaration
preservation theorem applies when both identities precede the family.
In particular, reducing a lift inside a recursive field's index keeps
that field recursive. An absent or different pair prevents reduction
even if the products match.

[RawSpine.lean](RawSpine.lean) checks explicit applications against the
declared global types and local telescope. The arguments supplied so
far instantiate each successive domain. Every argument contributes a
typing check, and its declared grade determines its usage. A lambda
argument checks against the instantiated product and extends the local
telescope for its body. Type comparison unfolds transparent aliases and
contracts exposed beta redexes in one traversal. Every successful match
has forward paths to a common type.

[DataView.lean](DataView.lean) relates this same comparison to
first-order data equations. The graph supplies declaration slots and a
prefix ending before the chosen cutoff. A projected pattern has one
neutral variable per original argument position. Distinct source names
can reduce to the same constructor. `specialized` proves that projecting
before substitution agrees with reducing the application on the actual
arguments. `equation` gives both directions for the resulting
[coverage equation](Coverage.lean). `arguments` identifies precisely
the positions retained when a definition drops, duplicates or permutes
its arguments.

A proper occurrence in the projected tree forces strict growth.
`cycle` therefore rules out `X = box X` for a rigid constructor.
If `erase x` returns `red`, then `X = box (erase X)` instead permits
`box red`. An unsupported child can leave projection unresolved.
This result assumes an authenticated scoped graph, matching original
slots and faithful extraction of ordinary data heads. It covers natural
literals and applications reduced to first-order trees by the alias
comparison. Richer kernel conversion, heap mutation, partial projections
and replay of the original proof obligations remain separate.

[SubjectSplit.lean](SubjectSplit.lean) justifies a finite choice at a
[stalled case comparison](../src/solver/subjects.rs). An opaque value
can inhabit the subject type without being any of its constructors.
In particular, a case on that neutral value agrees with itself.
`neutral` shows why the opposite side matters.

`demanded` inverts the existing `Forward` reductions to a common term.
A rigid opposing head survives reduction. A saturated case must
therefore change its own head by a registered step. The subject reduces
to the corresponding constructor applied to its fields. Replacing the
subject at that call retains a path to the same common term.
`enumerate` follows this requirement through nested case subjects.
The checked constructor declarations determine the number of indices.
Only the innermost family needs an entirely nullary table.

`choices_iff` requires every registered position to have a visible
active constructor and preserves declaration order, including positions
whose indices fail. `dispatch` recovers each position’s method and
fires the exact rule at the constructor’s declared indices. Written
indices can meet those indices after alias exposure and natural
normalization. For example, `0` and an alias for `add 0 0` agree even
though `0` cannot reduce to that alias. `aligned` extends `direct` to
comparisons with a common reduct at such a representative, provided
other obligations respect subject reduction.

Distinct positions name constructors that cannot
reduce to a common term, even when their methods give identical results.
`allocated` applies the [range partition](RangeReplay.lean) with no
label weights. All child widths, including failures, sum to the
parent width. Integer rounding can give one child an extra unit.

`through_view` uses the graph prefix and actual argument slots. The
alias-normalized arguments must have non-lambda heads. The result
assumes faithful extraction of LF identities, visibility and demands,
and a common forward reduct for the exposed comparison. It does not
assert confluence of arbitrary kernel conversions, uniqueness of a
witness spelling, or completeness of the surrounding search.

[SubjectIndices.lean](SubjectIndices.lean) treats the
[joint check](../src/core/frontend/views/closed/indices.rs) at a fixed
caller valuation. `joint` compares all projected first-order indices
using the same graph prefix and resolved arguments. It separates rigid
shape, agreement at repeated inputs, and satisfaction of one or more
retained equations per key. A conflict rules out that valuation even
when each site could match on its own. `spelling` transports a checked
representative across agreeing domains and preserves alias comparison.
`agreed_spine` supplies the index equality for `dispatch` when the
ordered declared indices belong to the selected constructor.

The separate scalar law `scalar` uses the registered widening and
literal comparison budget. A cast and an integer can agree where the
same word at natural type differs. `mixed` shows why a shared computed
wire can need separate occurrence keys. A genuine repeated input must
have one readback. These laws assume faithful extraction of the typed
occurrences, wire identities and constructor results. Pending domains
need a later check. The laws do not certify heap traversal, arbitrary
kernel conversion or independent solvability of computed expressions.

For the quotient fragment, `Quotient.preserve` recovers all operand checks from
the exposed redex, including agreement of the class parameters and the
erased transport obligation. It uses the map's checked function type
to check the immediate reduct at the same goal. `under_preserves` lifts
that proof and equality of residuals through the surrounding binders.
`Operands.inline_once` proves that a live inline map uses its parameter
exactly once on each path. The bare lambda in function position cannot
synthesize a type. The [comparison](EliminatorCases.lean) keeps the
map's recovered product for the next beta step. Inline respect proofs
and representatives also check against their domains.

[EliminatorGraph.lean](EliminatorGraph.lean) reads the same dependency
rows as the [generated eliminator tests](../tests/eliminators.py).
For a binding whose proof names a definition, `binding_sound` relates
the graph roots to that definition and its declared type. `liftAt`
uses the signature strictly before the definition's row. It checks
that declarations are closed and their globals refer to earlier slots.
This order is dependency order and can differ from source order.

The graph must contain exactly one `lift` marker and one `class` marker,
both earlier than the selected definition. `identities` locates those
two slots. The result of introduction points to the quotient family.
The erased respect binder of elimination points to equality. The four
declarations must have the expected products, including binder grades,
and the equality definition must implement Leibniz transport.
An ordinary application needs no `sound` row. When the comparison
retains that postulate, `annotation_iff` checks its type separately.

`liftAt_sound` derives the application at the exposed target and the
same residual for every incoming budget. `opened` recovers the exact
binder prefix, terminal call and operand checks. No proposed reduct
is needed. The theorem assumes the source declarations have passed
LF checking and the [Rust replay](../src/core/evidence.rs) authenticates
the graph, including its markers and references. An ordinary copy of
the library has identical products. Adding markers to that copy fails
canonical replay. General conversion and the Rust evaluation algorithms
remain outside the proof.

For an inline map, [`open_beta`](MethodSubstitution.lean) substitutes
one checked argument in an ambient telescope. It shares the
applicative induction with simultaneous method substitution. The raw
spine reader accumulates arguments and the method reader instantiates
each field immediately. Both yield the same substitution rule.
Transparent aliases require closed definition bodies when unfolding
is enabled. The map body must be applicative and its globals must
have closed types. The representative can itself be an open term.

[`Quotient.beta_sound`](LiftBeta.lean) uses that rule under the
original caller binders. It derives LF typing at the exposed target
and equality of the entire resource run without checking the reduct.
The executable comparison checks the [expansion bound](RawBounds.lean)
before substituting. In the [capture test](../tests/eliminators.py)
the map passes the representative once erased and once live. A
captured argument also occurs in the erased respect proof. Removing
its live charge still invalidates the caller.

The separate interpretation uses Lean's `Quot` for the relation that
an edge has a witness. A Leibniz transport gives equality by choosing
the family of equalities to the first endpoint. `factors` proves that
the erased respect obligation is inhabited exactly when a unique
function on classes satisfies the representative equation. The usage
theorem checks linearity separately from this interpretation by total
functions.

[Core.lean](Core.lean) gives a separate scoped object judgment. It includes
impredicative quantification over types, nondependent functions, additive
pairs and sums, involutive refutation, counterexamples, unpacking, cut and
closed arithmetic comparisons. Proof terms omit type arguments. Type
variables and term variables each have their own de Bruijn index space.
The handler under a hidden type binder must return the weakening of a
type from the outer context. This allows a natural payload to escape and
prevents the type witness from escaping as a result.

The model interprets types as propositions and refutation as classical
negation. This interpretation forgets proof identity and permits arbitrary
resource use. It suffices to rule out false judgments in this fragment,
including judgments in erased positions. It gives no algorithm for
turning a function to `void` into first-class refutation evidence.
Dependent families, indexed data, quotients, normalization, resource
accounting and the executable checker remain outside this theorem.

[Checker.lean](Checker.lean) checks explicit certificates for this
judgment. Eliminations carry the required intermediate types and
application grades. Conversion sites name their starting type.
[Conversion.lean](Conversion.lean) decides the fragment's conversion
relation and arithmetic evidence. `Core.check_iff` proves a term is
derivable exactly when there exists an accepted certificate erasing
to it. This covers the ungraded resource judgment only. It gives no
bound on finding the required annotations.

[Injectivity.lean](Injectivity.lean) characterizes substitution into
a core type expression. Two instances are convertible exactly when the
substitutions give convertible types at every free index that occurs,
including occurrences under erased quantification. A one-argument
expression therefore reflects conversion precisely when its index occurs.
The grammar here contains free constructors, binders and involutive
refutation. A general application of an unknown family lies outside it.
[The No example](../examples/units.no) gives a first-class counterexample
to cancelling a constant family.

The [conversion comparison](../tests/conversion.py) checks 114 generated
families. By `probe_iff`, comparing their applications to `nat` and `void`
decides injectivity in this fragment. Each case exercises conversion,
inference, explicit instantiation and certificate replay. Run
`python3 tests/conversion.py target/release/no` after building No.

[Preservation.lean](Preservation.lean) proves subject reduction in the
ungraded core. It recovers the introduction premises through implicit
type abstraction, specialization and conversion. Beta, both projections,
case analysis and both forms of unpacking preserve types under all
term constructors. After any finite sequence, an accepted certificate
has an accepted reduct at the same type. This is an existence theorem.
The reduction relation includes congruence under cut. Commuting a cut
through a term is a separate law below.

[Usage.lean](Usage.lean) projects the resource side of a derivation onto
linear reads, sequencing, additive choice, binders and argument checks.
Every flow has at least one path. An accepting run removes precisely the
units used along any path. Consequently the two branches of an accepted
choice consume equal resources, and a live linear binder is used exactly
once. The model ignores occurrences inside erased arguments and checks
unrestricted arguments with an empty outer budget. [Quantitative.lean](Quantitative.lean) computes the
flow from the checked certificate. It verifies residual balance and
rules out every closed certificate for `void`. This executable model
works on Lean data.

[Tracked.lean](Tracked.lean) gives induction rules equivalent to checking
an explicit certificate and computing its flow. [GradedSubstitution.lean](GradedSubstitution.lean)
proves capture-avoiding substitution at all three grades. For a linear
binder, replacing its read adds the argument's footprint once on each
path. Erased arguments still type-check. Unrestricted arguments require
an empty footprint. [GradedPreservation.lean](GradedPreservation.lean)
lifts the principal reductions to the quantitative checker. From an
accepted certificate and any finite sequence on its erasure, `recheck`
gives a certificate for the resulting term with the original type and
exact residual. One certificate works for every starting budget,
including partially spent budgets. This does not construct a reducer or
prove that the Rust evaluator follows those steps.

[GradedCut.lean](GradedCut.lean) moves an open cut through a sequence
of projections and applications. The opposite side receives injections
and counterexamples in reverse order. When the sequence starts from
`cases s l r`, both handlers receive the same challenge, shifted under
the branch binder. This works in either cut orientation. The three
terms spend the same slots when the handlers agree and the combined
uses are disjoint. In the example, missing a shift still type-checks
but tries to spend an unavailable slot. The proof concerns typing and
usage. Conversion in the Rust evaluator and termination remain open.

[Levels.lean](Levels.lean) relates the slot budget to the LF checker's
set of live lexical levels. It represents a set canonically by a descending
list. Removing the level at depth minus index minus one corresponds to
clearing its bit. Both executions agree on failure and on the entire
residual, including under unrestricted arguments with an empty budget.
[Lexical.lean](Lexical.lean) reinserts erased type binders into the
term telescope and translates de Bruijn references. It proves equality
of the two resource checks for every annotated core certificate.
This proves the representation change in Lean. Rust hash-set operations,
source elaboration, conversion and serialized proof parsing remain outside
the correspondence theorem.

After building No, run `python3 tests/usage.py target/release/no` from
the repository root. [UsageCases.lean](UsageCases.lean) enumerates 2,862
well-scoped expressions with up to three internal operations under an
outer linear binder. A further 100 expressions interleave two linear
binders with a type binder, an unrestricted term and an erased term.
The generator constructs an explicit certificate for each,
compares the resulting residual with the independent usage model,
and emits No source paired with the verdict.
The [test](../tests/usage.py) compares ordinary checking and untrusted
certificate replay. A parse error or unrelated rejection fails the test.
For a separate Rattle host, run `lake build Lexical` and
`lake env lean --run UsageCases.lean` in this directory and supply the
second command's output to `python3 tests/usage.py bazel-bin/no --stdin`.

[Units.lean](Units.lean) checks the four [linear units](../examples/units.no),
the typing of `absurd` and `contradict`, and the impossibility of closed
`bot` evidence in the fragment. The empty type abbreviates an
impredicative product. `Core.Conv.neg_iff` proves injectivity of refutation
for conversion, independently of the interpretation into propositions.

[Signed.lean](Signed.lean) proves that biasing a signed word preserves
order, that the two directed gaps are unique and exchange under swapping
or reflection, and that all six comparisons can be read from the gaps.
For a comparison-only plan at a common width, `compiled` relates signed
truth to the original compiled record checker and its unique scratch
values. `frequent` transfers the conditional sampled-trace result for
certified characteristics. The [signed compiler](#checking-a-signed-relation)
uses these identities for sums, differences and products.

[Chu.lean](Chu.lean) proves that the four pointwise inverse laws in
[isomorphism.no](../examples/isomorphism.no) characterize inverse maps in a
model with two carriers and a pairing. Separation makes the positive laws
sufficient. For a subsingleton cut target, separation would force the
negative carrier to be a subsingleton too. The model gives a counterexample
with two distinct refutations. For [dependent lookup](../examples/contra.no),
`lookup_cut` proves the open cut equation at the index chosen from the input.
`projected_cut` follows an arbitrary path through additive offers and
injects the counterexample along the same path.
`no_fixed_witness` shows why a constant family can still require that index.

[ChuCounter.lean](ChuCounter.lean) reindexes these tables along a map
of indices with a Chu map at each fiber. It proves identity and composition
for both actions. For [graded challenges](../LF.md#reindexing-a-dependent-challenge),
the negative carrier at an expression consists of refutations accepted
by the indexed term, scope and usage checks at that witness. Positive
clients observe the evidence. `Counter.cut_iff` shows that agreement with
all proof-valued clients determines the transported index and refutation.

`Index.admissible_iff` characterizes unary arithmetic maps that preserve
the residual of every accepted argument at a given grade. Linear maps
must spend their formal slot exactly once. Erased arguments contribute
no reads and reusable arguments must run with an empty budget.
`Index.verified_transport` checks the reindexed counter when the target
family is in scope. `Index.refutes_transport` recovers the refutation
at the evaluated index. `Counter.checked_cut` specializes the positive
product and converts the refutation from the original instance to the
normalized fiber. `Counter.atFiber_verify` proves the verification result
is identical in both directions. `Counter.atFiber_run` gives the same
residual or failure for every starting budget.

The [explicit indexed conversion rule](Indexed.lean) checks the source
annotation and uses the existing equality of normal forms. It preserves
product grades even when normalization changes a natural arrow into a
product. [Scope preservation](IndexScope.lean) and
[specialization congruence](IndexNormal.lean) justify the inserted
annotation under binders. This evidence is internal to the indexed
checker. The event format is unchanged. Rust separately checks the
generic LF equalities in [tensor.no](../examples/tensor.no).

The same model defines `tensor A B` with positive pairs and negative
maps from `A` to `dual B`. The map's cut equation lets either action
evaluate the pairing. `actions_need_cut` gives a Boolean example with
two functions of the right types and no coherent pair. The dual of
`tensor A (dual B)` is `hom A B`. The bijection between maps
from `tensor A B` to `C` and maps from `A` to `hom B C` preserves both
actions. `curry_natural` proves that it commutes with maps in all three
arguments.

[ChuReader.lean](ChuReader.lean) checks [arithmetic reader offers](../LF.md#checking-arithmetic-reader-offers)
from the exported LF graph. `read_iff` ties the unsimplified term and
type to an indexed proof with both additive branches checked.
`observations` gives directed reductions from both applied projections
to the numbers used in the two cuts. The resource trace makes each
expression affine in either argument separately. `four_corners` reduces
the universal equation to four evaluations. `checked_iff` characterizes
success by a unique tensor challenge realizing both actions, and
`disagreement` rules out any such challenge at a reported mismatch.

A `Package` adds a carrier with pairing and elimination subject only
to the constructor rule. `Package.round` shows that opening a package
before observing it is idempotent. `Package.view_iff` characterizes
the values obtainable by pairing. `Package.direct_iff` proves these are
exactly the inputs for which opening first preserves the result of
every package-valued consumer. `Actions.cuts` extends the two cut
equations on fields to every such value. `Actions.coherent_iff` gives
the exact criterion for a unique Chu map realizing a raw offer there.
`outside` separates the two observations on an extra carrier element.
The [LF example](../examples/adjunction.no) also carries constructor
views through a dependent map. The [graph tests](../tests/core.py)
check the two implementations, the three cuts and the opening context
in the explicit core fragment. An interpretation of arbitrary checked
LF terms as coherent maps remains open.

[Modal.lean](Modal.lean) checks explicit certificates for
[whyNot introduction, joining, contraction and par exchange](../examples/modal.no).
`project_ok` proves that following any valid prefix of an application
path preserves both the explicit type check and the entire usage flow.
`apply_ok` gives the residual budget of the resulting call at each grade.
These two results concern the inserted projections and their application.
The decision about which prefix fits an expected family is made by the
elaborator and checked again as an explicit term.

The box type and its unrestricted constructor are parameters.
Every usage path of the contraction body consumes the par offer once.
Changing the refutation input to linear preserves ungraded typing and
fails the quantitative check. These certificates model the source terms
by hand and omit the indexed datatype and case reduction. Separately,
[the graph tests](../tests/core.py) export the actual checked terms for
`inv`, `iso_compose`, `iso_prop`, the structural transposes and the
application examples. The exporter expands transparent type families
under binders and retains object applications, projections and grades.
The explicit checker still rejects the dependent `eq` obligations.

[Multiplicity.lean](Multiplicity.lean) distinguishes finding a satisfying
assignment to grade variables from validating one erased term at every
assignment. It characterizes all four grades of composition and the
different constraints imposed by sequential and additive use.
The finite reference checks `3^k` assignments for `k` grade variables. [The comparison](../tests/multiplicity.py) checks
all 138 instances of identity, composition, sequential use and additive
choice against the production checker and replay. Run
`python3 tests/multiplicity.py target/release/no`. The LF parser still
takes concrete grades.

[GradeSets.lean](GradeSets.lean) proves a separate symbolic check for
grade expressions when only live grades vary. The literal `0` still
erases a subtree. A nonconstant product is unrestricted when any of
its variables is unrestricted. For two products, the budget covers
the demand for every assignment exactly when each variable in the
demand occurs in the budget. A failed check yields a concrete assignment.
This result concerns one demand constraint built from addition, scaling
and additive choice. Dependent typing and search still use concrete grades.

### Preservation of object-language typing

[Stlc.lean](Stlc.lean) models the three evaluation and three
preservation rules in the [ordinary](../examples/stlc.no) and
[linear](../examples/linear-stlc.no) examples. Its structurally recursive
`preserve` computes the output derivation for every input typing in an arbitrary context
and matching call-by-value evaluation. `total_linear` also preserves one
occurrence per bound variable, using the exact occurrence count for substituting an open value.
[StlcUsage.lean](StlcUsage.lean) proves that the output typing preserves
the exact residual across all starting budgets of the linear context.
`unique` proves determinism of evaluation even on untyped terms.
These claims assume a supplied evaluation. The contextual case
requires a [licensed local leaf](../TWELF.md#evaluating-a-local-variable)
for every evaluated variable. Closed typed evaluations require none.
[Hoas.lean](Hoas.lean) relates the term indices to the canonical
higher-order signature. [Adequacy.lean](Adequacy.lean) reconstructs
the source typing derivation from the explicit constructor tree and
proves preservation for this representation, including the linear
residual. These proofs assume the canonical grammar. The production
parser, normalization of arbitrary LF expressions, world checking
and general totality remain separate obligations.

[HoasSubstitution.lean](HoasSubstitution.lean) proves that applying
the hypothetical derivation to the object's value and its evidence
implements substitution in canonical typing proofs. The third recursive
input inherits the exact linear residual before it is evaluated.
[HoasSchedule.lean](HoasSchedule.lean) locates this input in a projected
three-call continuation. The correspondence for its source and typing
columns assumes canonical interpretations of the four opaque fields
used to build the applications. The typed interpreter computes all
three answers with the depth budget supplied by the parent.

[HoasQuote.lean](HoasQuote.lean) supplies that interpretation for
quotations of canonical STLC terms and typing proofs in a common finite
table. [HoasTyping.lean](HoasTyping.lean) checks the constructor and
field roles independently of symbol spelling. [HoasPremise.lean](HoasPremise.lean)
follows the two quoted answers and proves canonicality of the normalized
third typing input. [OpenBlocks.lean](OpenBlocks.lean) checks each
declared variable block against its own grade and type pattern.
Matching a parameter twice requires the same object type both times.
An open world also needs a generic block for the lambda field.
[HoasBudget.lean](HoasBudget.lean) projects
the occurrence counts of the ambient term onto just its linear slots.
[Normalized.lean](Normalized.lean) derives the interpreter's answer
under any sequence of the admitted grades, given the original typing,
licensed evaluation and successful input resource check. A local
evaluation and its preservation hypothesis come from a single
instantiated block. A block can relate two variables at the same
type when both typing hypotheses are reusable. One segmentation
determines the result of every local evaluation. Only the typing pairs
contribute lexical levels to the usage calculation. See the [mixed example](../TWELF.md#preservation-under-a-repeated-block).

[Transport.lean](Transport.lean) proves a general law for replacing
request columns without changing their interpretation. If the descent
column and output dependencies stay fixed, a normalized answer can
resume the original continuation. [HoasPremise.lean](HoasPremise.lean)
instantiates the law for open term and proof substitutions, with
identical graded resource checks on every starting budget.

[Six generated inputs](StlcCases.lean) exercise this function against
both example signatures. [The comparison](../tests/stlc.py) checks the
evaluation and preservation clause trees, replays each certificate and
checks the result derivation independently as live evidence. Run
`python3 tests/stlc.py target/release/no`.

### Explicit LF graphs

The [exporter](../src/core/core_text.rs) traverses the checked type and
definition in postorder. It retains the de Bruijn indices, inserted
arguments and binder grades. The verifier reconstructs a certificate
directly from this graph. It never reads a claimed acceptance bit.
Run the following from the repository root.

```sh
(cd formal && lake build no-lean)
d=$(mktemp -d)
target/release/no --core contradict examples/units.no > "$d/term.core"
formal/.lake/build/bin/no-lean --core "$d/term.core"
python3 tests/core.py target/release/no formal/.lake/build/bin/no-lean
```

The `NO-CORE-1` graph uses zero-based references to earlier nodes.
The last line selects a type and a term. Each occurrence interprets
a shared subgraph in its lexical environment. References to closed
definitions carry their type ascriptions. Opaque object assumptions
are excluded. Declared atomic sorts receive distinct indices in
first-occurrence order. The exporter leaves lambda bodies unreduced.

[Rust LF replay](../src/verify.rs) checks source and supplied terms.
The [core exporter](../src/core/core_text.rs) covers a subset of that language.
It excludes the private `Kind` classifier, search `Symbol` nodes and
signed integers. Opaque constants must be atomic sorts or supported
natural primitives. This excludes opaque inhabitants, indexed family
declarations and datatype constructors and eliminators. The remaining
LF nodes have graph representations, with restrictions on their use.
Object arrows must be nondependent, quantification over types must
be erased and arithmetic in comparison indices must be ground.

[Explicit.lean](Explicit.lean) separates object and type indices
and reconstructs evidence for functions, type quantification, additive
pairs and sums, refutation, counterexamples, opening packages, cuts
and ground comparisons of natural literals, sums and products.
The exporter exposes a transparent predicate at the root of the claim.
Its independent readback
checks every term constructor against the explicit graph, accounting
for mixed binder positions, type arguments and conversions. The
lexical checker then validates the certificate and usage.

[CoreText.lean](CoreText.lean) bounds the input to 256 KiB, 16,384
nodes, expanded size 32,768 per node and depth 256. `text_sound`
connects textual acceptance to the decoded goal, readback, object
typing and exact closed residual. `reject_void` rules out acceptance
at the decoded empty type. The graph contains its own claim. Regenerate
it from the intended source before relying on the result. This is an
independent check of the projection. Extraction from LF source, arbitrary
dependent families, inductive types, quotient reduction and the full
production conversion algorithm remain outside the theorem. A valid
No file can be outside the supported fragment. Use the separate
indexed checker for bounded natural refutations.

### Revising checked imports

[ModuleGraph.lean](ModuleGraph.lean) resolves decoded headers in
dependency order. A cached header requires the same module and exact
source identity. The resolver still visits its dependencies. Every
reachable file occurs once, after its imports. A change to a private
dependency excludes its importer from the common prefix. Only direct
imports expose qualified names, and ambiguous opens fail.

[ModuleRevision.lean](ModuleRevision.lean) treats checking each file as
a deterministic operation on the full installed signature and lexical
scope. Success supplies the extension of each arena, new control state,
exports and costs. A mark stores arena lengths, control state and fuel.
`fork_exact` derives the earlier state by truncating the final arenas.
`for_proof` restores discovery-only charges at every boundary. Editor
marks keep those charges. For a fixed checker, mode and budget,
`edits_eq` proves that reusing the longest unchanged prefix agrees with
cold checking through any sequence of edits. Rejected edits preserve
the last good state. The entry scope is rebound on every attempt.

[ModuleFailure.lean](ModuleFailure.lean) checks when another document
in the same resolved graph can share an import failure. For a failure
at zero-based slot `i`, `requirements` folds over the postorder, tracking
how many files must already be installed and how far each child reaches
through slot `i`. A later document with requirement zero qualifies.
`resolve_failure` proves that resolving its imports from scratch with
the same source map succeeds and installation fails at the same file
with the same preceding snapshot. The checker, mode, initial state and
budget are fixed. The criterion is sufficient. It excludes the failing
file as an entry. The model omits diagnostic strings, interrupts and
the Rust implementation of the table.

[ModuleOverlay.lean](ModuleOverlay.lean) models flat sibling names after
normalization. An open buffer replaces disk for its own suffix. The
resolver checks `.no` and then `.lno`, stopping on inspection errors.
It reads a body only when exactly one candidate is present. A missing
alternative counts as a dependency. An ambiguous pair needs no
agreement on either body.
For a fixed entry header and root, `ordered` proves that preserving the
old probes and selected sources preserves the ordered import graph or
its refusal. This includes transitive imports and stops at the first
failure. `checked` carries the result through editor or verifier rechecking.
The model starts from exact decoded source identities and does not
verify URI handling, file I/O or Rust implementation equivalence.

[ModuleRelocation.lean](ModuleRelocation.lean) treats moving a checked
segment past unrelated siblings separately. Its compiler can observe
the file, direct imported meanings, scope and ambient controls.
It emits immutable payloads, shared prefix addresses and offsets in
the current or a previously moved module. The common semantic catalog
contains only stable modules. It can include a private dependency
through either arm of a diamond. Only direct imports participate in
the current scope.

`Placed.commit` extends the address correspondence with a disjoint old
segment at a fresh destination. `transfer_injective` separates all
successfully translated addresses, including reordered segments.
`recheck_dependency` forces fresh checking if any direct dependency
is missing from the stable catalog, regardless of the saved addresses.

After a fresh check, `backdate` proves that matching the old export
segment against the new segment after translating every address implies
equality of their logical references and payloads. This allows different
sources and imports. It assumes both segments encode the checked
declarations, including all earlier references. The new check keeps
its own charges and any syntax after the last declaration.

Under this interface `revise_eq` proves that a successful copy or
fallback yields the fresh segment and remaining fuel. The proof
assumes matching meanings in the stable catalog and verified segment
boundaries. The correspondence of Rust LF checking to this restricted
interface, including the classification of plain declarations, remains
open.

[RevisionCases.lean](RevisionCases.lean) compares ordered module identities,
natural definitions, visibility, prefix lengths, fuel and rejected edits
with the [Rust checker](../tests/bench/revision.rs). Rust measures primitive
charges independently. The Lean model starts at decoded declarations.
Run from the repository root with

```sh
(cd formal && lake --wfail build ModuleRelocation)
cargo test --locked --release --features bench -p no --lib lf_parse::modules::tests::checked_revision_cases -- --exact --ignored
```

### LF proofs relative to declarations

The [indexed example](../LF.md#checking-a-proof-relative-to-declarations)
checks an ordinary graph and two addressed choices with
`no-lean --verify-relative SOURCE DAG`. For an accepted pair,
the [ordinary certificate](LFRelativeSound.lean) or the
[internal additive certificate](LFRelativeChainSound.lean) gives a
derivation for the decoded term at the source goal under the declared
signature. `Certificate.typed` and `Additive.typed` give
`Subject.Replay.Has`, with the same usage flow `u` that satisfies
`Usage.run u [] = some []`. Opaque globals
remain assumptions. This judgment concerns the supplied graph and
Lean's reading of the source. It makes no claim about search order
or general agreement with Rust elaboration.

The [source reader](LFRelativeSource.lean) accepts one explicit
signature followed by a single `%synth` at an object type. Declare
sorts, indexed families and objects in order. Even an unused
declaration must have a well-formed type in the preceding context.
Write binders explicitly, including grades on implicit groups. Use
braces for hidden arguments in source types. Bind type and family
parameters at grade zero. The reader excludes inferred binders,
aliases, additive pairs and arithmetic expressions in the source.

The [graph reader](LFRelativeGraph.lean) checks postorder, the final
`bind` name and type, and the declared type of every referenced global.
Grades and the distinction between `pi`, `implicit` and `arrow` must
match, including inside domains. Of the [built-ins](LFRelativeBuiltins.lean)
`nat`, `int`, `of_nat` and `void`, only `void` unfolds. A reference to it
requires its exact definition with an erased result parameter.

The [graph dictionary](LFRelativeGraph.lean) also registers `add`
and `mul` at `nat -o nat -o nat` with two explicit arrow tags.
They occupy no declaration slots. [`Source.graph_user`](LFRelativeGraph.lean)
recovers the original slot of each user atom in either reader.
The checker accounts for both arguments before using a result in
[dependent conversion](LFRelativeJoin.lean). A closed arithmetic
step requires inputs and output below `2^256` and draws on the
remaining work allowance. It supplies no new forms of evidence
for `decide`.

For a single judgment, [`Sequence.single`](LFRelativeChain.lean)
preserves every original success and its exact remaining allowance.
`singleTerm_unchanged` gives the same result on terms without
internal pairs or projections. Only a completed typing mismatch can
spend the remaining allowance on [conversion](LFRelativeConversion.lean).
It must infer both arms at small object types in the same context.
A projection keeps the usage of both arms, even though its type
comes from the selected arm.

When an [application](../LF.md#applying-a-proof-of-void) needs another
binder, the checker first uses any explicit product still in the
declaration. Otherwise it substitutes the arguments supplied so far
and [reduces the head](RawSpine.lean) until it finds a product, a
stuck head or a work limit. Each step either unfolds the fixed
definition of `void` or substitutes a lambda argument. The new product
determines the next argument's grade and type. The previous arguments
remain accounted for and are never substituted twice.

A caller may supply a literal product where the function expects
an erased argument of type `type`. [Formation](RawFormation.lean)
must classify that product as an object type in the current context.
[`Has.productArg`](SubjectFlow.lean) accounts for its erased use.
The graph retains each product's grade and visibility, even when
the product occurs inside another domain. [Record projection](LFRelativeOpening.lean)
requires a caller without those additional binders.

These rules apply to direct relative graph checking. They leave the
source grammar, declaration formation and public plan choices unchanged.
The additional [model test](#what-follows-in-a-model) can still decline
a checked caller if it needs a conversion outside that test.

Each input must be UTF-8 and at most 256 KiB. A `.lno` source uses
literate extraction. The graph uses raw `NO-LF-1` with a final newline.
Use at most 4,096 declarations and 32,768 expanded nodes across the
signature and goal. The graph admits up to 16,384 rows between the
header and `bind`. Each expanded graph subtree and each
[substitution result](LFRelativeSubst.lean) must fit 32,768 nodes.
Depth is limited to 256. Declaration formation, the goal and the
term share [32,768 × 256 work units](LFRelativeBounds.lean) for
traversals, comparisons and copying. This budget is independent of
Rust's `--steps`. Exceeding it leaves the judgment open.

#### Several bindings in one graph

A [sequence](LFRelativeSequence.lean) shares a single chronological
namespace for declarations and synthesis goals. Without queries it
requires a binding and ends in a binding or a fixed check. With queries it can
have any number of bindings, including zero. Count all declarations,
bindings and queries toward the 4,097-entry limit. The [reader](LFRelativeRoots.lean)
checks every `bind` against its own original addresses. The same term
can occur at multiple roots. A later `def` for an earlier goal
must reference the exact type and body addresses of that binding.
[Authentication](LFRelativeRootsSound.lean) covers one postorder over
all the roots and limits visibility at each declaration. The graph
budget counts up to 16,384 lines including every `bind`, `query` and
`check`. Repeated root inspections share a separate 32,768 × 256
allowance.

The reader collects `%query` fields in source order and resolves them
against the completed signature. A query can refer to a later name.
A synthesis binding still cannot. [`Requested.root_arity`](LFRelativeSequence.lean)
requires a fully applied declared head or a ground `lt` or `ne` with two
explicit natural operands. Only declared heads admit query variables.
A named operand can stop at an earlier prefix. Every argument actually
supplied must match its parameter's visibility, including braces for
hidden positions. The graph must give the exact pattern immediately
before the corresponding `check` roots.

Sequence declarations, synthesis goals and queries can use a natural
index such as `p 1`. A literal is a single node of type `nat`. Use
canonical unsigned decimal with a value below `2^256`. The
[source reader](LFRelativeSource.lean) checks the length before
decoding. [`Syntax.natural_graph`](LFRelativeSlots.lean) proves exact
agreement with a `num` leaf in the public graph. A literal occupies no
query variable slot and contributes no live use. For one binding the
[clear checker](LFRelativeChain.lean) keeps the same source and graph
readers whenever the original source parser succeeds. Otherwise it
reads the whole schedule with `parseAny`.
[`projected_file`](LFSequencePlanSound.lean)
shows that every graph projected in this second case also passes the
clear checker.

[`Certificate.query_operands`](LFRelativeChainSound.lean) recovers
the checked product and operand derivation at every application in
the concrete query. This permits a residual function type when the
instantiated domain accepts it. A missing implicit field cannot be
inserted to make the prefix fit. The [source planner](LFSequenceBuilder.lean)
uses the same query reader and retains its finite set of proof terms.

An open query may put an uppercase variable or `_` in an operand
position. [`Requested.slots`](LFRelativeSlots.lean) recovers the
left-to-right order. [`Numbered.first`](LFRelativeSlots.lean) gives a
fresh slot to each wildcard and the first occurrence of each name.
Further occurrences of a name share that slot within this query.
There are at most 256 distinct variable spellings per query,
counting `_` once.

The [matcher](LFRelativePattern.lean) walks the submitted goal.
It instantiates each successive domain with the actual operands and
checks captured terms made from user names, numerals and applications. A
[repeated capture](LFRelativeCapture.lean) must agree with the first
capture by conversion of both its type and its value. Substitution
and conversion share the remaining sequence budget. Open patterns
and captures exclude arithmetic. Queries cannot request implicit
insertion, public markers or exhaustive enumeration.

Ordinary ground goals compare exactly. A ground query on a fully
applied declared head with explicit fields can compute a whole
argument with `add` and `mul`. [`Requested.computed`](LFRelativeAnfSound.lean)
recovers the original expression and its A-normal form (ANF).
The [reader](LFRelativeRoots.lean) requires the exact temporary
definitions and references in left-to-right postorder, even when a
different expression would give the same number. [Evaluation](LFRelativeArithmetic.lean)
checks both operands and every intermediate result below `2^256`.
Only computed arguments become numerals. [`Realizes.determined`](LFRelativePattern.lean)
shows that a fixed completed signature determines the concrete goal.

[`Certificate.arithmetic`](GoldEventsArithmetic.lean) locates each
temporary at its physical line in the supplied graph. Its operands
expand using only preceding rows of that query. The operation has a
bounded value and type `nat` under the same checked definitions and
bindings as the answer. The proof term and usage flow also check at
the original source goal. For example, [a shared sum](../tests/relative.py)
can feed a product and a second field. Replacing `add 2 2` with
`mul 2 2` keeps both values but changes the required graph.
[`GoldEvents.arithmetic_sound`](GoldEventsArithmetic.lean) carries
this result through the event reader with its existing observer bound.

Only sequence rows enable lambda operands in [source types](LFRelativeSource.lean).
A group of identifiers followed by `=>`, optionally introduced by `λ`,
binds names in reverse de Bruijn order. The body inherits the enclosing
scope. A new parameter cannot head an application because it has no
declared product tags. The ordinary visibility check on the function
still requires parentheses for a lambda operand or braces at a hidden
slot. Each binder consumes one node and one level of depth. Type
formation checks even unused declarations using the expected product
for each lambda. Occurrences in an index consume no live resources.

[Relative checking](LFRelativeChain.lean) shares the formation and
application work allowance across the entire sequence. Each term
starts and ends with empty linear resources. [`Certificate.binding`](LFRelativeChainSound.lean)
recovers the prefix before a chosen root. The visible bodies are the
earlier checked source definitions and the earlier submitted bindings.
[`Certificate.query`](LFRelativeChainSound.lean)
recovers the root, flow and typed proof at each query position. Every
query uses the same completed signature. Its answers add no names
or assumptions.

A source definition may precede the first binding or occur in a
query-only file. Its syntax is `name : nat = value`, where `value` is
one bounded canonical numeral or an earlier name declared at `nat`.
[`Parsed.prior`](LFRelativeSequence.lean) locates each definition before
all binding slots. [`Certificate.declared`](LFRelativeChainSound.lean)
recovers its typing and closed usage at that prefix, even when the graph
omits it. A reference needs the exact [`def` body](LFRelativeRootsSound.lean).
The declaration consumes a slot and no event root.
[`defined_multiple`](LFRelativeSequence.lean) and
[`EventRoute.multiple`](LFRelativeJoint.lean) select linked replay
before reading evidence. Event proofs bind the original source and
graph.

For a file with a query, a fixed `%check` or multiple bindings, the
[source-only compiler](LFSequenceBuilder.lean) checks the entire prefix
before generating its menu. [`Answers.declared`](LFSequenceRowsSound.lean)
recovers the judgment even for an unused body. Earlier names keep their
declaration slots in every binding, fixed check and query. A nominal pin
to a defined name uses the proof of conversion through the actual history.
An arithmetic preimage can select a literal without identifying it with
an earlier name that unfolds to that literal. Graph projection compares
the selected terms as written.

[`previous_route`](SpineAcquireSound.lean) preserves the module snapshot
decision for single binding definitions and every prior service, even if
that service later rejects a proof. Imports retain their original loader.
Both file readers use [the same source selection](SpineFiles.lean).

Each declaration, binding, fixed `%check` and query first uses the
ordinary sort checker. If `x` is bound to `y` and `y` to `base`,
one unfolding on each side of `p x` and `p y` gives `p y` and `p base`.
A later goal `r x z` may need those types to agree when `z : p y`
and `r : (0 i : a) -> p i -> type`.

After a completed mismatch, [object formation](LFRelativeObject.lean)
can spend the remaining work checking a fully applied declared family
at `type` in the same signature. It checks each operand and compares
dependent indices by a [common reduct](LFRelativeJoin.lean). The
type is erased. The supplied proof must still close its own live usage.
Exhaustion cannot trigger another attempt. [`Classified.existing`](LFRelativeObject.lean)
preserves every successful strict sort. [`derive_exact`](LFRelativeChainSound.lean)
and `fixedAt_exact` preserve successful strict replays with their
original flows and remaining work.

In sequence types, each operand of `lt m n` or `ne m n` may be a bounded
natural literal, a declared name of type `nat` or a variable bound by
an enclosing product with domain `nat`. The [reader](LFRelativeSource.lean)
tracks the binder position across shadowing and anonymous arrows. The
[primitive products](RawSpine.lean) erase both indices. A comparison is
well formed even when false. An opaque declaration can assume `lt 2 1`,
but `decide` cannot supply that premise.

[The checker](LFRelativeConversion.lean) checks each occurrence of
`decide` against its actual expected type, even when several occurrences
share a graph leaf. For `lt 1 n` it reads the checked body of `n` from
the current prefix. Each name costs one step and must lead through
strictly earlier `nat` names to a bounded literal. Opaque names and
computed applications supply no value. [`converted_decide`](LFRelativeConversion.lean)
recovers both reads, their cost and the empty usage flow.
[`Decided.evidence`](SubjectFlow.lean) gives the corresponding closed
quantitative judgment. The enclosing application retains its own grade.

[Term checking](LFRelativeConversion.lean) keeps every successful
one-layer comparison and its remaining allowance. After a completed
mismatch, the checker can spend the remainder on a [common reduct](LFRelativeJoin.lean).
It unfolds previously checked bodies and contracts applications at
the head. It compares operands, lambda bodies and matching products
recursively, retaining the original binder grades. Each comparison
path has depth at most 256. Substitution and scans share the same work
budget, including when several references unfold the same definition.
An exhausted attempt stops. Products and kinds still require strict
formation, including the domains and codomains of written products.

#### One source plan for several goals

The [sequence planner](LFSequencePlan.lean) gives each `%synth` binding
a row, followed by one row for each supported typed `%query` in
encounter order. Each query row selects a concrete goal and its proof.
Repeated queries have separate rows. All rows use the same assignment
to the bindings.

The bindings must occupy consecutive declaration slots. A query takes
no declaration slot, so it can appear between bindings. Without queries,
the file ends in a binding or a fixed check. Checks may also separate bindings.
With queries, the file may have no bindings at all, or it may have
opaque declarations before and after the binding block.

For one final binding and no query, [selection](LFSequencePlan.lean)
first checks for an [existing single-file plan](LFRelativeRoute.lean).
`select_old` preserves every successful selection there. Otherwise the
sequence compiler may publish a one-row plan. If publication fails, the
original diagnostic still applies. The file selector shares the result
of inspecting the source with the chosen reader or writer. Search,
record checks and graph projection cannot switch layouts.

Each binding sees only the declarations before it. Each query sees the
completed signature, including any trailing declarations. A query proof
adds no name or body. The planner checks formation even for unused
declarations. Supported binding types include `nat`, nominal sorts,
saturated families with named arguments or natural literals of the
declared sorts, and nondependent products of supported types. The
[terminal ground query example](../proof/lean/README.md#terminal-ground-queries)
shows two queries constraining a single choice.

The [builder](LFSequenceBuilder.lean) uses an [operand index](LFSequenceIndex.lean)
to find candidates within the work allowance. The [row checks](LFSequenceRows.lean)
validate the final table against the original sites, including any
conditional constraints and mandatory checks. The [typing proof](LFSequenceRowsSound.lean)
uses these checks independently of the order in which the builder
offers candidates.

For bindings and ground queries, the initial row can
offer a visible name or one application of a visible name to another.
A binding can also use a one-binder eta expansion of a visible name.
Applications and eta expansions require a nondependent arrow with a
nonproduct result. Earlier answers are visible by name. The argument
type and the result type may require equalities between indices. All
such tests refer to the same selected bodies. A
[resolved index](ChoiceResolved.lean) follows earlier names until it
encounters an opaque declaration, an application or a lambda. That
declaration identifies the index. The original term stays in its row.

A ground query can also compare nested applications under the same
heads. For example, this plan admits `step` by choosing `x` for `pick`.

```no
a : type
x : a
y : a
p : a -> type
f : a -o a
step : p (f x)
%synth pick : a
%query p (f pick)
```

Each occurrence of `pick` must use that same choice. The
[matching proof](LFSequenceRowsSound.lean) combines the argument
equalities by application congruence. It never assumes that `f` is
injective. Different application heads or shapes do not match, and
the planner does not expand definitions to expose a matching shape.
This comparison adds no new forms of candidate terms.

For [open query patterns](../proof/lean/README.md#open-query-patterns),
the planner first considers proof names visible in the
completed signature. With `%query p (f X)` in the example above,
`step` supplies `x` for `X`. With `%query p X`, it supplies the whole
application `f x`. Fixed operands retain their original names. Each
`_` is independent. When repeated occurrences have identical syntax,
the [typed pattern check](LFSequenceOpen.lean) compares instantiated
domains. Each such candidate gets a share of the remaining work
allowance. A failed check prevents publication of that plan.

For a [flat fact](LFSequenceAlias.lean) over nominal sorts or `nat`,
repeated occurrences can instead name different globals of the same
sort. [`Schema.namedField_ok`](LFSequenceSchemaSound.lean) recovers
the exact declared type at each name's original address.
The planner can offer both the declared operands and the spelling
that uses each variable's first capture throughout. Wildcards keep
their own operands in both forms. Each spelling must pass its own
type and pattern checks. At most two forms per fact are considered,
regardless of arity. No intermediate combinations are enumerated.
The [checked requirements](LFSequenceAliasSound.lean) constrain
earlier bindings only when the corresponding candidate is selected.

Open queries also admit one nondependent application with a visible
head and a visible argument. The planner matches the query against
the codomain once per head. For example, `mx : p x -o q x` and
`px : p x` offer `%check (mx px) : (q x)` for `%query q X`.
An earlier `ticket : p pick` can supply the same argument when the
selected body of `pick` agrees with `x`. The terms `mx px` and
`mx ticket` keep separate positions. The flat pattern rule checks
the concrete result, including repeated captures.

Bindings, ground queries and open queries share a single argument
index. The planner builds it on demand and pays for visits to visible
candidates. For an exact domain it looks up that type and also checks
arguments whose types might change under earlier bindings. For a
domain that can itself change it checks the entire family. The
[lookup proofs](LFSequenceOptions.lean) show that every accepted
named argument to a single closed arrow occurs in the indexed
selection. Merging the visible lists in declaration order preserves
separate positions for names that resolve alike. Registration still
checks each chosen application against the original signature.

Optional additions use the budget left by the required scans and
[successful pattern checks](LFSequenceRowsSound.lean).
The application pass appends all its rows together or keeps the prior
table intact if the work or dimensions exceed the public limits.
`Applications.preserves` shows that appending alternatives keeps
every old tuple's ordinals, concrete goals, terms and obligations.

Longer [application spines](LFSequenceSpine.lean) can supply bindings,
ground queries and open queries. Each step checks the operand at
the current domain and substitutes it into the codomain. In this example,
the two admitted applications are `send x px` and `send y py`.

```no
a : type
x : a
y : a
p : a -> type
q : a -> type
px : p x
py : p y
send : (0 k : a) -> p k -o q k
%query q X
```

The first argument fixes both the next domain and the result index.
At a binding of type `p x -o q x`, the same head can stop at `send x`.
Partial applications also check the visibility of the remaining
product. The [replay proof](LFSequenceSpineSound.lean) retains the
lexical argument and uses the grade of the original binder.

After placing the earlier rows, the planner can append
[lambda expansions](LFSequenceEta.lean) of a binding's partial
application. For a nondependent residual product with two fields,
`f y`, `x => f y x` and `x z => f y x z` remain distinct choices.
`Eta.expand_size` gives the node count and depth before construction.
`Eta.peel_expand` recovers the exact prefix and expansion length
for registration. The [typing proof](LFSequenceEtaSound.lean)
preserves the prefix under added binders and consumes each fresh
variable at the declared grade. The expanded term retains all
requirements on earlier assignments. Projection checks that entire
term, and an unaffordable extension leaves the old layout intact.

For [function arguments](../proof/lean/README.md#passing-a-function),
the planner opens the instantiated domain's telescope. It reuses the
[ordinary catalog](LFRelativeCatalog.lean) over those local binders
and the visible declarations. A proposed body can be a variable, a
name or a single application using these references. The planner
closes the body over the entire telescope. For a linear or reusable
function argument, it checks that the body can cover the linear
inputs. An erased argument still needs the correct type, but its
entire usage flow is erased. For example, given `x : v`, a parameter
`(0 cb : u -o v)` permits `z => x` even though `z` is unused.
A declared type name can also fill an erased type parameter.

The [callback check](LFSequenceCallback.lean) validates each lambda
at the actual domain and checks usage at the receiving grade. The
[transport proof](LFSequenceCallbackSound.lean) preserves its local
references, types and usage when the selected earlier bodies are
installed. This pass can reference earlier bindings by name. It
does not assume a particular value for any of them. It omits
arithmetic and numeric operands inside the lambda. The call still
uses the same sequence rows, replay checks and public budget.

A later dependent domain can narrow earlier choices. The planner
charges such spines as they advance and reserves the replay cost of
each proposed term. At a terminal query, the planner can also
factor a suffix of independent operands. For example, after choosing
`red` in `send : (0 t : tag) -> stamp t -o seal t -o packet t`,
96 proofs of `stamp red` and 96 of `seal red` give 9,216 possible
calls. Two lists of 96 positions suffice for that branch. For static
counts, the planner compares their product, capped at 4,096, with
an estimate for grouped choices. For an open query, each argument
in the result can multiply the number of branches. For a ground
query, the planner estimates one such branch. Each remaining
argument adds its choices to each branch. The actual number of
feasible calls can be smaller.

When a later argument determines a subsequent domain, the planner
can group earlier choices before their count is known. The final
capacity test includes all padding positions, the source frame and
the actual gates.

The [typed replay](LFSequencePortTypingSound.lean) checks every
offered name at its own address. Alternatives share the remaining
call only if the residual type and all requests on earlier bindings
agree. Distinct requests stay in different groups, even when the
result types coincide. The [original obligations](LFSequencePortAnswers.lean)
use the selected proof term and the same history of earlier bindings.

For each operand position the [layout](ChoicePortLayout.lean)
gives each branch a consecutive range. One [observation](ChoicePortSound.lean)
ties the selected range to the branch's original ordinal. A branch
without that operand has just one padding position. [`Problem.complete_draw`](LFSequencePortSound.lean)
and [`Target.complete_ports`](LFSequencePlanSound.lean) recover a
checked record for every represented combination. Projection checks
the exact goal, fixed prefix and operands, including non-first
positions. The flat expansion skips known products above 4,095.
The planner covers otherwise empty sites before widening
already covered ones. A widening that exceeds the work or layout
limits leaves the previous table intact.

Two natural literals match by exact value. For `fact : p 1 2`, the
pattern `%query p 1 X` can select `%check fact : (p 1 2)`. For a
[binding of type `nat`](../proof/lean/README.md#choosing-a-natural-index),
the planner can offer numerals from earlier fact types. It scans
application trees of user names and bounded naturals, skipping products,
definition bodies and later declarations.

A direct ground query such as `%query lt n 3` can also supply `0`, `1`
and `2` for that binding. [`Numerals.admitted_iff`](LFSequenceLiteralSource.lean)
requires an upper bound and intersects all direct strict bounds with
literal endpoints on that same slot. The planner [appends missing
values](LFSequenceBuilder.lean) within the work and layout limits. It
keeps existing choices and still checks each query proof.

For [strict comparisons between bindings](LFSequencePropagation.lean),
the planner orders the acyclic part of the graph by incoming edges.
It raises lower bounds along the edges and lowers upper bounds in
reverse order. Each transfer rechecks the source query and both
natural slots. A cycle can block transfers, but does not refute a
query or affect disconnected components. The planner reserves work
for the graph and the sum of the proposed widths before enumerating
the values of each slot separately.

[`Numerals.path_of_admitted`](LFSequencePropagationSound.lean)
traces each new upper bound to a public literal comparison through
a nonempty path of strictly increasing ranks. A path of length `d`
to a bound `h` justifies only values `n` with `n + d < h`.
`Numerals.conservative` shows that values satisfying every numeric
comparison still fit the propagated bounds. A caller can use
named hypotheses to discharge comparisons outside those bounds
because previous choices and their original ordinals remain available.

A [fixed source check](LFSequenceFixed.lean) can
propose the least natural satisfying a direct `lt` decision, or the
exact index from the named proof of a unary family application.
[`Problem.prior_num`](LFSequenceLiteralSource.lean) distinguishes this
source from an earlier fact or a public query bound. For the latter,
[`Target.literal_source`](LFSequenceLiteralOpening.lean) recovers the
comparison at its original query position in the opened goals.

For a fixed `lt` decision on two distinct natural bindings,
[endpoint proposals](LFSequenceEndpoints.lean) use both original
slots and the declaration count at that check. The pass follows
strict edges and literal bounds from mandatory decisions. It tries
at most one new value per participating slot, the first gap from
its lower endpoint. [`Numerals.Gap`](LFSequenceLiteralSource.lean)
identifies the source comparison and an earlier checked fact for
every skipped literal. It requires that no earlier fact supplies
the proposed value.

Each scan needs at most one more probe than the number of indexed
values, capped at 4,096. The planner reserves for both construction
and registration, then charges for replay and for translating old
ranks. [`Fixed.merge_keeps`](LFSequenceUnionSound.lean)
preserves previously admitted tuples at their new ranks.
An unsuccessful widening keeps the original layout. These
proposals establish no completeness claim about natural numbers.

A [terminal query decision](LFSequenceQueryEndpoint.lean), including
one inside an application, can suggest one gap per operand even
without a finite upper bound. [`Numerals.QueryGap`](LFSequenceLiteralSource.lean)
ties the guard to a registered proof candidate at that query site.
[`Endpoints.query_offered`](LFSequenceQueryEndpointSound.lean) traces
the floor to public bounds and the guard. Each skipped value has
an earlier fact or an explicit exclusion. The scan allows one probe
per distinct indexed literal and query plus one, capped at 4,096.
A binary comparison can also probe the first operand to set the
second operand’s bound or exclusion. The guard applies only to
the proof branch that uses it.

Fixed checks add no graph roots. The builder uses the binding prefix
visible to the last check. Later bindings and query rows add no digits.
It bounds the product of the row widths at 4,095 before replay and
reserves work for each tuple. [`Fixed.mask_at`](LFSequenceFixedSound.lean)
links each rank to replay at the original declaration stops.
[`Problem.cleared`](LFSequenceRowsSound.lean) proves formation, typing
and closed usage with exactly the bodies in scope at each check.

The [joint selector](ChoiceJoint.lean) checks whether the accepted
tuples factor into independent row tests. Otherwise an auxiliary
row normally selects the rank of the full tuple. If that table
alone exceeds capacity, the [fallback](ChoiceBlocks.lean) groups
positions in each row by their outcomes across all other digits.
The [checker](ChoiceBlocksSound.lean) compares the compressed answer
with every bit of the funded mask. Each accepted group combination
gets one auxiliary position. In all three cases the
[exactness proof](ChoiceJointSound.lean) preserves every original
ordinal. If an optional widening exceeds capacity the builder can
use a smaller funded table. Widening also leaves less replay work
per tuple. If any outcome remains unknown, the builder can use its
reserved grants to check earlier tables instead of proposing new
endpoints. The [builder](LFSequenceBuilder.lean) can combine the
positive results of those replays. It first checks that each earlier
binding term still occupies its original position in the corresponding
column. [`Fixed.merge_iff`](LFSequenceUnionSound.lean) characterizes the
union after translating ranks. [`Fixed.Funded.origin`](LFSequenceUnionSound.lean)
ties every positive to the same tuple of terms under the same schedule
and declaration prefix. A combined table retains incomplete coverage.

At most two [structural comparisons](LFSequenceUnion.lean) can run.
Each has a separate `LFRelative.allowance` for scanning the masks,
translating ranks, comparing binding columns and factoring the result.
[`Fixed.syntax_paid`](LFSequenceUnionSound.lean) accounts for two visits
per syntax node of each earlier term, including repeated occurrences.
This allowance funds no proof replay. If the comparison or the combined
layout fails, the earlier checked table remains available. When no
tuple passes and one remains unresolved, publication stops with an
incomplete result.

If the visible product exceeds 4,095 and the usual layouts fail,
the builder can spend the unused replay grant on individual choices.
[`Fixed.runOne`](LFSequenceFixed.lean) installs one body wherever its
declaration is in scope. It pays for the original prefix, independent
goal formation and replay at each check. [`FixedAt.extend_classified`](LFSequenceHistory.lean)
preserves the same proof and usage when other bodies become available.
The first row with a successful choice can constrain its original
ordinals. Coverage stays incomplete. If every row needs help from
another binding, this pass cannot publish a plan.

For a literal in an application, [`Target.operand_source`](LFSequenceLiteralOpening.lean)
also allows the goal written at that very site. Thus
`mk : (0 i : nat) -> p i` can supply `mk 37` at `%query p 37` without
an earlier occurrence of `37`. The planner reads the source pattern
before filling its variables. [`Target.projected_operands`](LFSequenceLiteralOpening.lean)
gives the same guarantee for the exact terms in a supplied graph.

A [bounded argument](LFSequenceBounds.lean) can also come from a
strict upper bound in the applied part of the same declaration.
For `(0 j : nat) -> lt j 3 -> p j`, a call can use `0`, `1` or `2`.
The planner follows the binder index past intervening fields and
intersects the direct strict bounds on each slot. It checks the
combined widths against 4,095 and charges for the whole expansion
before allocating any interval. The extra pass preserves earlier
names, supplied literals and named comparison proofs. Registration
independently checks the source of each new operand. The
[provenance proof](LFSequenceLiteralSource.lean) locates the actual
natural slot and its later comparison in the checked declaration.

A [template](LFSequenceTemplate.lean) can keep a literal fixed between
varying arguments. For `send : a -> (0 k : nat) -> b k -> p k` at
`%query p 37`, a call `send x 37 y` can vary both `x : a` and
`y : b 37`. The middle position has a single choice. Changing the
names preserves [every literal](LFSequencePortAnswers.lean). If
`n` unfolds to `37`, `mk n` and `mk 37` still give different records.

A [flat family comparison](LFSequenceNumeral.lean) can require a
selected binding to resolve to the numeral at the corresponding
operand of a named proof's type. For example, `one : p 1` can
discharge `%query p n` if `n` resolves to `1`. Names and numbers have
disjoint selector keys. The plan retains the original goal and
term. These checks do not search an integer interval or solve
arithmetic equations.

For [computed indices](../proof/lean/README.md#computing-two-indices-from-one-binding),
the [planner](LFSequencePreimage.lean) inverts each computed field
against a matching named fact. Each step removes a literal on
either side of `add` or a positive literal on either side of `mul`.
Subtraction must stay natural and division must be exact.
[`Numerals.Inverted`](LFSequenceLiteralSource.lean) ties a proposal to
its query, fact, field and natural binding. Each proof choice
activates its own equalities. [`Problem.requested_read`](LFSequenceRowsSound.lean)
follows the selected earlier bodies to the required numeral.
[`Preimage.claim_ok`](LFSequencePreimageSound.lean) then recovers the
whole computation under that assignment. Equal results from
different proof names remain distinct choices.

Checking the type of a ground query can require one binding to
equal an opaque name. For example, given `r : (0 i : a) -> p i -> type`
and `py : p y`, the goal `r item py` requires `item` to resolve to `y`.
The planner keeps the direct choice. With room and work left, it can
also offer an earlier binding as the body of `item`. Selecting that
candidate adds an equality on the earlier binding's resolved value.

[The formation proof](LFSequencePins.lean) replaces each direct
unfolding used to check the query with a path through the actual
selected bodies. The term, grades and operands remain unchanged.
This extension checks the original saturated family application at
`type`. Opaque declarations and binding goals in this plan still
use strict formation.

The plan stores local equalities and their auxiliary positions,
without a table of complete answers. Only the binding block supplies
definitions for index conversion. Publication runs no witness search.
Formation and candidate discovery share the relative work allowance.
Bindings and queries together have at most 4,095 rows. Auxiliaries,
arithmetic and the public source frame all have to fit the final limits
of 4,096 slots and 16,384 gates.

The compiler selects the wider table when public capacity permits.
If the additional repeated-variable forms do not fit, it keeps the
original alternatives. The direct table remains available at its
previous limits. It requires exact argument types and matches an
earlier name in the goal against the immediate body selected for it.
A failed assignment or graph cannot trigger a different table. [`Target.direct_graph`](LFSequencePlanSound.lean)
shows how the wider table preserves a direct graph, even if inserted
choices move its ordinals. For a resolved table, [`Target.restricted_port_graph`](LFSequencePlanSound.lean)
also preserves a graph selected from a filtered set of candidates.
The containing table may reindex its branch, but every operand keeps
its exact position within that branch.

[`Target.guarded_graph`](LFSequencePlanSound.lean) also handles comparisons,
function observations and fixed source checks. For the joint check mask,
`Tier.Wide` recovers the selected occurrences in the original rows. The
lookup uses the original widths through the last binding visible to any
check. Later choices do not enter that index.
Filtering never reallocates checking fuel. For a single binding,
`Tier.wide_single` proves agreement with the flag at its original position.
Regenerate records and proofs if the public plan changes.

After table selection, [publication](LFSequenceTape.lean) can use a
smaller physical plan for the same logical choices. The frame still
binds the original source. If the packed plan fails the slot limit or
its rendered text fails to decode, publication tries the original
layout. [`Target.preserved`](LFSequencePlanSound.lean) proves that every
previously admissible table retains exactly its domain of supplied
graphs. Record words can change. [`Target.restored`](LFSequencePlanSound.lean)
recovers the complete original ordinal vector from a checked record
and re-encodes it to those same words.

[`Target.answers`](LFSequencePlanSound.lean) recovers the selected
goals and proof terms in order from any accepted record.
[`Answers.binding` and `Answers.query`](LFSequenceRowsSound.lean)
give typing and empty residual usage at the corresponding declaration
prefix or the completed signature. The [caller](LFSequenceCaller.lean)
reads back both lists. [`Target.displayed_query`](LFSequenceCallerSound.lean)
identifies the two operands on each emitted `%check` line with the
selected judgment and proves that its goal realizes the source pattern.
[`Target.supplied`](LFSequencePlanSound.lean) authenticates a projected
graph and identifies every decoded goal and proof term with its submitted
root. Selecting `lift token` and selecting `mx px` remain distinct even
if the former unfolds to the latter.

[`Target.logical_iff`](LFSequencePlanSound.lean) equates existence of
a checked physical record with feasibility of the logical table.
Only discovery searches that table. Publication and verification
do not run the choice solver.

For eligible comparisons, the [dispatcher](LFSequenceDispatch.lean)
can instead publish natural values directly as 256-bit words. The
[layout](LFSequencePayload.lean) requires consecutive natural bindings,
each mentioned in a ground `lt` or `ne` query or fixed check. It excludes
source definitions, opaque naturals and functions producing naturals or
comparison proofs. [Readback](LFSequenceAssignment.lean) preserves the
choice of a numeral or an earlier name and the exact proof of each query.
The same numeric value can have several such callers.

[`supported_iff`](GoldSequenceAdmission.lean) proves that, at this width,
the public preflight agrees with padded admission on the decoded plan.
If publication fails, the original compiler runs on the same parsed
schedule. Once published, only that plan can accept a graph.
The graph-free writer can propose values from a finite menu or try
a direct assignment. A failed proposal leaves feasibility open.

A successfully published finite choice table meets the search preflight.
If the default selector finishes within its fuel limit,
[`Target.solve_iff`](GoldSequenceSearch.lean) shows that the solver
returns an encoded record exactly when the framed plan has a checked
assignment. [`Target.represented_iff`](GoldSequenceSearch.lean) equates
feasibility with the existence of choices satisfying the selected tier.
The proof-only `solveAt` agrees with the public solver's successful
results at 1,000,000 units. `solveAt_total` gives a finite sufficient
allowance for each compiled target. It can exceed the default.

For a file decoding to that target's source, the same non-exhaustion
condition makes [job preparation](GoldSequenceSearch.lean) for
`--prove-gold-spine` without a graph equivalent to feasibility in
either mode. Issuing a proof still requires the writer to run
successfully. In particular the sampler can refuse.

Completeness is relative to these rows and constraints. Arithmetic
queries and `%query all` are outside this fragment. A graph can pass
`--verify-relative` yet use a proof term or a concrete goal that no row
offers. For example, conversion can justify a repeated variable in the
graph when its two occurrences use different names. A projection refusal
says nothing about other callers. Exhaustion leaves feasibility unresolved.
Even inconsistency of the finite plan only excludes its
represented choices. A source or forced row may already determine a witness.

The following absence and model tests apply to the original
single-goal judgment.

#### When no relative proof can check

With no user declarations, [`no_closed_void`](LFRelativeAbsence.lean)
rules out every raw term at `void` or its expansion `(0 a : type. a)`.
The same conclusion holds when the signature declares only sorts and
families. The [graph and file results](LFRelativeAbsence.lean) use the
ordinary checker, without a model or the additional test below.

More generally, mark any set of user families as empty at every index.
Each declaration must end in `type`, `nat`, `int` or an unmarked user
family, or require an argument of a marked family or the empty type.
Under that condition every marked family and both forms of `void`
are uninhabited in this checker. This gives a sufficient condition for
the relative fragment and makes no general consistency claim about Rust LF.

Try `no-lean --spine-proof cycle.no` with this file.

```no
a : type
b : type
f : a -o b
g : b -o a
deny : a -o void
%synth fail : void
```

Mark both `a` and `b`. No finite derivation supplies the first input
to the cycle. Both `--spine-proof SOURCE` and `--spine-values SOURCE` report
`no inhabitant in the relative LF checker`. Adding `seed : a` before
`%synth` gives the proof `deny seed`.

The [diagnostic](LFRelativeDiagnosticSound.lean) runs only after
successful relative parsing and formation when no planner produces
a target. A [sparse agenda](LFRelativeAgenda.lean) proposes a marking
from the declarations and the goal's outer binder types.
[Validation](LFRelativeRefute.lean) checks the original types before
[excluding every graph](GoldRelativeDiagnostic.lean). The
[reference closure](LFRelativeClosure.lean) finds the greatest marking
whenever this criterion can succeed. Unsupported input or exhaustion
alone proves nothing. Supplying a graph or record skips the diagnostic.

[LFRelativeProductivity.lean](LFRelativeProductivity.lean) checks a
weaker family test for [ordinary synthesis](../src/synth/ports.rs).
Every declaration and outer hypothesis participates. Rigid explicit
arrows keep their nonprimitive premises. Hidden, erased or higher-order
arguments can instead make the result a fact. Indices and linear use
are ignored, numeric types are always available, and extra seeds can
represent comparisons. An unknown result prevents a negative answer.
`productive` places every successful relative LF spine check in the
projected closure. `refuted` excludes every graph in that checker.
Applying this to the Rust search assumes matching rigid heads, producer
coverage, eligibility and complete propagation. Class synthesis and
arbitrary LF proofs are outside this result.

#### What follows in a model

[LFRelative.relative](LFRelativeMeaning.lean) proves that if
`verifySorted src dag` succeeds, the goal is inhabited in every
[model](LFRelativeModel.lean) satisfying the declarations.
`--verify-relative` stops at the certificate above. The
[additional test](LFRelativeSorted.lean) in Lean restricts conversions
and the arguments used as dependent indices.

Distinct nominal sorts have disjoint sets of values. Both
[receipt proofs](../LF.md#checking-a-proof-relative-to-declarations)
pass the extra test. Widening `coins` maps a natural to the corresponding
integer. For each station and ticket there exists a receipt for that
station. The model leaves open how `pay` computes it.

With `next : station -o station` and `issue : (0 s : station) -> ticket s`,
the CLI accepts `issue (next home)` at `ticket (next home)`.
`verifySorted` excludes this proof. The type of `next` guarantees some
output but does not identify a particular station for the dependent index.

**What must I show about `next`?** In Lean, select its declaration
with `m`, a Boolean function on zero-based user declaration slots.
If `verifyWith m src dag` succeeds, [`relativeWith`](LFRelativeMeaning.lean)
gives inhabitation in any model satisfying both the declarations and
[`Actions m`](LFRelativeActions.lean).
For each selected function, the model's designated result must belong
to the declared output type at every admissible input, including each
stage of a curried call. For `next`, this means its chosen output on
each station must itself be a station. No choice of globals supplies
this premise for an arbitrary local function.

The [examples](LFRelativeActionExamples.lean) give a model where
`next` returns its input and a countermodel satisfying every other
premise with no ticket at `next home`. To rule out vacuity for your
own signature, you still need to exhibit a model satisfying the premises.

An assumption `bad : void` leaves no valid model, making the implication
vacuous. Even with a model, an [assumed rule](LFRelativeExamples.lean)
that proves every predicate at a token's index forces all such tokens
to be absent. Choose the constantly false predicate. In the receipt
example, `pass : ticket home` requires a ticket at `home`.
These declarations satisfy [`Supports`](LFRelativeExamples.lean)
with populated families, giving a model with two stations.

#### Plans for relative LF proofs

For a single file the [selector](LFRelativeRoute.lean) keeps any plan
returned by `Applications.target`, including its projection and link
checks. Only if that planner returns no target does it try the relative
signature. A rejected graph or proof cannot change the route. For either
relative plan the [public suffix](LFRelativeRouteSound.lean) recovers
the exact source bytes and whether the file uses literate syntax.

The application planner introduces the goal's outer lambdas. Each [branch](LFRelativeCatalog.lean)
applies one declared object or `of_nat` to all its arguments. Operands
can be locals, globals, primitives or a unary call `f x` on such names
when its result type ignores its input. The planner can widen a
natural to an integer, including the result of such a call. With
`inc : nat -o nat`,
the [receipt example](../LF.md#one-plan-for-both-receipt-proofs)
can pass `inc coins` to `pay`. The deeper `inc (inc coins)` passes
`--verify-relative` but falls outside these alternatives.

The planner specializes a branch at an argument only when a later
domain or the result depends on it. A [rigid result](LFRelativeForced.lean)
can force a choice. For `receipt s`, another station of the right sort
cannot replace `s`. When an erased family heads the result, the planner
can form both a constant motive and one that [abstracts](LFRelativeAbstract.lean)
the matching variables, global atoms and `nat` from the goal.

A local or declared family in an erased position can share a row
with its [full eta expansion](LFRelativeEta.lean). The expansion must
fit the depth limit and every use in later types must supply all the
family's arguments. Both expressions are checked separately and remain
distinct choices. Beta reduction at those uses suffices for agreement.
This gives no general eta rule.

Independent arguments, **erased or live**, each get a row of checked
alternatives. The [equations](LFRelativeSelect.lean) select one branch
and make each row sum to its branch bit. This covers repeated
[choices](../tests/spine.py) without enumerating their Cartesian
product. Erased choices consume no linear inputs. Reusable arguments
cannot capture outer linear inputs. The [planner](LFRelativeSupport.lean)
discards a branch if no argument can read a linear input or two rows
must both read it. [Call.accounting](LFRelativeCall.lean) proves that
the usage check succeeds exactly when the selected operands together
read each linear input once.

[Target.represented](LFRelativeTapeSound.lean) equates existence of an
accepted record with existence of a well-typed caller among these
choices satisfying the usage check. It covers only generated choices.
A [graph link](LFRelativeOpening.lean) additionally requires direct
verification and recovers the exact decoded term, including erased
arguments. The [size and depth bounds](LFRelativeEnvelope.lean) take
separate maxima before filtering by linear use. A represented term
can exceed the graph depth limit of 256. A supplied graph must also
meet the separate byte and work limits.

The receipt plan also passes [`uniformSorted`](LFRelativeTapeMeaning.lean).
This sufficient condition on the alternatives implies `sorted` for
every term they generate. The [model theorem](#what-follows-in-a-model)
therefore applies to every accepted record for this plan. The CLI
does not run this additional check.

Candidate generation and branch checking each have the same work
allowance as the direct checker. A [type mismatch](LFRelativeBounds.lean)
skips a candidate and still costs work. Exhausting the allowance
stops planning and leaves inhabitation open. The 256-bit plan must fit
4,096 slots, 16,384 gates and 256 KiB of text. [Select.admission](LFRelativeLimits.lean)
gives a zero cap for padded proofs independently of whether any
assignment satisfies the plan.

#### Closed rule trees

If the application planner cannot build a target, Lean can still plan
a [nested call](../LF.md#recovering-a-nested-caller). Every declaration
must be a type name or an [object rule](LFGroundRules.lean) with
nondependent arguments. The argument types, result and closed goal
must each be a declared type name or `void`. An object with no arguments
is a fact. The [typing proof](LFGroundRulesSound.lean) preserves argument
order and grades, including erased arguments.

[Productive heights](LFGroundLevels.lean) start at one for a fact.
Applying a rule adds one to the maximum height of its children. A
cycle alone cannot start a derivation. At the least possible goal
height, the [site table](LFGroundForest.lean) includes every rule
that fits the remaining height. A shorter branch can therefore take
extra steps alongside a deeper sibling. Exclusive rules at one site
share child positions by type and occurrence number. Repeated
arguments of one rule always have independent positions.

Each site receives exactly one [activation](LFGroundActive.lean),
from its parent or from its own OFF choice. The root has a fixed
request. These addresses are internal to the plan. The compiler
charges one work unit per candidate rule plus its arity at each site
against 32,768 × 256 units. Expansion stops at LF depth 256 or if
the selector would exceed 4,096 wires or 16,384 read occurrences.
The final plan must also fit the limits above. Failure leaves the
question open.

[Ground.Target.represented](LFGroundTapeSound.lean) covers exactly
the trees within this height, without listing combinations of sibling
choices. The [source solver](LFGroundLink.lean) picks the first viable
rule in declaration order at each active site. The [graph link](LFGroundLinkSound.lean)
checks a supplied graph and recovers its actual term. A closed plan
already entails inhabitation relative to these assumptions, so Gold
verification is redundant for existence here.

#### Linear inputs in rule trees

A [goal with linear parameters](../LF.md#requiring-both-readings)
can take an atomic input or a [first-order function](../LF.md#calling-a-linear-function).
Each outer binder has grade one. A local function takes any number
of nondependent atomic arguments, each with its own grade and
visibility. It must be fully applied. The [rule grammar](LFGroundOpenRules.lean)
allows neither passing a function as an operand nor partial application.

The [planner](LFGroundProduct.lean) distinguishes live, erased and
reusable contexts. A live call charges the function input itself and
accounts for each argument at its own grade. Erasing an
argument suppresses all charges within it. A reusable argument can
mention a linear input only under erasure. The [input addresses](LFGroundCharges.lean)
follow the activation addresses. [Replay](LFGroundOpenUsage.lean)
proves that charging each input exactly once is equivalent to the LF
usage check on the reconstructed caller.

The shortest tree can leave an input unused. For `L` inputs and `M`
distinct result keys (type and context) in the expanded rules, any
finite successful rule tree has a [representative](LFGroundPump.lean)
with the same ordered input charges and height at most `(L+1) × M`.
Along one path, revisiting the same key without losing any charges
allows that part of the path to be shortened.

[Sizing](LFGroundSizing.lean) counts shared positions by height before
building the forest. The layers share a budget of 32,768 × 256 work
units. The public height `H` can be smaller than the bound to fit
the selector and the LF depth limit, including the outer lambdas.
The [actual table](LFGroundPlantSound.lean) and plan must still pass
their own checks. [Ground.Target.represented_calls](LFGroundTapeSound.lean)
covers exactly the [source calls](LFGroundOpenUsage.lean) through `H`
that pass LF checking and usage under the original declarations.
Each fully applied rule counts once toward this height, regardless
of arity. The graph depth limit still counts individual applications.

For source-only search, a [bottom-up pass](LFGroundCounts.lean)
keeps a smallest active subtree for each attainable count of live
inputs up to `L`. It tries distinct local names when rebuilding the
tree and fills the inactive positions. Counts alone cannot tell two
inputs of one type from inputs of different types. The [assignment
check](LFExactDispatch.lean) must accept the original positions and
linear addresses.

If the root lacks an entry for `L`, the pass uses the work reserved
for reconstruction to [check the linear inputs](LFExactHall.lean).
It counts the most linear addresses each site can cover in a single
choice. If these maxima sum to less than `L`, the chart has no solution.
Otherwise a failed proposal leaves the remaining budget for exact
cover. The pass can spend at most one eighth of the standard allowance.
Explicit graphs and records bypass search.

A plan alone no longer implies a solution. A completed negative
search excludes every such call. When `H` reaches the bound,
`Ground.Target.full_calls` extends that conclusion to all finite
heights. It does not rule out proofs outside the rule grammar, or
promise exact readback of callers taller than the plan.

#### Searching a relative LF plan

The [receipt example](../LF.md#one-plan-for-both-receipt-proofs) can
start from the source alone. `--spine-values SOURCE` prints one full
`$values` record. The [search](LFRelativeSearch.lean) uses the same
public selection as a graph link.

For an [ordinary plan](../LF.md#reusing-an-ordinary-application-plan),
the [producer](LFProducerBridge.lean) keeps any successful proposal
from the closed or linear-input rule grammar. On a miss it can search
the selected [Core application rule](RoutingProposal.lean). At each
node it keeps one recipe per attainable count vector, with a coordinate
for each distinct linear type in scope. A linear argument combines
demands. A reusable argument must consume no incoming linear binders.
A linear lambda discharges one use of its own type. Only the chosen
recipe gets concrete binder addresses, innermost first.

The search charges combinations before visiting them. A successful
relative preflight keeps the [existing bridge](LFProducerBridgeSound.lean)
and its [declaration names](LFProducerNames.lean). Outside that grammar,
a declaration-only Core header with atoms, visible products of grade
one or many, and additive pairs can use the selected rule directly.
The compact permutation compiler retains its existing scope.

For an ordinary mixed plan, [mixed_solved](LFRelativeSearchSound.lean)
proves that the selected plan has a source-only opening. An earlier
successful bridge proposal keeps priority. Otherwise the compiler's
[retained assignment](ApplicationAssignment.lean) supplies checked
indexed evidence and maps back to the same words. This result needs
neither graph reconstruction nor a printable term.

For these ordinary single-file indexed plans, [plain writer preparation](IndexedAdmission.lean)
always succeeds from source. With a supplied graph it succeeds exactly
when that graph projects. Padded mode keeps the original plan at cap
zero. Otherwise the [lowered layout](LimbCompiler.lean) must round-trip
through the plan reader. A [sufficient condition](IndexedWidths.lean)
for cap zero is that every fixed multiplication output is below `2^120`
and every fixed addition output below `2^248`. This permits 120 linear
addresses per permutation block and `2^248` alternatives per choice
row. The proof bounds byte-rounded inputs and the widths of replayed
partial sums separately.

For [swap](../examples/swap.no), the [Core caller](CoreCaller.lean)
uses the original object slots. The producer opens a bounded graph
and checks the full [evidence](CoreCallerSound.lean), including the
application domains and the opposite component of each projection.
The record reader starts from the checked cells and requires the graph
to reopen exactly those words. The [printer](CoreCallerText.lean)
resolves its output again under the original header.
[`ordinary_unique`](LFRelativeProofSound.lean) shows that identical
displayed callers on this route imply identical assignment words.

For [dependent](../examples/dependent.no), [push](../examples/push.no)
and [route](../examples/route.no), the [indexed reader](IndexedCaller.lean)
maps the separate natural, type and object ranks back to one telescope.
The relative reader keeps priority when it recovers a term. Otherwise
a mixed plan can display the supplied full or compact record using the
original declaration header. [Reopening](IndexedCallerSound.lean) checks
the exact words and the annotations selected by the graph checker.
The shared printer follows declared visibility for natural and type
arguments. `atTy_exact` recovers a local type variable or a source atom
through `IndexEvents.readTy`. `Origin.named` locates every recovered
rigid type in the original atom table. Its first slot denotes `nat`,
so an embedded Core atom zero cannot occupy it. Family applications
and compound types as erased type arguments remain outside this reader.

On a data-free indexed header, a declaration with the goal's complete
normalized type can also stand for the bare head or a forwarding
prefix. [PlanPrefix](PlanPrefix.lean) constructs the actual mixed
variables in source order. It checks each prefix through the graph
annotator, the indexed type checker and quantitative replay. The
printer preserves explicitly supplied arguments. With a rigid result
and the same remaining product count, it can stop before an implicit
binder that the expected type reserves.

The original [placement](PlanTree.lean) supplies a lazy second view
of the same choices. [Permutation digits](PermutationDigits.lean)
rank the remaining matching addresses at each occurrence, independently
in both arms of an additive pair. The existing [tagged sum](PlanRow.lean)
separates the old family from proper prefixes by introduction count.
[`retained`](PlanTree.lean) preserves publication or selects an extension.
[`Program.Extension.represented`](PlanTreeAssignment.lean) characterizes
the checked records of that extension exactly by the old proofs and the
newly checked prefixes. It does not require the two layouts to encode
any caller with the same words.

Each prefix of length `k` has graph depth `2*k + 1`, at most 256.
[Preflight](PlanPrefix.lean) budgets the signature and operand stacks
across all matching declarations and includes duplicate checks, with
an aggregate allowance of `32768 * 256`. A packed sum must fit one
256-bit ordinal. For example, 57 identical inputs can have all `57!`
orders and the direct prefixes in one row. At 58 inputs, the orders
alone exceed that radix. The planner can still use the original
permutation block without enumerating the orders.

`natural_exact` and `atNat_exact` recover the
ordered variable, numeral, addition and multiplication trees through
`IndexEvents.readIx`. Each occurrence includes both applications of a
binary primitive and its head. The syntax reader checks closed
intermediates before accepting an expression. The planner counts an
index as a field of `atNat`, with its own size and height bounds.
The expanded graph and display each have separate syntax limits.
Display can still decline data eliminators, motives and ambiguous
partial applications.
A linked assignment can therefore exist without a printable caller.
This does not extend `--verify-relative` or close opaque assumptions.

[Allocation](RoutingAllocation.lean) consumes the innermost requested
binders of each type. Two recipes with the same demand leave the
[identical concrete addresses](RoutingDemand.lean) available, given
enough inputs and fuel for each. This uses distinct tokens. The initial
list is empty, a linear lambda pushes a fresh binder level and each
operand can only remove tokens. For an additive pair,
[`agree_ordered`](RoutingProposal.lean) matches equal demands in left
order, choosing the first matching right recipe. Both sides then
return the same remaining tokens.

A successful [gather](RoutingRetention.lean) retains every feasible
demand vector. [`compiler_covered`](RoutingCoverage.lean) starts from
any accepted record whose decoded caller uses only variables, lambdas,
applications, pairs and projections. Its actual linear footprint gives
a feasible vector, so gathering must return a first root if it finishes.
A [recovered Core record](RoutingRecovered.lean) already supplies the
syntax condition. If the remaining fuel covers that first recipe,
[`checked_root`](RoutingUsage.lean) gives a proposal with checked Core
typing and linear usage.

[The selected rule's inverse](RoutingResult.lean) produces assignment
words for every successful Core proposal. The public plan checks those
words and decodes the same annotated term. [Read bounds](ApplicationReadBounds.lean)
come from the measured depth for linear binders and the plan's own
maximum ordinal for each nontrivial reusable read. The inverse checks
application domains and projection types before choosing between arms.
This keeps an earlier arm with mismatched annotations from hiding a
later match.

Every proposal for a supported visible Core target [projects and
recovers](CoreGraphOpen.lean) with the same annotations. The compiler's
[search and depth checks](CoreGraphBound.lean) bound the caller at
16,384 occurrences and depth 256. The [walk](CoreGraphWalk.lean)
therefore fits the graph budget. The [source graph](CoreGraphCode.lean)
and its [annotation](CoreGraphAnnotation.lean) preserve the term in
the original header.

When relative preflight declines and this route is selected,
`covered_values` starts from any checked record in the fragment above.
If gathering finishes and there is enough fuel for the first recipe,
`--spine-values SOURCE` succeeds. The proposal may differ from the
supplied caller. Printing the term as LF text has a separate byte limit.

For an explicit record only the source preflight and the record’s own
checks are needed. [Readback](LFProducerRecoverySound.lean) handles
object variables, lambdas and applications. It can recover a use of a
local function such as the first argument of
[exchange](../examples/exchange.no) without constructing a rule tree.

For each application branch the [solver](LFExactSearch.lean) treats the choices
as an exact cover. Each alternative covers its argument position and
the linear inputs it reads. A solution covers every position and every
linear input exactly once. In [the ledger](../examples/ledger.lno),
one operand can use both an adjustment and an amount. Alternatives
with the same ordered list of reads at one position cover the same
columns. Search can try just one while the plan still distinguishes them.

For [bipartite matching](LFExactMatch.lean), the solver first sets
aside the linear inputs shared by every choice at a position. If the
choices are `f x` and `f y` with all three names linear, both consume
`f`. The solver reserves `f` once and matches the position to `x` or `y`.

Matching applies when each choice has at most one remaining read and
no choice reads an input twice. A position can stay unmatched if a
choice has no remaining reads. Earlier matches can move to make room.
Other branches use the general exact cover search.

For example, suppose the choices for an entry are `empty` and
`file i` for any linear integer `i`. A natural can fill an integer
position by widening, but `file (of_nat n)` falls outside the
[generated calls](#plans-for-relative-lf-proofs). Ten linear naturals
need at least ten integer positions. Moving a linear integer from one
of those positions to an entry can free a place for a natural.

The [dispatcher](LFExactDispatch.lean) checks proposed assignments
against the original alternatives. To rule out a branch, it checks
[usage bounds](LFExactHall.lean) for all inputs or a proposed subset.
If a proposal fails its check, exact cover search continues within
the remaining budget.

The search shares 32,768 × 256 work units across branches, including
setup and scans of the remaining alternatives. The diagnostic
`relative LF application search budget exhausted` leaves existence
open. A [completed negative result](LFRelativeSolveSound.lean),
`no permitted relative LF application satisfies the linear usage constraints`,
rules out every record for this plan. Consider the following source.

```no
ledger : type
merge : nat -o nat -o nat
post : int -o ledger
%synth close : nat -o nat -o ledger
```

The plan can supply either widened input to `post`, leaving the other
unused. Yet `close = x y => post (merge x y)` checks as a relative LF
graph. The binary operand lies outside this plan, so the result is
weaker than [excluding every graph](#when-no-relative-proof-can-check).

`--spine-proof SOURCE` prints the selected caller.
`--spine-proof RECORD SOURCE` [checks](LFRelativeProof.lean) a full
`$values` or compact `$boundary` record (at most 1 MiB) without
searching. [Target.renderedCaller](LFRelativeReadbackSound.lean)
shows that Lean reads back the exact decoded term, including erased
choices, implicit arguments, lambdas and `of_nat`. Binder names follow
lexical depth. On a fixed symbolic or ground plan, identical output
implies identical assignment words. The original spelling and graph
sharing may differ.

The [arity check](LFRelativeArity.lean) covers a trailing implicit
binder where the caller expects an explicit function. For the
[bare family](../LF.md#passing-a-function-with-implicit-parameters)
`tag`, the result is rigid and every remaining parameter is needed.
`room_stable` and `no_insertion` prove that inserting even one argument
would leave too few parameters after substitution and the relative
checker's conversion step.
For a local function such as `k`, `ambient_no_insertion` applies when
the result refers to a goal binder outside the function's entire
parameter list.

Display can still fail for a checked record. If it selects the bare
`any : {0 a : type} -> a` where an explicit function is expected,
printing `any` could insert the function type as an argument. The
[printer](LFRelativeReadback.lean) refuses this [case](../tests/spine.py)
to preserve the caller. It allows 32,768 nodes, depth 256 and a
conservative 256 KiB text budget.
The [Gold writer](GoldLFSearch.lean) uses the solved record directly,
so it needs neither printable text nor a serialized graph.

#### A necessary condition for ordinary search

[OrdinarySupport.necessary](LFOrdinarySupport.lean) concerns a separate
search policy. Consider the remaining independent, quantity-one premises
of an outer rule that must finish with no linear inputs left. Erase
indices to rigid families and number the available linear locals.
Each premise gets two optional roles, one for a function and one for an
atom. Ignoring their correlation may admit impossible combinations.
Every completion in the modeled grammar still gives a cover. Thus a
[Hall obstruction](LFExactHall.lean) can rule out a suffix. Identical
[roles](LFOrdinaryCap.lean) need at most as many copies as eligible inputs.

A short probe may widen a natural result to an integer. For example,
`of_nat (f (g x))` can consume three linear inputs in LF, but a short
probe for `int` cannot nest those two natural functions. Hidden or
binary producers that might match block the test. When the remaining
depth admits arithmetic on natural inputs, even a single integer
premise can consume several atoms. [Rust](../src/synth/ports.rs) uses
the two-role cover only as a scheduling hint in that case.

Lean proves the implication from the modeled search steps and
`Usage.run`. Applying it to Rust requires correct head classification,
coverage of every search alternative, residual numbering and a correct
matching decision. The proof does not establish those implementation
properties or rule out other LF proofs.

### LF events against a source signature

To check the [seven-field `NO-EVENTS-2` rows](../BACKEND.md#fixed-width-events)
for a single binding against the source and graph, run from the repository root.

```sh
cargo build --locked --release
(cd formal && lake build no-lean)
d=$(mktemp -d)
p=examples/apply.no
target/release/no --proof "$p" > "$d/term"
target/release/no-check --compile-proof "$d/term" "$p" > "$d/dag"
target/release/no-check --events "$d/dag" "$p" > "$d/rows"
formal/.lake/build/bin/no-lean --verify-events "$d/rows" "$d/dag" "$p"
```

The [event selector](LFRelativeJoint.lean) uses the source before
interpreting the graph. For [several bindings or typed queries](#several-bindings-in-one-graph),
the same commands use [`NO-EVENTS-3`](../BACKEND.md#event-rows-for-several-bindings).
For a single explicit binding the selector also checks every product
in the source, including unused declarations. Braced object parameters,
named erased functions and family parameters outside the index
grammar select the sequence format. [`EventRoute.indexParameter_iff`](LFRelativeJoint.lean)
identifies the anonymous arrows represented by the two existing
family codes. Their domains and grades are `nat` with unrestricted
use and `type` with zero use. Named and implicit parameters in a
family kind retain their original tags in the sequence judgment.
A failed check cannot change the selected format.
The host checks each term under the preceding definitions. `--verify-events`
checks the canonical rows and an empty-to-empty usage run for every
binding and query. The planner derives the [joint flow](LFRelativeJointFlow.lean)
from the graph and source without reading rows.

In the [fixed-width reader](EventV2.lean), a graph for
`%synth f : nat -o nat -o int` can use
`f = x y => of_nat (add x y)`. The primitive `of_nat` has one
linear natural argument. [`EventRoute.slots`](LFRelativeJointSound.lean)
places it after all source objects and generated projections.
Every earlier lookup keeps its original index and type.

For a source selected for version 2, suppose the original header
and graph readers both succeed. [`EventRoute.previous`](LFRelativeJointSound.lean)
preserves the exact plan generator, row validation and integer link.
[`GoldEvents.previous`](GoldEventsSound.lean) preserves the public
compilation and the original typing and usage claim. Neither result
requires a successful proof or a valid assignment.

The [sequence graph reader](LFRelativeGraph.lean) registers `add`
and `mul` as primitive symbols without allocating source slots.
Their [typing rules](LFRelativeSound.lean) give both operands linear
grade. The [conversion checker](LFRelativeJoin.lean) can reduce a
closed arithmetic index within its work and value limits. The graph
retains the original calls. Two proofs with the same usage rows can
therefore induce different public plans.

[`EventRoute.produced`](LFRelativeJointSound.lean) connects successful
`--event-values` output to row validation and a valid integer link.
`EventRoute.sound` recovers the sequence certificate from that link.
For a sequence, `EventRoute.same` shows that any emitted plan with
identical original slots must have the same graph and extracted source
code. `EventRoute.unique` gives at most one checked integer input list
for a plan in either format.

[TextLines.lean](TextLines.lean) keeps blank rows and carriage returns
when splitting on LF. A final LF closes the preceding row. Graphs and
event traces require this terminator. [GraphRows.lean](GraphRows.lean)
checks graph indices and postorder independently of declaration syntax.

[EventText.lean](EventText.lean) reads opaque sorts, family and object
declarations and self-contained `%data` blocks followed by one `%synth`
goal. It supports arrows
`->` and `-o`, additive `&` and `+`, named binder groups and implicit
erased natural, type and motive binders. Type and motive binders
have grade `0`. Natural binders allow all three grades. Other object
binders have grade `1` or `w`. Products bind more tightly than sums. The graph
expands `A + B` to `not (not A & not B)`. A motive takes one or more
natural arguments, as in `nat -> nat -> type`. Definitions, dependencies
on arbitrary objects and other
higher-order family parameters remain outside this fragment. The graph must
match the goal name, binder forms, grades and types of referenced
constants. The reader limits source and graph to 256 KiB each,
the signature to 32,768 type nodes after
expanding grouped binders, the graph to 16,384 nodes and the event
stream to 4 MiB and 65,536 rows.

The reader infers independent natural and type parameters in constructor
and ordinary object signatures. Leading `{names} ->` groups specify the
first binders. Other free uppercase names follow in order of first use.
An explicit local binder shadows a listed name, which in turn shadows
a global. Every listed name must be distinct and used. All occurrences
must agree on its domain. The reader resolves the signature again under
the inferred binders. The final `%synth` goal requires explicit binders.

For [data declarations](../BACKEND.md#constructors-and-generated-cases),
the family kind may contain natural and type parameters. The reader checks
every block and matches LF graph metadata against constructor positions,
counts and generated case arities. Binder visibility is checked before
projecting the types to the quantitative model.

[DataSignature.lean](DataSignature.lean) connects the decoded block to
the [eliminator specification](Eliminators.lean). `DataBlock.constructorAt`
recovers the constructor at each ordinal and its direct recursion check.
`DataBlock.exactCase` proves that the projected signature is the generated
ordinary case type. `DataBlock.caseProducts` gives its erased result and
indices, linear subject and linear tuple of handlers.

[CaseProjection.lean](CaseProjection.lean) handles both `_caseDep` and
`_ind` for any telescope of natural indices, including the empty one.
The source generates the full dependent product and a projected product
whose motive takes exactly those indices. The
graph must match both, including constructor order, field grades,
binder visibility and the subject applied at each result. Only the
immediate function of a motive application can use that operator.
Reaching one selects indexed replay, even on a graph with only
nullary data. The event model then appends the generated projections
after the original globals. Ordinary planning retains the original
source signature.

In the induction product the reader also checks each hypothesis
against its original child. It shifts the child's indices across later
fields and earlier hypotheses. The child binder is erased and its
hypothesis inherits its grade. The method tuple has unrestricted
grade. A change to the erased child reference can leave every projected
type unchanged, so the graph must match the full generated declaration.

[CaseMotive.lean](CaseMotive.lean) proves that a checked `minst` row
reads one graph lambda for each declared index and another for the
erased subject. The lexical subject position occurs
in no free reference of the decoded type, so substituting any subject
gives the same result. `linked_projection` recovers the source block,
the exact generated declaration, the projected type in the interpreter
and the nonempty manifest. [The least model](CaseModel.lean) validates
the whole appended table, including unused projections from other
eligible blocks. `linked_projected` gives the meaning of the actual slot
and discharges it from the premises of the linked judgment. The event
judgment still requires a subject-independent motive. The separate
[LF graph check](#subject-dependent-calls-on-lf-graphs) retains subjects
for named methods. Evaluator refinement remains open.

[DataStep.lean](DataStep.lean) separately identifies an ordinary case
at the root of a linked graph. `CaseRoot` requires a saturated constructor
of the same family. Natural indices agree when their syntax matches
after folding all closed sums and products. Reordering or reassociating
an open expression can still change the key. `indexKey_read` proves
that this comparison agrees in both directions with the event checker's
normalization after translating mixed positions to natural binders.
Lifting and simultaneous substitution of natural indices preserve an
accepted comparison, including when substitution exposes new redexes.
`indexKey_type` proves that the key preserves every type argument,
including any arithmetic nested inside it. Thus `p 2` and `p (add 1 1)`
can pass typing while remaining distinct for this step. The public
graph and the arithmetic plan retain the supplied spelling.

`linked_step` gives a common forward reduct for the two spellings of
the call and for the two subject types. The directed case rule still
requires the constructor's exact indices. It selects the registered
method and applies it to the original fields. For a simple case the
result type is independent of the spelling of the indices.

[CaseFlow.lean](CaseFlow.lean) derives those flows from the checked
operands. `linked_case_flow` starts with a successful full or compact
arithmetic link. `witnessed_case_flow` starts instead with the decoded
statement and row replay alone. Both recover the constructor fields in
declaration order, the erased prefix and the actual handler. Specializing
a type may expose more products, but the original grade prefix survives.
The recovered applications reconstruct the input flow exactly. Its run
agrees with the projected method's run on every budget, including the
successful empty run at the root.

[CaseReduct.lean](CaseReduct.lean) proves that the immediate reduct
checks at the original goal. `linked_case_reduct` derives this from a
link and a saturated case at the root. `witnessed_case_reduct` starts
from a row witness alone. Both recover the typed arguments from the
source graph. The selected handler takes these same arguments in order
and leaves the same residual for every input budget.

For [Core](CoreReduct.lean), the proof tracks the constructor and
handler types under type substitution. For a mixed signature,
[CaseHead.lean](CaseHead.lean) reads the generated tuple and locates
the branch by constructor ordinal. [CasePrefix.lean](CasePrefix.lean)
shows that replacing just the constructor result commutes with
specialization along the declared prefix. When the chosen result is
a function, its arrows belong to the result and take no constructor
fields. [CaseSpine.lean](CaseSpine.lean) replays the original value,
natural, type and motive arguments, preserving their scope checks.

The [substitution evaluator](../src/core/data.rs) and
[normalization by evaluation](../src/core/nbe.rs) share the registered
constructor check and a sequence of projections. Skip one right branch
per earlier constructor. Select the left branch unless already at the
last method. `CaseFlow.projection` proves that this sequence selects the
method required by the generated tuple. `CaseFlow.dispatch` checks the
operator, arity and constructor slot, then applies that method to the
original fields in order, including erased ones.

`observed_case` connects a linked ordinary case to a second graph of
its immediate output. Both graphs use the same header. The
[Rust comparison](../tests/bench/method.rs) observes the first
`Kernel::data_step` taken by weak-head evaluation and sends the
immediate term to [Lean](CaseMethodCases.lean), before further
projection or beta steps. A fully normalized value can
therefore fail this comparison even when it passes conversion. Neutral
handlers also allow independent replay of the reduct. An inline pair of
lambdas can lose its expected type after projection. `observed_reduct`
supplies typing evidence for the exact expanded term in either case,
using the original graph and the generated handler type. The controls
include two well-typed alternatives that swap erased arguments or
change only an arrow grade.

[CaseDemand.lean](CaseDemand.lean) follows a function in an application,
the pair being projected, or the scrutinee of a sum elimination. These
frames compose. `Header.demanded_iff` proves that this traversal finds
exactly the registered ordinary case steps in such contexts, using the
family arity to separate case arguments from later applications.
Untouched arguments and branches keep their original evidence. Even
two occurrences of one graph node may have different evaluation roles.

[CaseOpen.lean](CaseOpen.lean) allows any prefix of checked lambdas
outside those frames. The harness opens the prefix before it asks Rust
for weak-head evaluation. The observation hook is compiled only for
the benchmark test. A neutral projection may return its original
syntax even after its operand demanded a case, so the harness restores
the surrounding frames around the observed contraction.

`linked_under` needs only the input link.
`witnessed_under` starts with checked event rows and the source graph.
Both derive evidence for the immediate reduct at the original goal.
The mixed proof weakens the open result under each constructor field,
so a result such as `p n` keeps the enclosing motive and natural index.
Replaying the actual operands preserves the run on every budget, which
allows each enclosing linear binder to discharge its own slot.

`observed_under` compares that certified term with a separate Rust
output graph. Where independent annotation succeeds, `compared_under`
also checks a second link. The tests include a projected inline handler
whose immediate output cannot be annotated independently and a motive
replacement that agrees at the chosen index but changes the operand.

[DemandSpec.lean](DemandSpec.lean) specifies a case by the registered
constructor, the complete field list, the converted indices and the
method at that constructor's ordinal. `Demand.Route` permits descent
into a subject only after the operator receives its motive, every
declared parameter, a subject and handlers. Constructors and operators
occupy disjoint slots. This forces the outer elimination to wait for
a nested case. An opaque subject blocks the elimination. It cannot
transfer demand to a handler.

[Scrutinee.lean](Scrutinee.lean) follows graph addresses and syntax
together. Each descent reaches a proper subterm. `Graph.demandStep_iff`
proves the traversal finds exactly the contractions described by the
specification. The reverse direction recovers each operand address
from expansion, including the precise subject occurrence when the
handler shares its graph node. `read_same_projection` ensures every
occurrence of a projected slot has the same source declaration.

[DemandCursor.lean](DemandCursor.lean) keeps the pending eliminations
on a stack. An actual pair consumes the projection at the top and
continues with the chosen child's graph address. An application
outside the pair can complete a partial operator selected inside it.
For example, `fst <token_case {a} here, token_case {a} there> h`
reaches `token_case {a} here h` before selecting the first method of
`h`. Without the trailing `h` the case remains partial.

[Selection.lean](Selection.lean) gives the operator and its constructor
the same application rule. For example, with `left` and `right` of
type `a -o box`, the subject `fst <left, right> x` reaches `left x`.
The checker recovers `left` and the field `x` separately, even if the
application `left x` has no node in the original graph. The subject
cursor also serves as the next operator cursor when the subject is
itself a nested elimination.
[DemandPath.lean](DemandPath.lean) distinguishes projections consumed
at pairs from frames that still surround the call. A selection may
expose another case inside an outer subject. Both the reached call
and the immediate method keep exactly the remaining frames. An
unselected sibling stays untouched, even if it shares the same graph
node.

`CaseVisit` and [SelectionNode.lean](SelectionNode.lean) recover the
typed constructor arguments in their original scopes. This includes
erased type and index arguments supplied before the projection.
Both children of an additive pair must succeed with the same linear
residual, so selecting either preserves a successful resource run.
`linked_demand` derives typing at the original goal for both terms
from the input link. `Demanded.composed` combines the projection steps
and the subsequent case reduction, including index conversion.

[GraphOperand.lean](GraphOperand.lean) proves that an object operator
cannot be hidden in a checked type, motive or index. This includes
applications that can also denote a local family at a different use.
The proof can therefore rebuild the enclosing application using the
checked function and the newly typed subject. This covers an exposed
case along the demand path. It does not perform beta steps, unfolding
or other reductions to expose one.

[ProjectedStep.lean](ProjectedStep.lean) checks the exact slot of a
dependent case or induction and the constructor of its family.
[ProjectedOpen.lean](ProjectedOpen.lean) adds that declaration to the
ordinary registry at its fresh slot and proves that every earlier
rule survives. A successful input link now supplies both a directed
reduction after index conversion and a typed result with the same
linear residual. Replayed rows alone also suffice for typing via
`witnessed_under`.

[CaseProjectedHead.lean](CaseProjectedHead.lean) assigns the selected
handler the constructor's fields followed by the motive at its result
indices. [CaseTrack.lean](CaseTrack.lean) maintains that correspondence
as the operand spine is replayed. [IndexApply.lean](IndexApply.lean)
proves that substitution through the motive's formal parameters agrees
with substitution after applying it. Once the constructor fields run
out, the subject and method determine the same result. A test exchanges
two arguments of a binary motive used only on the diagonal. Both terms
typecheck, but only the original operand agrees with the immediate
Rust step.

Induction also builds a recursive call for each direct child.
[InductionHead.lean](InductionHead.lean) proves that the handler type
can refer to the motive independently of the current subject's indices.
[InductionCall.lean](InductionCall.lean) recovers the original partially
applied operator. [RecursiveCall.lean](RecursiveCall.lean) specializes
it at each child's address and applies the same algebra. The
[child index proof](ChildIndex.lean) relates the evaluator's successive
substitutions of earlier fields to the checked natural arguments.
The raw evidence retains the original arithmetic expressions. Their
normalized values determine the types. The proof is about the immediate
expanded term, including newly formed indices. A second bounded graph
or event table can still fail a size, arithmetic or annotation check.

[InductionAlgebra.lean](InductionAlgebra.lean) records the pending
hypotheses as the constructor fields are supplied.
[InductionReplay.lean](InductionReplay.lean) passes each recursive
child at grade zero and charges its later hypothesis at the original
grade. The input check requires the reusable algebra to succeed on
an empty budget, even for a leaf. [CaseResource.lean](CaseResource.lean)
propagates each successful budget transition through the surrounding
context. At the root the known successful run determines the entire
linear footprint, so source and result agree on every budget.

From the repository root, run the comparison with

```sh
(cd formal && lake --wfail build CaseChain MethodContinuation)
cargo test --locked --release -p no --lib --features bench \
  lf::data::method::case_steps -- --exact --ignored --nocapture
```

The comparison checks the first Rust contraction on each supplied
input. The demand path may enter several nested subjects. The
[test hook](../tests/bench/method.rs) records the actual operator,
subject, handlers and unreduced method, then collects the enclosing
frames as the evaluator returns. This distinguishes two occurrences
of a shared term without searching for its identifier afterward.
A test of a shorter field prefix uses the same recorded method and
frames. The harness checks that it selected the same arm.

Each observation states which step to check. All negative candidates
share that input graph and its checked event rows. Lean checks the
batch counts, expands each candidate under the same header and
rejects it at the indicated step. A blocked call has no contraction
and carries no alternative.

### Selecting the dispatched handler

For `box_case {a} (right x) <y => l y, z => r z>`, dispatch produces
`snd <y => l y, z => r z> x`. The first projection gives `(z => r z) x`.
A subsequent beta step gives `r x`. Each expression has a different
graph. In particular, the first two can lose the expected type for
the lambdas when sent back through the bidirectional checker.

[MethodSelection.lean](MethodSelection.lean) obtains the type and
resource run of the selected application from the input link.
`Graph.demandStep` can observe the method at the fired occurrence
before it plugs the caller's remaining frames back in. The
[selector](MethodStep.lean) follows projections only at the head of
that method. A neutral projection cannot complete the selection.
Every field and recursive call stays in place. The tests change the
branch, a pending argument, or just one recursive call while keeping
the other subterms intact.

[CoreSelection.lean](CoreSelection.lean) and
[MixedSelection.lean](MixedSelection.lean) reconstruct the actual
additive pair and its selected child from the graph. A projection and
its enclosing applications may have been generated during dispatch.
`ErasedOperand` excludes projections from type, motive and index
operands, including cells with multiple graph views.

A selected Core handler may consume several fields. For example,
`(u v w => combine u v w) x y z` with two constructor fields has the
observed result `(w => combine x y w) z`. The caller supplied `z`, so
its application stays pending. A surrounding case can also be waiting
for the method as its subject.

[HandlerFields.lean](HandlerFields.lean) recovers the fields and their
grades from application evidence. Every field must have a corresponding
lambda already visible in the selected arm. In particular, substituting
a function for the variable in `(f => f) g x` cannot supply the missing
second binder. [MethodBeta.lean](MethodBeta.lean) follows both lexical
orders. Term fields contribute a Core beta step. Type fields consume a
binder only in the raw LF term. `beta_parallel` equates the sequence of
LF steps to one simultaneous substitution. [RawBounds.lean](RawBounds.lean)
computes the instance's exact dimensions first. The observer allows
at most 32,768 nodes and depth 256 before copying the fields.

`Sync.unique` proves that the chosen evidence and the position of the
method determine the erased result. `Sync.effect` connects this result
to both Core reduction and the exact raw substitution. `At.recheck`
produces one certificate for every admissible budget, preserving the
original goal and residual. Newly substituted subterms need no graph
addresses.

### Substitution of mixed fields

An indexed method consumes the longest sequence of leading fields
with a recognized role in the caller's scope and a corresponding
lambda visible in the selected arm. For example,
substituting `add 1 1` for `i` in `p (add i 2)` gives a type convertible
to `p 4`. The term retains the supplied `add 1 1`. A function call
`op n` may have natural type and still have no arithmetic reading.
The observer then leaves that argument and all later fields pending.
`MixedReduct.Stopped` identifies which condition prevents another
substitution.

[IndexReindex.lean](IndexReindex.lean) substitutes through every proof
constructor. A new `convert` annotation is needed only when the old
target after substitution differs from the freshly normalized result.
[IndexTransit.lean](IndexTransit.lean) proves agreement for natural,
type and motive applications, lifting the substitution under exactly
the formal indices of the motive. The checker compares both normal
forms and verifies scope.

[IndexSupply.lean](IndexSupply.lean) substitutes any checked proof
for an object variable. Crossing a binder lifts the supplied proof
using [IndexRename.lean](IndexRename.lean), which maps object, natural,
type and motive variables independently. The body loses one object
slot. A natural binder instead changes natural ranks and may change
type annotations. The introduction evidence determines which action
applies, even when an ordinary arrow normalizes to a natural product.

[IndexReindexUsage.lean](IndexReindexUsage.lean) treats both binder
roles with the same substitution action on linear footprints as Core.
Each argument pays its original binder grade. [ReindexView.lean](ReindexView.lean)
connects substitution on lexical addresses to natural and object
ranks under intervening binders. For an untouched operand,
`CheckedView` retains the graph expansion and lexical reading of each
type and motive argument. After substitution, `View` retains term and
natural operands. Erased arguments still participate in checking but
need no fresh graph addresses.

[MethodShape.lean](MethodShape.lean) records natural types, function
results and both arms of a product. Within a universal type it also
records where the result depends on a bound parameter.
[ShapeArgument.lean](ShapeArgument.lean) proves that the raw argument
and its checked type or motive give the same shape. Type and motive
variables have separate ranks in the proof. Their lexical positions
among the enclosing universals agree with the raw syntax, even when
a type and a nullary motive have identical binder syntax.

[ObjectField.lean](ObjectField.lean) follows these shapes through
applications. For `id : 0 t : type. t -o t`, the operand
`id a x` can fill an object field when `a` is an opaque sort.
In `id nat n`, the result is natural but the application has no
arithmetic reading, so that field stays pending. The same distinction
holds for `id (a -o t) f x` as `t` changes. The observer uses the
argument at the application where it was supplied, including under
further type and motive binders. It need not evaluate `id`.

The second check excludes type and motive interpretations.
[GraphOperand.lean](GraphOperand.lean) recovers the exact raw type
and index arguments from a shared graph cell, including all prefixes
of a motive application. The type reader cannot accept an object or
natural slot as the head of a type application. Together these checks
supply `ObjectRole`. The proof still obtains the actual domain, grade
and argument evidence from the checked application.

[ParameterMethod.lean](ParameterMethod.lean) reads a type or motive
field at the original application. For a motive of arity `k`,
`ParameterAt` recovers the `k` natural binders, the optional subject
binder of a generated operator, the body node and its lexical
reading. A type slot and a nullary motive have distinct introduction
and application rules. The generated dependent operator still binds
its subject when the index list is empty.

[IndexParameter.lean](IndexParameter.lean) specializes the proof
annotations without changing linear usage. If `P i j` denotes
`p (add i (mul 3 j))`, then `P 2 3` specializes to `p 11`, while
`P 3 2` gives `p 9`. The two arguments must be substituted together
in source order. [ParameterSquare.lean](ParameterSquare.lean) proves
that substitution commutes with natural, type and motive applications,
protecting each motive's own formal indices under nested binders.

The arity check applies to every occurrence in the quantified body.
The structural substitution also visits internal annotations.
To keep this action defined at any width, it closes any remaining
natural binders or weakens across extra positions.
[ParameterLaws.lean](ParameterLaws.lean) proves that the declared result
depends only on the argument at the checked width. `motive_at` holds
for every family agreeing at that width.
[ParameterCheck.lean](ParameterCheck.lean) proves scope and checking
for the transformed evidence, including conversions when an ordinary
arrow acquires a natural domain and normalizes to a product.

[MixedMethod.lean](MixedMethod.lean) applies these rules in field
order. Given `x : nat`, the selected method `(t y => l t y) nat x`
produces `l nat x`. With `op x` in place of `x`, the first substitution
still yields `(y => l nat y) (op x)`. The second stops because `op x`
has no arithmetic reading. In either case, the checked introduction
determines how to substitute in the original body.

An induction hypothesis can also fill an object field. For the motive
`i b => tree i`, the [two-child test](../tests/bench/method.rs)
substitutes both recursive calls after the three constructor fields.
Each call retains its child index and grade. Evaluating either call
early produces a convertible term that fails this comparison.

[MixedContext.lean](MixedContext.lean) rebuilds all remaining fields
and caller frames. The size check includes every retained application.
The result checks in the original indexed signature with the same
resource run. This does not imply that the event emitter can
infer the type of an isolated result after it has lost annotations.

The observed step substitutes the original raw motive, including
its binders, into the selected arm. Further normalization of that
motive remains a separate question.

### Resuming a waiting case

An inner handler can expose a fresh application in the subject of
an outer case. Suppose its selected arm is `f y => f y` and the
constructor fields are `u => left (join x u)` and `w`. Substitution
gives `(u => left (join x u)) w`. One more beta step reaches
`left (join x w)`. Exchanging the two linear variables preserves
usage and type but changes the reached constructor field.

[Scrutinee.lean](Scrutinee.lean) retains the method, reached call
and ordered frames at the demanded occurrence. `Graph.focus_iff`
characterizes that occurrence under the original lambda prefix.
[CaseResume.lean](CaseResume.lean) compares the dispatch, selected
arm and substitutions at that one position. The next graph must
expose the waiting outer case at the same prefix, with exactly its
subject and handler frames removed from the inner path. The comparison
checks the reached call before the outer case dispatches.

`observed_resume` reconstructs the indexed evidence and the original
resource run from the input link. The reached graph supplies syntax
only. The intermediate application can lack the standalone annotations
required for a fresh event table. Its erased arguments can also lack
graph addresses, so the observer uses only result shapes independent
of those arguments. An opaque natural such as `op x` still blocks a
substitution that needs an arithmetic reading.

### Opening a definition in a case subject

For a final declaration `make : 0 i : nat. a -o a -o packet i =
i x y => send i y x`, a case on `make i x y` reaches `send i y x`.
The [Rust comparison](../tests/bench/method.rs) checks the real LF
source and its graph and observes the constructor before dispatch.
Changing the declaration to `send i x y` also typechecks. Keeping the
first graph while changing just the source or body fails the check.

The version 2 event reader requires opaque declarations. The
[definition check](DefinitionCase.lean) uses two linked inputs.
One checks the original caller with `make` opaque. The other checks
the body independently at the declared type. [DefinitionSource.lean](DefinitionSource.lean)
compares all three token streams and reads the body under its actual
binder names. The [graph reader](EventText.lean) records the rows
for that declaration. [DefinitionGraph.lean](DefinitionGraph.lean)
requires a unique `def` node with an earlier body address. Both its body and
the root of the real graph must expand to the linked terms.
The body must be closed and refer only to earlier declarations.

The opaque body signature still contains `make`. By itself it would
accept `make` as evidence for its own type.
[DefinitionPrefix.lean](DefinitionPrefix.lean) proves that the linked
body passes `Index.verify` with the signature cut off **before** that
slot. It uses the actual global references in the raw term and the
roles of the enclosing binders. The annotated proof and usage flow
stay unchanged, including inside erased arguments and conversions.

[DefinitionMeaning.lean](DefinitionMeaning.lean) interprets any
sequence of such prefix checks in declaration order. Generated data
entries and the supported projections have their existing least-model
interpretation. Every other earlier object needs either evidence
verified in its own prefix or an explicit interpretation.
`Delta.checkClosed` handles one final source definition and requires
every earlier object to be generated. It checks both graph openings
and returns the normalized caller goal. `Delta.checked` supplies its
meaning and rules out unseeded targets. `Delta.reject_void` excludes
`(0 a : type) -> a`, the expansion of `void`. The
[Rust comparison](../tests/bench/method.rs) adds a postulate that
allows that very goal in the ordinary caller. The closed check
rejects the extra assumption. This result covers indexed event
readback, with no quotient primitives or arbitrary imports.

[DefinitionAction.lean](DefinitionAction.lean) moves this proof under
the caller's mixed binders with an empty linear footprint. The same
[argument checks](MixedMethod.lean) apply whether a lambda came from
a definition or a selected handler. A direct alias such as `make =
send` uses no beta step and retains all its arguments.
`observed_definition` proves the unfolding and substitutions at the
demanded subject and recovers the caller's verified goal and resource
run without requiring annotations for the result.

This check covers one final definition in an indexed signature. Its
body can have one leading lambda group and an explicit application
spine with parenthesized subapplications. If an untouched handler
still calls `make`, [`Residual.preserved`](DefinitionCase.lean) requires
the reached graph to retain the same definition and earlier body, even
when their graph addresses change. Replacing it with an opaque constant
or changing only its body fails even if the expanded result term stays
the same.

### Checking a chain of definitions

[DefinitionCheck.lean](DefinitionCheck.lean) takes the original LF
source and one `NO-LF-1` dependency graph. Its ordinary input is plain
code. `DefinitionChain.file_iff` specifies [literate preprocessing](Literate.lean)
at the source path only. The graph needs no auxiliary sources, event
tables or record per definition.

For example, the [Rust comparison](../tests/bench/method.rs) checks
the following source.

```text
%data packet : nat -> type where
  seed : packet 0
  send : (0 i : nat) -> packet i -o packet i
step : (0 i : nat) -> packet i -o packet i = i x => send i x
second : (0 i : nat) -> packet i -o packet i = i x => send i x
twice : (0 i : nat) -> packet i -o packet i = i x => step i (step i x)
%synth use : packet 0 & packet 0
```

With `use = <twice 0 seed, second 0 seed>`, the graph visits `step`,
`twice`, then `second`. `step` and `second` share a body node. The
reader matches each reached definition to its source slot, checks the actual
body edge against the written term, and annotates that node using
only earlier declarations. It checks the body and caller with their
original grades. [DefinitionChain.checked](DefinitionChain.lean)
recovers these annotations and the caller's empty residual. The
ordered interpretation proves the normalized goal for every
interpretation of the atomic sorts and families. Unseeded targets
and the expansion of `void` are excluded.

Only generated data objects may precede the definitions. Write each
definition as `name : type = body` with explicit parameters, followed
by one final `%synth` request. A body may have a leading group of
lambdas followed by an application tree. Supply implicit operands
in braces, including on local functions. This reader does not
generalize definition headers or infer missing arguments. With
`use = <step 0 seed, second 0 seed>`, the graph omits `twice`. Lean
indexes its source body separately and checks it against the same
strict prefix as before. Every definition the graph references still
needs a matching `def` row. Arbitrary postulates and the trusted
quotient primitives remain outside this check. For sibling imports,
see [closed proofs across modules](../LF.md#checking-a-closed-proof-across-modules).

#### What closed acceptance proves

[ClosedDispatch.sound](ClosedDispatchSound.lean) starts with the code
or module snapshot and graph text loaded by `--verify-closed`. It
recovers the selected reader’s certificate and a
[ClosedJudgment](ClosedDerivation.lean) for the same annotated caller.
The theorem leaves file I/O and Rust elaboration outside its scope.

[IndexEvents.Derives](IndexedDerivation.lean) types graph nodes under
mixed binders. `derives_iff` relates these rules to graph readback and
`Index.check`. With scope bounds and an empty linear residual,
`judgment_iff` gives the corresponding equivalence for `Index.verify`.
Each ordinary definition and class entry has this judgment at its own
node in the prefix before its slot, including bodies omitted from the
submitted graph.

`ClosedJudgment.consistent` excludes both indexed and embedded Core
representations of the empty type and unseeded data heads from the
normalized goal and globals. `no_empty_form` excludes the expansion of
`void` with either binder visibility from the target, object declarations
and generated projections. For a class refinement the indexed judgment
covers the action. [TypedGraph](RefinementTyping.lean) gives LF formation
and inhabitation for the package at the final `bind`, and
[RefineClosed.checked](RefineClosed.lean) proves the observations.

#### Open equations after a supplied caller

The [source reader](OpenLawSource.lean) resolves each type alias against
the earlier declarations. The [graph reader](OpenLawGraph.lean) checks
the unexpanded goal and every reached alias body, including the ordered
product tags. [Expansion](OpenLawExpansion.lean) supplies a directed LF
reduction to the types used for indexed checking. The same original
caller must pass both checks. [Reading.caller](OpenLawSound.lean)
gives its raw typing at both types with empty linear residual, and
`Reading.judgment` gives the indexed judgment in the expanded header.

Only then does [replay](OpenLawClosed.lean) install that caller for the
remaining declarations. Under each erased telescope, both typed sides
and the actual argument of `refl` must have a common directed reduct.
[Evaluation](ClassEvaluation.lean) stops each side at the written
witness or a neutral expression built from variables, applications and
projections. `toward_exact` proves that no successfully reached witness
is skipped. `common_exact` preserves the original total charge.
If the witness must reduce too, that path is paid for once from the
remaining budget, including any limit on a side that reached it.
[Reading.equations](OpenLawSound.lean) and
[Proven.typed](OpenLawTyping.lean) recover the equality and its proof
for every such declaration. Reduction can stop at an open expression
like `fst d t` in [the ticket example](../examples/ticket.lno).

The source, expansion and operand checks use bounded trees of depth
at most 256. The expansion and subsequent free-operand type lookups
share 32,768 nodes. Each side can use up to 256 evaluation steps,
including the endpoint check, with 16,384 steps across all equations.
An exhausted check yields no certificate.

A definition normally unfolds one step at a time, so even a reducible
intermediate witness remains visible. When unfolding a fully applied
definition would exceed the depth bound, replay can substitute its
arguments simultaneously. The entire definition must fit on its own,
and replay checks the substituted result in its enclosing context
before copying any argument. The charge still includes one unfolding,
one beta step per argument and the endpoint test.

For equations that project one result of a service applied to all its
original variables, [source observations](OpenLawObservation.lean)
can fix that branch before a caller is chosen. The right-hand side and its
`refl` argument must give the same local expression. The checker tests
it again at the original binder grades. An erased equation alone could
otherwise hide a duplicated ticket.

The [transport proof](OpenLawTransport.lean) declares the service type
first. Installing its body preserves the same globals and every earlier
definition. Strict lookup at zero unfolding fuel therefore keeps the
typing and usage derivations. Applying the service to its original
variables [recovers its open body](OpenLawPath.lean).

[`Constraints.matches_iff`](OpenLawNeed.lean) characterizes the exact
projection requirements of every law in source order. Conflicting
requirements on one branch fail. An unconstrained sibling still needs
a checked body using the same linear resources.
[`Constraints.assemble`](OpenLawAssembly.lean) proves the resulting
service and every equation together. With all branches fixed the source
already determines the caller. This is an LF derivation. Graph admission,
bounded evaluator success and an arithmetic encoding are separate checks.

#### Arithmetic choices for open equations

When the [existing module compiler](ModuleApplications.lean) finds no
target, [selection](OpenLawRoute.lean) can use a single-file service
with the equations above. For each free result component, the
[bounded search](OpenLawBranches.lean) constructs a nonempty ordered
catalog of distinct neutral terms. Each term must pass the same open
typing and usage checks as a fixed branch. Argument order matters even
when the argument types coincide. Failure to construct a catalog gives
no conclusion about other LF terms.

[Assembly](OpenLawPlan.lean) combines siblings independently. Its size
and depth checks cover every combination without constructing their
Cartesian product. Fixed components and one-element catalogs cost no
private words. Each remaining component gets one [choice row](ChoiceTape.lean)
with a bounded ordinal and its complement. The [inverse](OpenLawTapeSound.lean)
recovers the exact caller from every accepted record and the exact
record from that caller. The [source frame](OpenLawRouteSound.lean)
fixes the catalog order and the complete source including the entry
stem, literate prose, aliases and suffix laws.

For independent choices, selecting the first term of each catalog
constructs a certified caller even when other choices remain. A service
with only one possible combination is returned directly. For a varying
service,
[Gold admission](GoldOpenLawAdmission.lean) preserves this tape in both
modes. Each row is bounded by the shared work allowance, regardless of
the number of full callers. An explicit graph must pass the original
checks and project to one of the represented callers.

#### Comparing open service calls

[Source selection](OpenLawComparison.lean) preserves every earlier
module target and independent pin plan. It classifies the equations
before constructing catalogs. Exhausting a budget or rejecting a
record cannot select a different compiler.

[Each call](OpenLawFocus.lean) applies the service to a permutation of
its original binders and selects a result leaf. Both the erased law
and the live call must typecheck. The other side can be another call
or a checked local expression. The written witness must equal one of
the sides. [Projection under substitution](OpenLawPath.lean) reduces
the call to the selected open term at those exact argument positions.

[Rows](OpenLawRows.lean) retain every leaf, including singletons and
leaves outside the equations. [Labels](OpenLawLabels.lean) identify
equal expressions after substitution across both sides of each
comparison. Structural hashes only group candidates. Lookup compares
the full terms and checks the reverse index. Every reference pays for
substitution and comparison within its actual group, including repeated
uses of a row. No Cartesian product of callers is built.

If every row is a singleton, the compiler checks the sole tuple and
reports either a public caller or a conflict. With a varying row,
[the framed plan](OpenLawComparisonSound.lean) admits a record exactly
when some catalog caller meets every [comparison](OpenLawRelated.lean).
Each accepted record determines the exact caller and conversely.
[Source search](ChoicePropagation.lean) is separate. It propagates
constant or injective columns within a work limit. Only its proved
conflict result entails that no record exists. [Graph projection and
text replay](OpenLawComparisonCallerSound.lean) preserve the supplied
caller independently of source search.

For larger comparisons, the [capacity test](OpenLawOrbit.lean) counts
the full set of type-preserving permutations before collecting any
branches. The product of the factorials of the linear type multiplicities
gives the number `w` of distinct checked terms per free template by
`Example.support` and the [order count](PermutationOrbit.lean). This
counts terms before the equations apply. It makes no assumption that
bounded search could enumerate them all. The explicit layout needs
at least `w + max(0, w - 2)` slots per free leaf for selectors and
partial sums, plus fixed leaves, the shared one and the source frame.
When there is a free leaf, `w > 1`, the count exceeds 4,096 and the
linear operand types pass the independence check, the compiler selects
the permutation representation.

The [collector](OpenLawBranches.lean) tries the first available linear
address in each exact lifted domain, including at function heads.
[Extraction](OpenLawGeneralize.lean) requires one representative per
free leaf. [Filling](OpenLawTemplateTyping.lean) preserves ordered
reads in the original mixed telescope. A varying operand must have
grade one and a result type independent of its value. Fixed operands
may contain erased reads. [Comparison](OpenLawTemplateLabels.lean)
applies the actual substitution to those reads too. The transformed
expression shapes must agree before comparing addresses.

[Assembly](OpenLawGrid.lean) uses one order per output leaf. A literal
in an [equation](OpenLawOrder.lean) supplies its own pinned order.
[Sharing](PermutationShared.lean) can make a connected component
entirely public. [Publication](OpenLawTemplateTarget.lean) checks
the empty assignment directly if there are no private slots.
Otherwise the framed plan uses tags 11 and 12 and preserves exact
caller readback independently of [search](PermutationProposal.lean).

[Permutation preflight](PermutationLayout.lean) allows up to 4,096 rows,
4,096 supply positions in total, 256 per row and 16,384 observations.
Repeated endpoint references count against a total width of 32,768.
For every emitted permutation target, [`Target.total`](OpenLawTemplateTargetSound.lean)
proves the default 50,000,000-unit proposal budget suffices to produce a
checked assignment or establish inconsistency. This concerns the compiled
family of orders only. It does not turn a failure to form a plan into an
LF nonexistence result.

#### Equality constraints between finite choices

The [finite relation](ChoiceRows.lean) selects one original position per
row. Each observation labels two rows and requires equal selected labels.
Repeated labels can identify several positions for one observation while
another distinguishes them. An observation may refer twice to the same
row.

[Lowering](ChoiceLower.lean) pins each selector sum to one and groups
only the [labels present](ChoiceRelation.lean). A singleton on each side
uses one equality gate. A missing counterpart forces the singleton to
zero. Larger groups share a fresh target for two balanced sums, including
an empty sum when the label occurs on only one side. Injective endpoints
therefore need [no auxiliary slots](ChoiceCompact.lean).

[Compilation](ChoiceFit.lean) checks shape and capacity, counting repeated
references before building the groups. A well-formed [inconsistent
cycle](ChoiceExamples.lean) compiles and admits no record. Every
[accepted record](ChoiceExact.lean) determines all positions and every
intermediate sum. Adding [public literals](ChoiceFrame.lean) preserves
that correspondence when they fit the plan width.

The sequence planner can [pair positions](ChoicePairing.lean) whose
labels agree at every endpoint, including both ends of a self-test.
One extra row records left or right for a pair, or a forced inactive
value for a singleton. Repeating the step also compares all earlier
activation labels. [Exact replay](ChoicePairingSound.lean) recovers
each original ordinal, including choices with identical labels.
Each step must lower the slot or gate count without raising the other.

Search and its charges still use the original rows. Packing gets one
pass per bit of the largest original width, at most twelve. Each pass
costs one unit plus the current selector count, test count and total
endpoint widths, counting repeated references. The total allowance
uses the original cost times the bit count. These units measure input
size. Grouping by ordered keys and sorting for the gate count can add
a logarithmic factor in comparisons. Every proposed layout must pass
the original public limits independently.

For eligible ground comparisons, the [payload codec](ChoicePayload.lean)
pairs a 256-bit value per natural binding with a separate selector
for each written choice. Selecting an alias forces equal values
through a shared product. The selector distinguishes that alias from
the same value written literally. A selected decision checks `lt` or
`ne` on the actual values. An inactive decision checks zero against
one. [Local gate equations](ChoicePayloadLocal.lean) fix even the
inactive scratch words. [Exact replay](ChoicePayloadSound.lean)
recovers both values and choices from each checked record.

If an observation has repeated labels that propagation cannot resolve,
[the exact-cover producer](ChoiceSearch.lean) assigns a separate
[rank](ChoiceRanks.lean) to each distinct label of that observation.
Each selected pair contributes one read per bit precisely when both
labels agree. The [matrix proof](ChoiceCoverSound.lean) counts both
writes even on a single row. `Cover.exact_iff` preserves each vector
of original ordinals, including alternatives with identical read lists.
Before search, one pass marks a position when no unmarked position
on the opposite endpoint has the same label. Later observations use
the marks already made. The producer filters the initial board without
renumbering rows. `Cover.preserved` proves that every complete cover
of the original matrix survives. The pass can change which cover
appears first. Preparation pays for the label sets and row filter
even if every position survives.

When repeated labels save enough bit columns, the producer first tries
one tuple in row order. At each row it takes the first surviving ordinal
consistent with the endpoints chosen so far. The whole tuple must pass
the original range and observation checks. [`Cover.scan_paid`](ChoiceCoverSound.lean)
accounts for the extra label scan within preparation. The unused seed
and replay allowances cover selection and checking. A dead end leaves
the support mask and the full search allowance unchanged, as captured
by [`Cover.fallback_eq`](ChoiceSearchSound.lean).

`Cover.complete` proves that on well-formed input, when the cover walk
finishes within its allowance, it returns a checked vector exactly
when a valid one exists. `Cover.billed` supplies a finite charge
threshold for each such input. It adds preparation and matrix setup
to the costs of all tasks and terminal replays on the actual search
trace. Smaller allowances exhaust. At and above the threshold the same
ordinals are returned on success, or the completed search reports
failure if no valid tuple exists. This counts the producer's fuel
and gives no time bound.

For the propagation branch, [each arc](ChoiceGraph.lean) preserves
the range of the assigned position. A [completed walk](ChoiceWalk.lean)
satisfies every outgoing edge of every assigned row. Each edge has
a reverse neighbor, so [merging a component](ChoiceMerge.lean)
cannot break an earlier constraint across its boundary. The final
assignment covers every row in source order. Together these facts
rule out internal failure of that branch. [`search_complete`](ChoiceSearchSound.lean)
covers both branches of the public search. If preflight accepts and
the budget lasts, search returns a checked vector exactly when a
valid one exists.

For a preflight-admitted input, [`search_total`](ChoiceSearchCost.lean)
gives a finite allowance above which the public search always finishes.
[`search_funded`](ChoiceSearchCost.lean) includes the initial setup
cost and the allowance for the selected procedure. A [seed walk](ChoiceWalkCost.lean)
starts with one assignment and can visit each row once, scheduling
at most two further jobs per outgoing edge. [All components](ChoiceMergeCost.lean)
therefore fit the sum of row widths times this bound on a single
seed. The finite trace charge above still suffices for the exact-cover
branch, even when the first tuple fails.
This guarantees a decision for the admitted finite relation. It does
not bound the cost of later proof checks or guarantee that the default
allowance suffices.

A [unary guard](ChoiceGuard.lean) constrains an earlier natural
selection only when its own proof candidate is chosen. For example,
a use of `decide` at `lt 1 n` needs a selected numeral greater than
one. A different proof in the same row can leave `n` unconstrained.
The [lowering](ChoiceResolvedGuard.lean) labels each earlier choice
by whether its key passes the comparison. An alias uses the resolved
key row, with its original name still selected at the source position.
An opaque name or a stopped application cannot satisfy a numeric guard.

[`guardedLower_exact`](ChoiceResolvedGuardSound.lean) proves both
directions for the original ordinals and their canonical auxiliary
choices. The existing partial links implement activation, without
enumerating pairs of operands.

A [function observation](ChoiceObserve.lean) is conditional on the
ordinal of the selected proof. For example, proving `p (f 1)` with a
fact of type `p 0` requires the chosen body of `f` to give zero at one.
A fact already at `p (f 1)` imposes no such test.

[`Target.guarded_graph`](LFSequencePlanSound.lean) preserves an
authenticated graph when the filtered selection recovers the
submitted goals and terms and satisfies its links, active guards,
observations and mandatory source checks. Each surviving candidate
retains the result of those checks at its original ordinal, so
filtering cannot change its share of the checking budget. Restoring
alternatives in a wider resolved, guarded or observed table can move
both the proof ordinal and the function ordinal. The selected bodies,
aliases and operand digits stay the same.

For [two selected endpoints](ChoiceCompare.lean), the compiler
[ranks](ChoiceCompareRanks.lean) only the numeric labels present
on the two rows. Equal labels have equal ranks, while their original
ordinals stay distinct. A [bit comparison](ChoiceCompareBits.lean)
starts at the low bit and carries one Boolean. A higher unequal bit
settles strict order. Disequality persists once two bits differ.
The last row checks both numeric flags independently of the ranks.
An active comparison therefore cannot use an opaque name, even when
its default rank coincides with the rank of a numeral.

With `w` rank bits (at least one), each comparison adds `8*w+5`
selector positions and `3*w+3` observations. The tape also needs
the sums that implement these observations. The [exactness proof](ChoiceCompareSound.lean)
recovers each original ordinal and determines every auxiliary
position, including for inactive comparisons. An inactive test
imposes no condition on the original choices.

The [resolved wrapper](ChoiceResolvedPair.lean) reads original
selector positions directly when both operand rows have only terminal
keys. When an operand can refer to an earlier name, the
[local layout](ChoiceView.lean) follows [dependencies](ChoiceDemand.lean)
backwards from comparison operands and both sides of name requests.
A single alias reuses its earlier row. A mixed row records the
original position and one of that position's reachable keys.
A [conditional equality](ChoiceViewEquality.lean) between two names
keeps the two selected positions separate. It uses two masks with
`2*(x+y)` positions for endpoints of widths `x` and `y`. Only
the active mask compares the keys. For dense references, the
shared vocabulary layout remains available when the local layout
exceeds its public limits.
[`pairLower_exact`](ChoiceResolvedPairSound.lean) recovers the original
vector and its unique extension, with unary and binary tests using
the same computed keys. An empty list of binary tests takes the
unchanged unary path.

The [retained width bound](ChoiceWidth.lean) holds even for inconsistent
observations. Once the complete framed plan round-trips through the plan
reader, [both Gold modes](ChoiceReady.lean) keep the same statement.
Preparing a writer for a particular choice tuple requires its validity.
The reader bound makes no existence assumption.

### Checking anonymous class evidence

`--verify-closed SOURCE DAG` also accepts a data prefix, one unary
`%class`, optional helpers, anonymous `%instance` blocks for distinct
named nullary data types and a final `%synth` goal over the prefix.
[ClassSource](ClassSource.lean) matches each equation by label.
[ClassLower](ClassLower.lean) registers the nominal family, its
single constructor and a balanced additive bundle in class order.
Method bodies use the same application fragment as ordinary definitions
and may bind arguments to the left of `=`.

[ClassGraph](ClassGraph.lean) checks the original `NO-LF-1` rows,
including the type-indexed dependent eliminator and the exact private
unpacker. The caller cannot use the private eliminator. At least one
method and instance must be reached. Only reached accessors, helpers
and instances need definition rows. Each reached instance includes its
entire bundle, so checking `x => step x` still rejects a changed `start`
in that dictionary. The checker indexes unused bodies separately,
without adding a row to the caller.
[Checked.definition](ClassCertificate.lean) recovers a typed body with
checked usage in the strict prefix for every registered accessor,
helper and instance.

Here a [generic helper](../LF.md#type-classes) takes one erased type and
one anonymous constraint. With `[action A]. A ⊸ A`, bind just the value
in the equation. With `{0 a : type}, [action a]. a ⊸ a`, bind the type
first. Both forms elaborate to a type parameter followed by an unrestricted
dictionary. The body can use visible arguments, methods and earlier
helpers. Local arguments take precedence. Inside a helper,
[Helper.Infers.origin](ClassLower.lean) traces independent inference
back to a local argument. A pending call can also use an expected
result that mentions the carrier.

[ClassCheck](ClassCheck.lean) requires each closed call to supply
the concrete carrier and its registered evidence slot. `Selects.unique`
identifies that slot across methods, helpers and binder depths.
[Certificate.invoke](ClassCertificate.lean) links a call to the original
helper row and concrete instance body. Inside the helper, `Forwarded`
requires the same local carrier and dictionary at every class call.
The [comparison tests](../tests/closed_classes.py) exercise both forms
of evidence. [ClassMeaning](ClassMeaning.lean) derives the
unpacker's meaning from the constructor image at that same type index.
[Closed.sound](ClassCertificate.lean) recovers the source and graph
certificate, empty residual usage and validity of the checked goal in
the ordered model for either reader.

For imports, [Forcing.atArg](ModuleClassForced.lean) compares a visible
global’s declared argument domain with the declared result of a method
or helper. The erased carrier can be private where its binder aligns
with that exact type constant, including under matching rigid family
applications. [ModuleClassClosed.checkedSource](ModuleClassClosedSound.lean)
accounts for each occurrence, even on shared graph nodes. The exception
covers only that carrier. Both heads, the dictionary and every other
argument retain their scope checks. A call relying on this exception
cannot in turn force a private carrier in one of its operands.

An instance method may end in an ordinary `case` on a named argument
of a parameterless data type. The reader builds the handlers in
constructor order and checks the resulting dictionary even for an
unused instance. The class fragment excludes aliases, nested cases
and dependent motives. It checks elaborated evidence without proving
inference or general type-indexed elimination.
The [equality reader](#checking-a-closed-class-equality) also checks
a restricted dependent case in the entry file.

In the [two-class example](../LF.md#checking-class-methods-in-a-closed-proof),
`[action a, show a]` requests two distinct dictionaries for one type.
The helper must follow both classes and can precede either instance.
[Registration](ClassBundleLower.lean) shares the reader’s 32,768 type
nodes with the generated constructor, case and unpacker types. It
also limits the combined accessor, instance and helper bodies to
32,768 nodes. [Grouped.order](ClassBundleSound.lean) ties every
row to its source prefix, including definitions absent from the graph.
`provide_ok` locates each dictionary in the helper’s binder list.
`View.coherent` checks the caller against the [dispatch table](ClassDispatch.lean)
and `View.judgment` gives the same closed judgment through
[ClosedDispatch.sound](ClosedDispatchSound.lean). Ordinary class goals
also support [public planning](#class-dispatch-from-public-sources).
Standalone foundation equalities retain their single-class scope.
[Class refinements](#typing-the-complete-refinement-package) can
combine methods from several classes.

[unary_prior](ClosedDispatchSound.lean) and
[checkClasses_prior](ClosedDispatch.lean) preserve the original
single-class checks. Otherwise files with and without imports share
[ordered assembly](ModuleClassBundle.lean). Data declarations can
appear between classes, helpers and instances. The checker resolves
each declaration against its source prefix. The internal header
numbers data objects first, then class entries in declaration order.
[checkedDictionary_ok](ClassBundleLower.lean) requires the same
carrier, type and body in the original prefix and the final header,
even for an instance missing from the graph.
[empty_equivalent](ModuleClassBundleSound.lean) proves that adding
an empty import cannot change the ordered verifier’s result.
[Scoped.ordered](ModuleClassScopeSound.lean) identifies each dictionary
argument in the original caller, including under lambdas.
[Supplied.registered](ModuleClassBundleSound.lean) links it to the
same source provider, direct import and checked definition site.
A graph refusal never changes the assembly.

### Checking a closed class equality

With `%use foundation` the final `%synth` can ask for equality between a
closed class call and a visible nullary constructor of the named type.
[The source reader](ClassEqualitySource.lean) keeps the declarations
in order and resolves both the carrier and the expected constructor in
the caller's scope. The [unary adapter](ClassUnary.lean) keeps an
existing assembly when available. It also accepts data blocks after
the class or between instances. Each instance must use a carrier
already declared at its own site. [Earlier.lexical](ClassUnarySound.lean)
checks that its dictionary has the same carrier, type and complete
body in that data prefix and the canonical registration. The chosen
assembly also controls earlier normalization requests.

The [caller check](ClassEqualityCaller.lean) matches
the written names, applications and linear lambda operands before
evaluation. It requires a method call, directly or through a helper.
Each specialization must use the registered dictionary.

[The graph reader](ClassGraph.lean) checks the original equality and
witness addresses. [The closed checker](ClassEqualityClosed.lean) uses
the registered definitions to evaluate the left operand with fuel 256.
[Reading.typing](ClassEqualityTyping.lean) types the selected `refl` or
expanded identity at that exact equality by conversion. Exhausting
the caller or evaluation budget rejects the graph. This adds no
equality route to the Gold proof commands.

The entry may also contain `%norm term : Carrier` requests on named
constructors and class calls with concrete arguments. Each request
needs an already declared class and at least one instance.
[The layout](ClassNormSyntax.lean) retains every request on its side
of the goal. Consecutive requests share one checked declaration
prefix. [Ordered](ClassNorm.lean) records the prefix and answers in
source order, including duplicates. [Result.sound](ClassEqualityTyping.lean)
gives the checked type, empty usage and directed reduction to a
declared constructor. These results remain internal to the checker.

The entry may end its declarations with [pairs of definitions](ClassLawSyntax.lean)
like `restored` and `barrierLaw` in [action.no](../examples/action.no).
The predicate has an erased argument `x` and body `eq A (f x) x`.
The [function](ClassLawAction.lean) must be a closed specialization
of a visible class method or helper, possibly applied to concrete
arguments, with type `A ⊸ A`. The proof takes a linear argument
and performs a dependent case on it. [Resolved.arm](ClassLawSource.lean)
matches each written arm to a distinct constructor of the nullary
enum. [Checked.typed](ClassLawTyping.lean) types the predicate and
the proof with their usage flows after checking `f` on every constructor.
Each pair uses a local signature extension. Neither definition can
supply evidence to another pair or to the final graph.

Normalization requests and these laws share 16,384 units for building,
checking and evaluating their calls. Each request or constructor
evaluation gets at most 256 steps.
Earlier registrations charge the total size of their declaration
prefixes and imports against 32,768 units before rebuilding. A failed
request or exhausted budget rejects the entire graph.

### Class dispatch from public sources

[ModuleClassDeclarations.prepare](ModuleClassDeclarations.lean) reads
the registered profile without projected slots. It indexes each source
body separately and shares [Layout.valid](ClassCertificate.lean) with
the graph reader. `Certificate.closed` applies this context to indexed
evidence and yields empty final usage, validity in every permitted
interpretation and an unblocked goal.

[Grouped.prepare](ModuleClassDeclarations.lean) checks the complete
declaration table and every unpacker without a caller graph.
[Eligible](ModuleApplications.lean) permits this when the single-class
assembly does not apply or when its declarations check and neither
single-class search builds a candidate. Each search uses at most
16,384 work units, including the additional ordered search when needed.
A candidate that fails tagging, rendering or decoding cannot authorize
the additional search. `class_preserved` retains the exact original
target on every prior success. In the extended single-class case
`GroupedProgram.direct` requires an additional replay of the same
input graph by the original closed checker. Both declaration checks
use [Bundle.valid](ClassBundleSound.lean) for the ordered assembly. [Grouped calls](ModuleGroupedPlan.lean) specialize
one visible carrier with every requested dictionary in source order.
[Certificate.demand](ModuleClassValidity.lean) traces each position
to a checked instance from the entry or a direct import. The goal
can have a different result type, as in [the dispenser](../examples/dispenser.lno).

For the single-class assembly, [ModuleClassHeads](ModuleClassHeads.lean)
specializes visible methods and forwarding helpers at a carrier fixed
by their final result.
The dictionary must come from the entry or a direct import.
For ordinary class goals, [the selector](ModuleApplications.lean) keeps
any plan published using visible carriers alone. Only if publication
fails does it try [contextual inference](ModuleClassContext.lean).

At an explicit operand of a visible call, the parent declaration can
fix the carrier of a child call. The comparison uses the actual
argument positions, including earlier hidden binders. It checks the
declared domain against the child's result before substitution.
[Valid.authorized](ModuleClassContextSound.lean) locates that permission
at the operand. A call using a private carrier cannot pass the
permission to its own arguments. See [the example](../LF.md#checking-class-methods-in-a-closed-proof).

[TypedPlan](TypedPlan.lean) tracks the linear uses of each alternative
and recovers its choices from the term. For every checked assignment,
[Program.replay](ModuleClassPlan.lean) proves that the term refers to a
method, possibly through a helper. This follows syntactic references
even if a helper discards the result of a call.
[GoldModules.class_evidence](GoldModulesSound.lean)
combines this requirement with the indexed judgment on the same term.
See [the swatch commands](../proof/lean/README.md#checked-class-dispatch)
and the [ideal oracle assumptions](../SOUNDNESS.md#lf-inhabitation-from-the-source-alone).

[ModuleSearch.dispatch](ModuleSearchSound.lean) gets a checked assignment
for every published class dispatch plan. [ClassAssignment](ClassAssignmentSound.lean)
selects a minimum-size caller from that plan. The count includes every
variable or global occurrence, lambda, pair and application. Applying
the erased carrier adds two nodes, and each dictionary adds its
reference and application. Type annotations and the bodies of named
helpers contribute no extra nodes.

Each [typed row](TypedPlan.lean) retains the cost and a delayed
[ordinal encoder](ChoiceBest.lean). A union keeps its left branch on
ties. An application or pair combines the two minima at the required
usage footprints. Only the selected digits are needed for the default
record. `Exact.least` compares the result with every checked assignment
on the selected plan. Search bounds still limit which terms reach the
plan. Explicit records, including ordinal zero throughout, keep their
own terms. A supplied graph must project to the same words to link to
a particular record.

[The Gold writer](GoldLFSearchSound.lean) uses the plan's original
claim and checks arithmetic admission separately in each mode.
For compiled behavioral refinements, `refined_ready_iff` and
`mixed_ready_iff` characterize preparation in both modes by reachability
on the selected table. Ordinary class callers still need a separate
arithmetic admission check.

#### Reading class callers

`--spine-proof [RECORD] SOURCE` reads the given full or compact
record, or uses the same assignment as `--spine-values SOURCE`.
[Name resolution](ClassReadNamesSound.lean) ties printed labels to
their original slots in the entry scope. Imported names keep their
qualifiers. [Readback](ClassReadback.lean) prints visible carriers
in braces and can recover a private carrier only when a public
operand fixes it. Dictionaries stay anonymous.

Lean reads the emitted text again and checks the resulting indexed
term and the exact input words. [The command laws](ModuleProofSound.lean)
connect those words to the selected plan and any linked graph.
The display limits are depth 256 and 256 KiB. A display failure
leaves the checked assignment intact.

### Class functions on finite data

In the [color example](../proof/lean/README.md#checking-a-class-function-on-one-input),
`x => step x` has the required linear type but maps `red` to `green`.
The predicate requires `amber`. In the [barrier example](../LF.md#one-function-for-both-barrier-positions)
the same function must restore both `lowered` and `raised`. The predicate
joins the two equations with `&`. [RefineSource](RefineSource.lean)
resolves the common carrier and every constructor in the original entry
scope. [Request.origin](RefineSource.lean) ties each written equation
to the corresponding resolved pair. The class checker works on the
underlying function type. The [package](FoundationSamples.lean) keeps
the grouping and order of the equations.

[ModuleClassTransitions](ModuleClassTransitions.lean) specializes
visible linear methods and eligible helpers at the same carrier and
dictionary. Each pair of a constructor and a specialized operation
needs a computed result in that data type. [ClassEvaluation.forward](ClassEvaluation.lean)
gives a directed LF reduction for each successful evaluation. A stuck
or over-budget evaluation rejects the plan.

[UnitFlow](UnitFlow.lean) conserves one unit across a layer of edges.
Outgoing edge indicators sum to the current state vector. Incoming
indicators sum to the next one. Over natural numbers this forces a
single edge at each layer, including when several operations have the
same result. The path can stop only at the requested output. The
remaining edges loop at the padding state.

[SyncPath](SyncPath.lean) uses one lane per distinct resolved input
and output pair. Exact repeats share a lane. At each step and for
each action, [Marginal](Marginal.lean) equates the sum of its real
edge indicators in every lane to one shared value. A chosen action
therefore agrees across all lanes, and they all stop at the same step.
Two different outputs for one input cannot both hold by
[consistent](ObservationHorizon.lean).

Each nonempty row uses a balanced sum. [equation_iff](BalancedSum.lean)
fixes every intermediate value and [depth_le_iff](BalancedSum.lean)
bounds the depth by `D` exactly when the row has at most `2^D` inputs.
For one distinct pair, [single](SyncPath.lean) recovers the original
[PathTape](PathTape.lean) block. Multiple pairs add the shared sums.

For `n` constructors and `d` distinct inputs the planner first tries
`H = n^d` calls. [original_preserved](ModuleApplications.lean) keeps
the exact tagged bytes whenever this succeeds. If compilation fails,
[select](ModuleApplications.lean) reuses the transition table and
tries the following bound when it is smaller. Let `k` be the lesser
of `d` and the number of distinct requested outputs.

```
H = n^(d-k) × n × (n-1) × … × (n-k+1)
```

Pick one input for each distinct output of a successful chain.
Those inputs must remain distinct at every step, as in the
[compass example](../LF.md#restoring-four-headings). The remaining
inputs can each occupy any state. [joint_tight](ObservationHorizon.lean)
keeps the first call and removes loops from this simultaneous run.
The planner builds only the lanes. It skips bounds above 4,096.

After successful compilation, [snapshot_iff](ModuleClassReachability.lean)
proves that the tagged plan has a passing assignment exactly when
one nonempty sequence of calls meets every equation. Graph projection
still requires the exact submitted chain.

With `p` distinct pairs and `m` action labels, a plan with multiple lanes
needs at least the following number of slots before the public frame
and the intermediate sums within the lanes.

```
p * ((H + 2) * (n + 1) + H * n * m + 2 * H)
  + H * m * (1 + p * max(0, n - 2)) + 2
```

[capacity](SyncPath.lean) checks this lower bound before allocating
the lanes. The [final reader](PlanText.lean) checks the entire tagged
plan against 4,096 slots, 16,384 gates and 262,144 bytes.
[Evaluation](ModuleClassTransitions.lean) measures each transition
once. Each candidate checks the [measured costs](ClassEvaluation.lean)
against its per-action allowance. This is at most 256 steps and
must fit a 16,384-step budget split over the larger of the transition
count and `H` times the number of written equations, including repeats.

Every successfully compiled single-class endomorphism refinement
passes padded writer preflight for the public source. [refined_sizes](RefinedAdmission.lean) proves the
size limits separately from [refined_cap](RefinedAdmission.lean).
The [slot budget](ModuleClassLimits.lean) bounds the row depth at the
given horizon. [geometry](SyncWidth.lean) bounds the parallel lanes
and then the shared sums. [retained_bits](FlowAdmission.lean) accounts
for byte rounding and replayed additions without assuming a submitted
assignment satisfies the gates. The result is at most 253 bits and a
zero cap. [certified](RefinedAdmission.lean) supplies the producer's
`PaddedSource`. By [padded_graph](RefinedAdmission.lean) the writer
prepares a job exactly when graph projection succeeds. The sampler
can still refuse after preparation. See the [proof commands](../proof/lean/README.md#checking-one-function-on-several-inputs).

For one call the graph can supply `twice` or `x => twice x`.
[SyncPath.finish](SyncPath.lean) appends two private cells whose
sum equals the first lane's second-layer padding bit. The pair is
`(1,0)` for the bare function and `(0,1)` for a one-call lambda.
A longer chain forces `(0,0)` and requires a lambda.
[soundForm](SyncPath.lean) recovers the choices and
[completeForm_bits](SyncPath.lean) encodes each permitted chain and
form using bits. [decode_exact](ModuleClassPath.lean) recovers the
original typed function without an eta conversion.

[ModuleClassPath.realize](ModuleClassPath.lean) proves that the
erased function computes each requested result. [readSamples](ClassGraph.lean)
checks the goal and package. The package can use `pack` or its Church
expansion `b k => k F E`. The erased evidence `E` follows the conjunction
tree. Each leaf can independently use `refl` or its expansion `p z => z`.
[Intro.expand](FoundationSamplesSound.lean) unfolds the
[installed definitions](FoundationClass.lean).
[Intro.opened](FoundationSamplesSound.lean) recovers the same function
and evidence when the package is consumed. General conversion, other
equality proofs and quotient operations are outside this fragment.

For a [supplied graph](../LF.md#refinement-and-behavioral-quotients),
`--verify-closed` checks the package and evaluates only the calls
in the supplied function on every written input.
[Witness.forward](RefineClosed.lean) proves the reductions. The checker
validates unused declarations, limits graph size and shares its
evaluation budget across the calls and written equations. It can
accept chains longer than the planner's horizon.

[Projection.direct](GoldModulesProducer.lean) proves that every successful
projection of a class refinement passes this direct check on the same
source and graph. [GoldModulesWriter.prepare_direct](GoldModulesProducer.lean)
ties that result to the bytes supplied to the writer before proof generation.

#### Searching for a class function

For an admitted class-function refinement, `--spine-values SOURCE`
prints a full `$values` assignment. [Search](ModuleClassSearch.lean)
uses one sequence of permitted calls for all observations. It finds
a shortest **nonempty** sequence, counting a helper as one call.
A one-call answer uses the bare function. Longer answers use a lambda.
[Assignment replay](RefinedAssignment.lean) recovers that precise
caller from the emitted words.

Run this example from the repository root after building `no-check`
and `no-lean`. The helper reaches `amber` in one call. The supplied
graph instead applies `step` twice.

```sh
d=$(mktemp -d)
lean=formal/.lake/build/bin/no-lean
cat > "$d/find.no" <<'NO'
%use foundation
%data color : type where
  red : color
  green : color
  amber : color
%class action a where
  step : a ⊸ a
twice : [action A]. A ⊸ A
twice x = step (step x)
%instance action color where
  step c = case c of
    red => green
    green => amber
    amber => red
%synth findAction : refine (color ⊸ color) (f => eq color (f red) amber)
NO
"$lean" --spine-plan "$d/find.no" > "$d/plan"
"$lean" --spine-values "$d/find.no" > "$d/short"
"$lean" --link-spine "$d/find.no" "$d/plan" "$d/short"
cat > "$d/term" <<'NO'
findAction = pack (color ⊸ color) (f => eq color (f red) amber)
  (x => step (step x)) (refl color amber)
NO
target/release/no-check --compile-proof "$d/term" "$d/find.no" > "$d/dag"
"$lean" --spine-values "$d/dag" "$d/find.no" > "$d/written"
"$lean" --link-spine "$d/find.no" "$d/plan" "$d/written" "$d/dag"
```

Both links print `accept spine link`. The same plan accepts both
assignments. The four-file link also checks the caller, so replacing
`"$d/written"` with `"$d/short"` in the last command fails. With a DAG,
`--spine-values` checks that graph and rejects a bad one without searching.

[The search result](RefinedSourceSolveSound.lean) distinguishes
an unsupported source from an admitted plan with no permitted path.
The latter rules out every nonempty sequence of the available actions,
even beyond the plan horizon. It leaves other LF proofs open.

#### Reading the caller as LF text

`--spine-proof SOURCE` prints an LF certificate for the shortest
sequence found by the same search. Pass a full `$values` or compact
`$boundary` record before the source to print its own caller instead.
With the files above, try both forms.

```sh
"$lean" --spine-proof "$d/find.no" > "$d/found.term"
target/release/no-check --verify-proof "$d/found.term" "$d/find.no"
"$lean" --spine-proof "$d/written" "$d/find.no" > "$d/read.term"
target/release/no-check --compile-proof "$d/read.term" "$d/find.no" > "$d/read.dag"
"$lean" --link-spine "$d/find.no" "$d/plan" "$d/written" "$d/read.dag"
```

The first file uses `twice`. The second keeps `X => step (step X)`.
Both use the Church introduction `R K => K F E`. The caller `F` comes
from the plan. The printer supplies the erased proof `E` in the order
and grouping of the equations. For a longer example,
`"$lean" --spine-proof examples/relays.lno` prints all fourteen pulses
that align the [two clocks](../examples/relays.lno).

[RefinedProof.linked_iff](RefinedProofSound.lean) relates successful
readback to the three-file link for the admitted plan.
[record_exact](RefinedProofSound.lean) recovers the original calls and
the choice between a bare function and a lambda. The CLI reads up to
1 MiB for a record. An invalid record fails without starting a search.

[RefinedReadback.layout](RefinedReadbackText.lean) proves that the LF
tokenizer with angle brackets enabled reads exactly the script’s tokens
and one virtual stop. The [named script](RefinedReadbackSemantics.lean)
resolves each method or helper in the entry scope, recovers its anonymous
dictionary and yields a typed package with empty final usage. For a fixed
compiled refinement, [render_unique](RefinedReadbackUnique.lean) shows
that identical output implies identical assignment words. Full and
compact records can encode those same words.

Equivalence with Rust parsing and elaboration remains unproved.
The Rust checker has a separate step budget. For deeply nested
predicates `--verify-proof` can require a larger `--steps` value.
Even a checked term may exceed the graph depth limit when re-encoded
by `--compile-proof`.

#### Moving between data types

[MixedTransitions](MixedTransitions.lean) numbers constructors in blocks
by type. A label identifies a visible operation and carrier, with all
required dictionaries supplied in order. It has edges only from
constructors of its domain. [MixedHead](MixedHead.lean) checks the
actual LF product at each label once. [MixedPath](MixedPath.lean)
requires the same labels in all observation lanes. A bare head and its
lambda expansion have distinct openings.

[The length bound](ObservationBound.lean) adds the tuple counts for the
individual types. With `d` distinct inputs and `k` distinct requested
outputs capped at `d`, a type of size `n` contributes
`n^(d-k) × n × (n-1) × … × (n-k+1)`, or zero when `k > n`.
In [the panel example](../LF.md#reading-the-panel-after-feeding) the
two inputs need different outputs. Each three-element type contributes
six ordered pairs, giving a horizon of twelve calls. A transition
must be defined and evaluate within budget at every constructor of
its domain. Exceeding a planning or evaluation limit leaves existence
open. Direct replay of a supplied graph can still succeed.

An unrelated device can make this calculation too large. For example,
the [imported dispenser test](../tests/gold_spine.py) also declares
a six-position wheel with `hold : a ⊸ a`. No sequence from `dispenser`
to `lamp` can visit a wheel position. If the full layout exceeds a
public state, horizon, transition or slot budget, the compiler can
instead keep the endpoints and the types reachable from the input
that can also reach the output. It checks the compact layout against
the same limits before evaluating the remaining transitions.

The [slot lower bound](MixedTransitions.lean) includes the exact
packed source, both module tags and both function-form cells. It also
counts the mandatory state vectors, edge indicators and outgoing
addition cells in each observation lane. For multiple lanes it adds
the shared label cells. This can detect overflow when only the
source text grows.

Once every transition has evaluated, the [exact slot count](SyncSlots.lean)
also includes incoming sums, stopping at a target and the internal
sums for shared choices. For example, several wheel positions giving
the same reading can require more incoming additions. A full layout
that now exceeds the slot limit can still compact once.
[The compiler](MixedTransitions.lean) reuses each retained transition
by its original label and source constructor and checks its destination
against the new dense numbering. It never evaluates that transition
again. Final publication checks the actual layout.

[The selection proof](ModuleApplications.lean) preserves every previously
published target, including plan bytes and caller records. The
[original label sequence](MixedSemantics.lean) retains its declaration
slots, carrier and ordered dictionaries. The source frame and checks
of unused bodies and dispatch heads still cover the entire snapshot.
An invalid declaration, failed reduction or rejected graph never
selects a different layout.

[The payload proof](MixedPayload.lean) composes the literal LF
products under both package presentations. Every intermediate step
consumes the same single argument and preserves the surrounding
resources. [Projection.mixed](GoldModulesProducer.lean) identifies
the decoded term and the raw payload at the original graph addresses.

[The source search](MixedProblem.lean) finds a shortest nonempty
sequence of calls on the admitted table. [The assignment proof](MixedAssignmentSound.lean)
shows that failure excludes such a sequence even beyond the plan's
horizon. This conclusion excludes no other LF proof forms. A planning
or writer refusal carries no such conclusion.

For either layout, [mixed admission](MixedAdmission.lean) proves the
size bounds and zero cap from the compiled plan. The [writer](GoldLFAdmissionSound.lean)
uses that same plan in plain and padded modes. For a submitted graph,
[job preparation](GoldLFSearchSound.lean) succeeds exactly when the graph
projects to a record. The record can differ from the one search selects.
[NativeInputWithMixed](GoldLFSearchPrivacy.lean) includes these refinements
in the padded readiness guarantee. A prepared job can still fail during
sampling.

For [the winch](../examples/winch.lno), `--spine-proof` can print
either the source-only solution or the caller in a full or compact
record. [ClassReadback.mixed](ClassReadbackSound.lean) reads the
printed Church introduction back, reconstructs every ordered dictionary
from the original scope and matches the exact input words.
[The command laws](ModuleProofSound.lean) prove the typed package
for both forms and shortest length for source-only output. The same
depth and byte limits apply as for ordinary class callers.

### Typing the complete refinement package

[RefineClosed.typed](RefinementTyping.lean) reads the goal and term
named by the final `bind` row. In the [source signature](RefinementSignature.lean)
it derives `Subject.Replay.Has` for the goal at `type` and for the
submitted term at that goal. Both usage checks finish with an empty
context. The method and dictionary types come from their
[registered slots](RefinementLookup.lean). The [payload check](RefinementPayload.lean)
also works under the two extra binders of a Church introduction.

For [the panel example](../LF.md#reading-the-panel-after-feeding),
[MixedSource](MixedSource.lean) resolves the inputs at `dispenser`
and the outputs at `lamp`. Both types must be visible enumerations
with nullary constructors. [The source selection](MixedClosed.lean)
preserves the previous checker for every accepted unary request,
including its graph refusals. The ordered assembly checks every body,
including those absent from the submitted graph.

[GroupedActions](GroupedActions.lean) checks a bare method or helper
or a nonempty chain of linear calls with matching intermediate types.
Each call requires a visible carrier and all its authorized providers.
Each call on each listed input receives at most 256 reduction steps
out of 16,384 shared steps, counting repetitions.
[MixedTyping](MixedTyping.lean) retains the original package, function
and evidence rows. Raw payload replay charges the caller and the
declared type of every reference against 32,768 nodes.

The first erased argument to `refine` is the function type `A -o B`.
[Has.productArg](SubjectFlow.lean) requires a product of object sort.
[Formation](RawFormation.lean) checks its domain in the original context
and its codomain under the binder. A kinded domain requires grade zero.

The second erased argument binds one unrestricted function in the
predicate. For example, both leaves of
`f => eq gate (f lowered) lowered & eq gate (f raised) raised`
refer to this same binder. `Has.familyArg` requires a small domain and
a body built from object types and additive products. The
[introduction proof](FoundationTyping.lean) preserves the exact grouping
and repetitions. Each leaf can use reflexivity or its expanded proof.
Both branches of every evidence pair leave the same incoming resources
untouched. The package consumes its live function once.

`Subject.Replay.Has` treats classes as ordinary LF families. The
[Rust kernel](../src/core/lf.rs) also requires implicit, unrestricted
binders for registered class constraints. Here `Has.productArg` applies
only to the linear function type between the two public data carriers.
[Class checking](ModuleClassHeads.lean) and the [ordered registry](ModuleClassValidity.lean)
separately validate the required dictionaries and their providers. General Rust kernel equivalence remains
unproved.

[Holds.refinement](GoldRefinementTyping.lean) gives one function usable
with either outer introduction and all independent choices of leaf proof.
[Projection.typing](GoldRefinementTyping.lean) and
[issue_typing](GoldRefinementTyping.lean) identify the presentation
and function actually supplied to the writer. The public claim leaves
those choices open. `introduced_leaf` recovers the single-equation
judgment. Class declaration bodies retain their indexed checks.
The package proves the equalities in the written predicate.
General LF elaboration remains outside the typing theorem.

### What a decoded function does on other inputs

[RefinedModel.model](RefinedModel.lean) interprets the checked class
signature in the [least model](FamilyModel.lean). Class registration
[preserves the source data blocks](ClassLower.lean), including their
constructor slots. The carrier is inhabited. Its [constructor trees](SubjectModel.lean)
are exactly the nullary nodes at those slots, so distinct constructors
remain distinguishable even when they have the same type.

[RefinedModel.assignment](RefinedModel.lean) decodes the caller from a
passing assignment without a graph. Running its [sequence](RefinedTable.lean)
on every constructor gives a total function satisfying the written
equations. Each application typechecks with empty final usage. Applying
the payload directly or through any supported package gives a directed
reduction to the same output. `Denotes.unique` fixes this table for the
decoded caller. Different witnesses can disagree on unlisted inputs,
as in the [barrier example](../LF.md#one-function-for-both-barrier-positions).
Confluence of arbitrary LF reductions remains open.

### From a compiled refinement to a release

[RefinedCorrect](RefinedCorrect.lean) starts with a successful snapshot
compilation and its refinement branch. For example, apply
`reachable_iff built front` with `built : target snap = some t` and
`front : t.front = .refined r`. One nonempty sequence of authorized calls must
meet every listed input and output pair. The left side places no length
bound on that sequence. The right side gives a bounded sequence, one
typed function that follows it and a derivation for each supported way
to package that function. `recovered` uses the precise assignment cells
of the submitted graph, preserving the function even if a shorter
sequence would also work.

* **Verifier.** If no common sequence exists, `no_job` rules out padded
  writer preparation. In either mode `unreachable` bounds acceptance by
  [GoldSpine.ObserverBound](GoldSpineSound.lean). For example, `conflict`
  gives both results when the same input has two different required
  outputs. The bound uses the verifier monitor's query count and window
  bound. `reports` applies the same accounting to a false typed claim.
* **One padded release.** `prepared` identifies the exact typed graph inputs.
  `issued` requires the suite's `NativeJoint.Xof` law. For the finite ideal
  populations in `release`, the prelude and probe require budgets `Q` and
  `N`. One simulator covers all projected graphs for that public source.
  The [cost](GoldWriterPrivacy.lean) includes the reader calls and nonce
  history. For a pool of size `n`, the refusal fraction is bounded by
  `GoldPaddedRate.price n (2^20 + 68) / (2^256 * n)`, including selector
  exhaustion. The observation keeps refusals, logs and the public verdict.
* **Adaptive batches.** `batch` assumes one projectable graph and the
  [call budgets](LinkedBatch.lean). Every actual request must supply a
  typed graph, including a request that gets refused. For `m` attempts,
  the margin uses `N + m * GoldFinish.perFile 256` after the prelude.

The verifier, single release and batch have separate populations and
bounds. The simulation results use the finite ideal model. They give
no concrete zero-knowledge guarantee.

### Selecting a defined handler

An inner case can select `make` itself as the method. For a first
constructor carrying `i x y` and the pair `<make,save>`, dispatch
produces `(fst <make,save>) i x y`. Selection gives `make i x y`.
Opening its definition reaches `send i y x` while the outer case
still waits for the subject.

[DefinitionHandler.lean](DefinitionHandler.lean) requires the same
demanded occurrence in the real and opaque caller graphs. It checks
the method graph against the original declaration even if the body
moves to a new address. The proof carries the selected term's evidence
into the existing definition check. The inner operator, outer operator and
definition share one registry. Equal projected slots must name the
same family and mode. The reached graph keeps the outer handlers and
all ambient binders. In one test the two arms share the same
`make` node. Reversing just the projection still fails, even though
the selected function would have been the same. Only the original
caller and the closed definition require event openings.

### Composing weak-head steps

Suppose the selected arm is `n f p q => f n p q`. The first
[Rust trace](../tests/bench/method.rs) supplies the function `make`
as a field. Projection exposes the arm, four beta steps supply the
fields, unfolding exposes the body of `make` and three more beta
steps reach a constructor. Supplying `j u v => make j v u` instead
adds three steps and exchanges two independent linear arguments.
An outer handler captures another linear variable throughout.

A higher-order field can also be used twice. With `f = g => fst <g,g>`,
the method `f (f make) n p q` takes thirteen transitions. To check
the outer application, [ObjectField.lean](ObjectField.lean) carries
the known shape of `make` into the lexical slot of `g` and projects
the result of `fst`. This check leaves the inner redex in place.
The normalized arrow must agree with the slot estimate. A visible
term occurrence rules out an erased binder. An occurrence confined
to an application argument cannot establish that fact because the
argument could be an erased type or motive.

[WeakHead.lean](WeakHead.lean) computes a transition from the current
term and follows only the elimination spine. One transition contracts a
beta redex, unfolds an earlier registered definition or selects an
additive component. [HeadMotion.lean](HeadMotion.lean) transports the
evidence through the remaining applications, projections and scrutinee
positions, including conversions in intermediate proofs.
`runSteps_add` and `applySteps_append` permit splitting at any checkpoint.
`terminal_unique` gives the same terminal trace for any successful bound.

[WeakCase.lean](WeakCase.lean) starts with the checked dispatch.
`Dispatch.nearest` splits the original path at the closest waiting
subject. In `outer ((inner x y) z) handlers u`, an inner case with
result type `a -o packet i` can consume the suspended argument `z`.
The handler tuple and `u` stay in the caller. A projection on the
inner result can also select that function before it takes `z`.
The evaluator tests use the same indexed operator twice and reject
a type-correct exchange of `z` with `u`.

Each action label and expanded graph is compared to the computed
state under the original lambdas and waiting frames. Every retained
definition must still have the same body. The comparison ends at the
registered outer constructor call, before the next case dispatch.
`Path.agree` fixes the split, trace and endpoint independently of
the supplied graphs. `observed_weak` preserves the original indexed
goal and resource run at every checkpoint using just the caller
and definition openings.

The comparison accepts 1–256 transitions. Each computed term is
bounded to 32,768 nodes and depth 256. After substitution a natural
argument still needs a readable arithmetic expression. A derived
application can also have an unknown result shape, in which case
replay stops. For example, in `(g => fst <k,g>) make`, the shape comes
from the captured slot `k`. If that slot is natural the application
cannot be passed as an ordinary object. The source reader still accepts one explicit definition.
Sum-branch dispatch remains open.

### Resuming at the next case

[CaseChain.lean](CaseChain.lean) reuses the same path check at
successive dispatches. Each leg ends at the next saturated case.
`Handoff.resume` identifies that case as the next starting point,
including the surrounding lambdas, every waiting handler and the
written index expressions. The operator keeps its registered family
and mode across changes of graph address.

A handoff needs the definition to remain in the reached graph. The
checker reuses the body and source header. An opaque view of the
reached graph lets the ordinary annotation pass recover the next
input. This view must expand to the computed term, have the same
focus, global types and goal, and pass the indexed verifier. The
initial caller and closed definition supply the only event openings.
`AtRoot.preserves` gives the original goal and resource run at every
checkpoint. The entire chain shares the 256-transition limit.

In the [evaluator comparison](../tests/bench/method.rs), two swaps
and two identity applications lead to identical final graphs. The
fields differ at the intermediate call. Crossing those calls fails,
as does substituting `add i 2` for the convertible hidden operand
`add i (add 1 1)`. The comparison stops before dispatching the last
waiting case.

`NO-EVENTS-2` records the public type in a single `goal` row. The
[event checker](IndexEvents.lean) resolves each variable against its
own lexical context. The same raw graph variable may stand for a
natural, a type, a motive or an object in different scopes. The inferred root
type must agree with the source goal after normalization. A separate
proof of equivalence with the Rust parser and producer remains open.

`No.IndexEvents.sound` proves that acceptance supplies evidence for
the decoded source goal. The checker decodes the public graph, checks
row framing and replays the derivation. `IndexEvents.Reads` relates the
evidence to the `NO-LF-1` root.
Even a constant family requires the selected argument to match the
graph. Quantitative verification from an empty linear context leaves
no residual resources. Opaque object declarations remain unrestricted
assumptions.

[EventUsage.lean](EventUsage.lean) derives typing and resource use
directly from replay. For every completed term in a replayed prefix,
`term_typed` gives one reading of the graph node that checks at the
normalized row type and uses the recorded linear footprint in its scope.
A variable counts only binders of its own kind to get its evidence index.
Its resource slot counts all intervening linear binders, both natural and
object. At the root, `witness_typed` gives a reading that checks at the
decoded goal, with zero footprint and an empty residual. `witness_holds`
derives the goal under the declared assumptions. These proofs require
only the decoded statement and successful replay.

For an [erased object argument](../BACKEND.md#fixed-width-events),
`erased_typed` recovers a scoped reading that checks at the normalized
row type. Its neutral terms use object variables, globals, applications
and projections. The footprint is zero for the entire erased flow.
A backwards pass over the rows identifies the erased occurrences.
Replay checks each phase against the typed parent and separates erased
results from live ones. A shared graph node can occur in both phases.
The arithmetic plan derives the same boundary from the annotated term,
independently of the row stream.

[EventOrder.lean](EventOrder.lean) derives two more facts from successful
framing. The recorded dimensions bound the actual raw types reconstructed
by replay, including the result of a pair. The flags record which terms
can be read without an expected type. An application needs that flag on
its function, a projection or case analysis on its subject. A pair can
synthesize its type exactly when both components can. This matters even
when every reference and type in a proposed derivation is in scope.

[EventReadback.lean](EventReadback.lean) uses these facts to construct
an annotation at each admitted demand. A handler for `p (add 3 4)` may
check against a demand for `p 7`. Its term still agrees exactly with the
graph. `EventText.graph_depth` supplies a decreasing depth bounded by
256 for every edge followed by annotation. At the root,
`IndexEvents.canonical_reading` proves that a decoded statement and
successful row replay give a successful `program` with checked typing
and zero linear footprint. Consequently event validation omits the
independent annotation and verification passes. `validate_eq` proves
that restoring them gives the same answer for every input. The planner
still needs graph annotation to construct the arithmetic statement
before receiving any event rows.

The two consumers of the rows share one fold. `--event-values` collects
the weight and count words, while `--verify-events` keeps only the table.
For a live `narg`, [replay](IndexEvents.lean) sorts the linear binder
addresses from the original expression and checks them against the
strictly descending use list. Each occurrence counts, including shared
subtrees. The producer emits the weight and count of each live node in
reverse postorder for the [existing arithmetic gates](EventProof.lean).
A graph can pass replay and exceed the separate event plan limit.
`IndexEvents.consume_map` proves that mapping the accumulator commutes
with replay when it commutes with each write. Erasing the output this
way preserves success and failure, including rejection at the last row.

Two substitution laws connect the raw rows to the typed reading.
[EventClosed.lean](EventClosed.lean) proves that extending a mixed
telescope preserves the types of opaque global declarations. For
scope, lift successor through each kind of binder. The resulting
renaming fixes a type exactly when every free index refers to an
available slot of its own kind. `program_of_annotation` proves that
after statement decoding, successful annotation already supplies
a scoped program. Event validation can omit the final scope traversal.
The general `program` entry point still checks arbitrary input contexts.
[IndexNormal.lean](IndexNormal.lean) proves that normalizing a body
before natural, type or motive substitution gives the same normal
result as substituting first. This covers a function domain specializing
to `nat`, which introduces an index binder and raises its codomain.

[IndexBounds.lean](IndexBounds.lean) measures each substitution before
expanding it. `fitsNat_iff`, `fitsType_iff` and `fitsMotive_iff` prove
that the checks agree with measuring the full instance, counting every
occurrence of the argument before arithmetic folding. The limits are 32,768
nodes and height 256.

For case analysis, each `handler` row checks the inferred type of
one alternative against its required linear arrow. The `arms` row
requires the two alternatives to have identical footprints. Only
a matching `cases` row can supply the subject and combine its
disjoint footprint with the handlers' common footprint.

For [natural indices](../BACKEND.md#natural-indices), the term
`build n p q` in [dependent.no](../examples/dependent.no) spends `n`
once even though its value also occurs in the types of both premises
and the result. Erased arguments are checked for scope before their
footprint is set to zero. The constructor in [push.no](../examples/push.no)
binds both an erased length and an erased element type. A `fiber` row
extends the family application by one argument. The [type equations](IndexTyping.lean)
compare the family, the ordered argument sorts and each value, including
the operators in open index expressions. Closed additions and
multiplications are evaluated before comparison.

An [ordinary motive](../BACKEND.md#erased-motives) occupies one lexical
slot regardless of its arity. During annotation the expected product
supplies that arity. During replay the corresponding checked bind row
supplies it. `IndexEvents.matchesWidths_iff` characterizes the checks
on outer motives captured by a type or motive argument. The check runs
before specialization, even if the argument disappears. The [event
tests](../tests/events.py) redirect a binary family to a unary one in
both the graph and the rows while leaving the result type unchanged.

In [transpose.no](../examples/transpose.no), the fold takes the
[erased motive](../BACKEND.md#erased-motives) `i => vec m (vec i a)`.
`No.IndexEvents.motiveArg_iff` requires a lambda in the graph and checks
its body as a type under a fresh natural index. `No.Index.instantiate_motive`
proves that substituting this body for `p` interprets each `p k` at the
value of `k`, including under further quantifiers. The result establishes
the declared LF type and linear consumption of the input under the
library assumptions. The library declarations give no equations for
the contents of the resulting vectors.

For this single binding, the [event proof commands](../BACKEND.md#proving-typing-and-linear-usage)
use the same graph and source. Only `--event-values` needs the seven-field
rows. `--event-plan` and `--link-events` resolve each occurrence in its
own public context. The linker checks the supplied plan against the
regenerated one and checks every integer equation after expanding any
compact opening.

In [DataBinding.lean](DataBinding.lean), `No.EventText.case_used` relates
selection of a family to a graph reference to its generated `_case`.
The manifest includes the selected constructor declarations before
index normalization. `No.EventProof.Judgment.public_slots` locates the
packed graph and manifest in the arithmetic plan.
`No.EventProof.linked_manifest` recovers the decoded source, graph,
manifest and valid judgment from a successful link. For each selected
family it also recovers the generated, closed case type. These statements
leave injectivity of the byte encoding and equivalence with Rust's
source reader open.

`No.EventProof.values_evidence` proves that the emitted record decodes
to the exact inputs extracted from the rows for that source and graph.
Those inputs satisfy the plan's integer equations and yield the
corresponding judgment. In the Core fragment, this includes a syntactic
`Has` derivation. With an empty global object context,
`No.EventProof.closed` recovers closed quantitative evidence.

For an indexed header or graph,
[`No.EventProof.linked_program`](OpenedProgram.lean) recovers the
exact program used in the linked judgment. The statement, annotation,
plan, reconstructed input words and verified LF term all belong to
that same source and graph. A leading erased natural in the resolved
goal suffices to select this branch.

[`No.VectorLaw.opened`](VectorLaw.lean) applies this result to the
[vector projection](../LF.md#element-order-in-transpose). The accepted
full or compact link and recognized fold establish the cell order of
the original program under the five operations’ list laws. The link
alone leaves the behavior of the declared operations open.
[The comparison](../tests/vector_law.py) exercises both openings
without supplying event paths, including two distinct graphs with the
same normalized projection.

[EventTyping.lean](EventTyping.lean) and [IndexTyping.lean](IndexTyping.lean)
derive typing from equalities of constructor tags at each lexical read
and specialization. The planner retains the core typing judgment when
the source and graph both lie in the core fragment. The indexed
judgment additionally interprets each ordered family application.
Type abstraction lifts the surrounding object types. Specialization
uses [capture-avoiding substitution](Index.lean) under nested quantifiers.
Type and motive abstraction and specialization leave linear usage unchanged.
[UseCount.lean](UseCount.lean) derives the linear footprint from
equations for the weighted sum and the number of uses.
[EventProof.lean](EventProof.lean) combines both
checks on the same annotated term. A plan can exist even when its type
or usage equations are inconsistent. The source reader and annotation
pass can still reject malformed graphs or unsupported syntax before
generating equations.

For a fixed public event graph and source,
[EventAssignment.lean](EventAssignment.lean) computes the only possible
integer input list from the annotated usage flow. `plan_assignment`
proves that every accepted assignment equals this candidate, including
the intermediate doubles for binders. `checked_unique` extends the
result to the expanded cells. Omitting the assignment from verifier
inputs therefore does not hide these integers from someone with the
public graph and source. The result does not require a unique spelling
of the record or a unique producer event table.

### Linear applications from the source alone

The [spine commands](../BACKEND.md#linear-applications-from-the-source-alone)
build the arithmetic plan from the public source. Only the producer
reads the LF graph. [Exchange](../examples/exchange.no) has a fixed
local function and two linear arguments. [Route](../examples/route.no)
uses indexed library functions and two additive arms. A compact
opening reveals the binder order in each arm.

[`Applications.readback`](Applications.lean) starts with successful
`--spine-values DAG SOURCE`. The producer annotates the supplied graph using
`EventProof.program` for Core or `IndexEvents.program` for mixed binders.
It projects that evidence into the chosen plan and checks that the
opening reconstructs the same evidence. The theorem gives the graph
reading, the quantitative judgment and a successful source-only link.
The three-file link proves inhabitation under the source assumptions.
With a fourth file, [`Applications.graph_record`](Applications.lean)
accepts exactly the openings that recover the graph producer’s full
input vector. [`graph_readback`](Applications.lean) proves the
source-only link, quantitative validity, the occurrence reading and
equality with the actual annotation. The graph is read after the
plan has been selected.

`CheckEvents.Reads` and `IndexEvents.Reads` follow graph occurrences
in their binder contexts, including application order and the
explicit arguments read in those contexts. They leave some annotations
open, including an application’s inferred domain and grade.
`Program.Annotated` fixes the output of the corresponding event
annotator, using the graph’s own projection profile for mixed terms.
It does not assert a unique DAG encoding.

[Permutation.lean](Permutation.lean) characterizes the orders that
use each input once at the required type. For a class of equal types,
count the reads and add their power-of-two weights. The sum must be
the mask of the original binder ranks in that class. With exactly
as many reads as set bits, a carry is impossible.
[PermutationTape.lean](PermutationTape.lean) checks each weight by
factoring `2^(n-1)` for a nonempty block of `n` reads and computes a
separate total for each class. The highest legal rank is `n-1`, so
every original rank still has a unique complementary factor.
`PermutationTape.record_iff` proves the converse for the arithmetic
block. An order produces an accepted standalone record exactly when
it assigns each supplied position once at the required type and there
are at most 256 positions. At a nonzero offset, `capacity` accounts for
the exact number of slots up to the 4,096-slot limit. Each partial sum
is bounded by its class mask. `complete` proves that the filled block
satisfies its gates and reads back the original order in any surrounding
assignment. With bounded public words on either side, `record` yields
the unique accepted full record for that order and its unique compact
opening. `opening` recovers the block inside a larger accepted plan.

These laws start from fixed supply and demand lists. Finding an
application tree that determines those lists is a separate problem.
An empty block has an empty internal record. The text reader still
requires a plan with at least one private slot and one gate.

[PermutationRows.lean](PermutationRows.lean) compares several such
orders after renaming their supplied variables. Each observation names
two rows and a list of distinct addresses at each endpoint. The addresses
can be sparse. For each demand position the two selected variables must
have the same renamed address.

[PermutationSlice.lean](PermutationSlice.lean) exchanges supply and
demand in the arithmetic block. Its wire for variable `j` carries
`2^i` exactly when demand `i` reads that variable. A pinned order uses
only public literals. [PermutationWires.lean](PermutationWires.lean)
matches variables by renamed address and compares their powers with
one equality gate per variable. Different address sets force a positive
wire to equal zero. Neither construction enumerates possible orders.

[PermutationExact.lean](PermutationExact.lean) proves exact replay.
`framed_sound` recovers typed forward orders, every comparison and the
original private words. `framed_complete` encodes every valid tuple with
the same public trailer. The bounds are 256 positions per row, 4,096 rows,
4,096 positions in total, 16,384 comparisons and 32,768 referenced positions
counting repetitions, plus the physical slot and gate limits. The caller
must reserve space for the trailer. [A conflicting cycle](PermutationExamples.lean)
compiles and rejects every record without consulting a search procedure.

[PermutationShared.lean](PermutationShared.lean) first tries to represent
each connected set of rows by one order. It aligns the supply addresses,
checks coverage in source order, and checks every observation in the
common coordinates. Each address then carries a column of types, one per
row, including the position required by any pin. Only equal column
multiplicities permit this representation. If the structural checks
fail, the original power comparisons above still apply.

[PermutationDigits.lean](PermutationDigits.lean) numbers the remaining
matching addresses in original order. A class of size `n` contributes
successive bases `n` through `1` at its demand positions. Base one costs
nothing. Each other digit needs three slots and one addition. Constructing
and reading these digits take at most quadratically many column comparisons
per component. No table of permutations or factorial-sized ordinal is needed.

[PermutationSharedSound.lean](PermutationSharedSound.lean) proves that
both representations recover the original orders and the exact record.
Successful compression already establishes existence by taking each first
available address. The public source need not determine which valid order
was used. With no private slots, the empty record decides existence and
the result is unique. [The controls](PermutationSharedCases.lean) include
independent components, pins and incompatible joint types.

[PermutationAdmission.lean](PermutationAdmission.lean) proves native
padded admission for the digit layout with a bounded trailer.
[PermutationNarrow.lean](PermutationNarrow.lean) proves the same cap
bound for power comparisons with at most 120 positions per row. The
actual text must still pass decoding. At positive cap the lowered
layout, including its public binding, must itself round-trip within
the ordinary limits. Admission does not guarantee a successful draw.

[Spine.lean](Spine.lean) turns the selected order into a closed
application of the fixed function. `Spine.projected` proves that
reading the arguments back out recovers the accepted full record.

For mixed binders, [Pattern.lean](Pattern.lean) matches each required
result against the output of a declaration. A result parameter or
a missing erased argument can use the [exposed ordinary domains](../BACKEND.md#planning-an-ordinary-generated-case).
The matcher first lifts each domain into the final slot numbering.
It retains only erased assignments from this pass. Live operands
still require a checked permutation, including exact sharing across
additive arms. The same matches identify polymorphic producers before
pruning a family by its local labels.

For an ordinary generated case, `Program.case_slot` in
[PlanTree.lean](PlanTree.lean) relates the registered slot and its
normalized declaration to `DataBlock.exactCase`. The source profile
supplies that slot without graph-dependent extensions.

[Polymorphic methods](../BACKEND.md#opening-a-polymorphic-method)
can introduce types and natural-indexed families under a pending
application. [PlanBinding.lean](PlanBinding.lean) weakens the ambient
labels under each binder and checks the inverse on return. The
`introType_iff` and `introMotive_iff` laws preserve representation.
For each ordinary sibling, [`Alternatives.forced`](PlanTree.lean)
bounds the guaranteed multiplicities by the actual addresses of
every filling. `Alternatives.remaining` shows that setting aside
these minima preserves every disjoint placement. Repeated goals
retain only earlier occurrences still available. The multiset must
[decrease strictly](PlanCapacity.lean) for another recursive search.

For a [dependent case](../BACKEND.md#inferring-a-dependent-case-motive),
`Program.projection_slot` inverts a lookup beyond that ordinary prefix.
It recovers the data block, the generated product, its subject erasure
and its checked type. `Program.model` identifies the same extended
signature in a decoded graph using a projection. The producer reads
the graph's actual signature even when the plan includes unused choices.

The [family argument rule](../BACKEND.md#inferring-a-family-argument-from-a-premise)
uses the same final slot numbering on both sides of an erased family
binder. A premise independent of the family can fix its ordered
indices. [`anchored_iff`](Pattern.lean) characterizes the body recovered
at those positions, including captures of other names. The planner
then applies the original telescope in order and checks every premise
and the result. If mandatory siblings use every local copy of a family,
[`exhausted`](Pattern.lean) excludes any disjoint use of another copy.
A producer requiring such a copy cannot remove a rigid constraint.

For [interacting families](../BACKEND.md#checking-interacting-family-arguments),
one typed label can constrain multiple slots. A row in
[PlanRelation.lean](PlanRelation.lean) groups all its observations.
`Joint.restrict_iff` gives the exact solutions after assigning a
body at one slot. `Joint.commute` permits either order on distinct
slots while preserving even the order and multiplicity of residual rows.
When every row supplies the same formal positions, `Joint.sameObservation`
lets the planner skip rediscovering candidate bodies at those positions.
Search follows surviving rows and restores declaration order for replay.

For a [symmetric index telescope](../BACKEND.md#permuting-erased-indices),
[`Markers.orders`](PlanMarkers.lean) characterizes every marker
permutation and its remaining inputs. [`Markers.profile_iff`](PlanProfile.lean)
compares the multiset of attached families at each lexical index.
[`Symbolic.rankable_iff`](PlanOrbit.lean) characterizes the eligible
orders at full supply, including repeated occurrences and overlapping
families. [`Alternatives.markers`](PlanTree.lean) proves each disjoint
assignment still fits after setting aside the minimum uses of direct
siblings. [`Capacity.remainder`](PlanCapacity.lean) retains the earliest
representatives of the remaining counts for candidate order. The
permutation still has access to every original address.
A wholly rigid inventory can supply the family operand itself.
[`Markers.leftover_iff`](PlanProfile.lean) identifies the possible
payloads and preserves the residual marker classes after reserving
one copy per occurrence. [`Symbolic.leftover_rank`](PlanOrbit.lean)
characterizes rank success by a permutation of the complete concrete
type list, including those copies.
[`OrderCode.rank_iff`](PlanOrder.lean) recovers the independent
digits even at sparse lexical positions.
[`Tower.arranged` and `Tower.specialized`](PlanTower.lean) preserve
every occurrence of the family at its declared position. The fold over
premises uses the same normalized arrow rule for each one. Repeated
natural operands shift the indices of later markers once per binder.
[`Symbolic.accepted_order` and `captures_iff`](PlanOrbit.lean)
establish the checked head and both directions of the capture law.
Planning charges one representative per distinct residual type.
[`Tower.arguments_nodup`](PlanTower.lean) preserves distinctness when
the family selects and reorders some of the declared indices.
[`Symbolic.sample_iff`](PlanOrbit.lean) characterizes its unique
canonical body. `Symbolic.payload_key` recovers the type by applying
the leading motive to that same selection of the stamped arguments.
Two branches with identical marker reads and different payloads stay
distinct. Each opening reconstructs only its selected order.

Different selections can share a body when all changed positions
are independent of its free indices. [`independent_iff`](PlanAbstract.lean)
equates a single fresh-name test with invariance under every renaming
of those names. [`Tower.Stable.agree`](PlanStability.lean) lifts this
test to every permitted lexical order. It compares the rightmost
occurrence of each slot and includes the slot’s whole marker class
when that position changes.

[`Occurrence.names_ren`](PlanOccurrence.lean) proves that a renaming
maps the ordered list of free natural occurrences pointwise, including
repeats under binders. [`Action.substituted`](PlanAction.lean) proves
that evaluation at the second tuple applies the corresponding partial
bijection. [`Action.demanded`](PlanEvidence.lean) derives the same
obligations whichever observation supplied the abstraction.

[`Forced.sampled`](PlanForced.lean) reconstructs each observed walk
from its actual starting slot. [`Observed.count`](PlanObserved.lean)
bounds each row by the number of moving positions. The search checks
both complete types. [`Rename.allowed_iff`](PlanRename.lean) admits a
layout exactly when at least one observation determines the other.
`Rename.body_iff` identifies the unique body that reproduces both
types and is canonical at either observation. [`OrderCode.pin_rankable`](PlanOrder.lean)
preserves the free marker positions. [`Layouts.rankable`](PlanLayouts.lean)
and [`Symbolic.paired_rank`](PlanOrbit.lean) recover exactly the
permitted rotation and remaining order.

[`Occurrence.agree`](PlanOccurrence.lean) restricts equality of two
renamings to the free names of the payload. [`Observed.transfer`](PlanObserved.lean)
uses the fixed names and marker profiles to show that every completion
of a partial placement gives the same typed match. Placements can
occupy different slots. [`Layouts.run` and `complete`](PlanLayouts.lean)
rank the free names in the first layout and transport them by a
reversible slot exchange.

Multiple partial walks can jointly determine the payload. Each
occurrence has a witness row whose placements agree on its image.
[`Uniform.rank_iff`](PlanUniform.lean) ranks one survivor per row
using fixed radices. Earlier rows must block a uniform number of
starts. Blocked sets must be disjoint for compatible choices.
The decision procedure builds each mask once per target row and
candidate. If this check fails, [`Uniform.supported_iff`](PlanUniform.lean)
permits a single pass over the rows. Every complete choice witnesses
support in each other row, with compatibility tested from earlier to
later. [`PinRows.supported_iff`](PlanPins.lean) lifts this equivalence
to the original lexical pins. [`Pattern.rankedOrbit`](Pattern.lean)
pays for the pass and any recheck, then stores the successful rows
for selection and inverse ranking. [`Rename.Change`](PlanRename.lean)
retains the original search result for verification. A supported
start need not belong to any complete choice.

For uneven widths, [`Fanout.run`, `complete` and `rankable`](PlanFanout.lean)
prove that the intervals of successive siblings encode exactly the
compatible continuations. A dead prefix has width zero. The last row
counts survivors during preparation and filters them on the selected
path. [`Layouts.Schedule`](PlanLayouts.lean) inserts either one ordinal
or the fixed digits at the first reference slot. Both schedules reuse
the same free-name exchange and inverse. [`Pattern.fanoutWork`](Pattern.lean)
bounds preparation from the row lengths before allocating a tree.

Each trial stores only the distinct lexical names whose
images it certifies. Repeated occurrences reuse those facts. The
work estimate also allows for substitution depth at each payload
node. [`PinRows.placed_iff`](PlanPins.lean) equates simultaneous
placement with compatible choices of disjoint slot masks, and
`PinRows.restored` recovers every chosen placement in row order.
The single-walk case uses the same code with one row.

[`Cover.unique`](PlanCover.lean) recovers the directed paths and cycles
from their edges and full vertex inventory, including isolated names.
The only freedoms are exchanging whole components and choosing where
to cut each cycle. [`Span.choices_of_minimal`](PlanSpan.lean) keeps
every cut with the least ordered sequence of marker profiles.
[`Paths.allowed_iff`](PlanPaths.lean) checks the typed renaming.
[`Blocks.rankable`](PlanBlocks.lean) recovers the exchanges from
each head’s original component, undoes the exchanges and checks
the remaining rotations in lexical order.
[`Placement.run` and `complete`](PlanPlacement.lean) give the
two order representations the same readback law.

[`Connection.probe`](PlanConnection.lean) also covers a partial
tree. At each start, the pinned names and singleton residual marker
classes determine some endpoints. [`Forced.extend_iff`](PlanForced.lean)
proves that a profile-preserving permutation satisfies the original
observations exactly when the extension succeeds and the permutation
satisfies the resulting edges. This lets separate trees contribute
forced edges without enumerating combinations of their starts.

[`Capacity.supports_cons`](PlanCapacity.lean) distinguishes a rigid
occurrence from an observation with a possible producer. At full
capacity, `saturated` turns those requirements into a permutation.
[`Markers.supported_iff`](PlanProfile.lean) checks that an exchange of
observations also preserves the actual input multiplicities.
[`Symbolic.eligible_iff`](PlanOrbit.lean) relates every admissible
distinct tuple to its exact order digits. Actual linear use is still
checked for each concrete operand.

[PlanAbstract.lean](PlanAbstract.lean) abstracts the ordered index
variables of an exposed subject simultaneously. For distinct variables,
`abstractMotive_eq_iff` characterizes the unique body which specializes
to the goal and has no ambient copies of the selected variables.
[`projected_head`](PlanApplication.lean) requires each
selected projected declaration to begin with an explicit scoped motive
of the right arity. The projected product alone cannot supply a
first-class function. The [telescope](PlanTelescope.lean) records the
motive with its arity and checks both when reversing the application.

[Reusable operands](../BACKEND.md#reusable-operands-and-induction)
retain lexical variables and hide the outer linear addresses during
search. A fresh lambda can introduce new addresses. For every actual
filling, [`reusable_iff`](PlanApplication.lean) proves that the usage
checker accepts promotion exactly when the route has no outstanding
demand. Application replay constructs the corresponding
`UseCount.Cert.many`. Erased children and reusable hypotheses can
have the same type. The [binder laws](PlanBinding.lean) preserve
their distinct lexical positions without allocating a linear address.

Within one application, identical graded premises under the same
remaining resources share a single table of candidate proofs.
[`expanded`](PlanTree.lean) recovers the entire ordered list,
including multiplicities. [`repeated_iff`](PlanApplication.lean)
proves that even two uses of the same row select independent proofs
and address lists. Their combined list must have no repetitions.

Several declarations can share a tree of premises when the
specialized inputs form the same multiset of grade and type pairs.
[`Pattern.Exchange.align_iff`](PlanExchange.lean) characterizes this test. The first remaining
occurrence of the required type supplies each argument. The permutation
moves whole subtrees, including their nested head choices. `undo_move`
and `move_undo` prove that the two operations are inverse.
A linear natural premise in this exchange must pass
[strengthening](IndexEvents.lean) on every later premise and the result.
A [dependent natural](../BACKEND.md#dependent-natural-arguments)
specializes the remaining telescope at a live variable, a forced
literal or a calculation fixed by the result. The declaration can place this slot
before, between or after ordinary inputs. The same applies to
erased natural and type arguments.

[PlanSupport.lean](PlanSupport.lean) projects direct natural argument
positions from ordinary family premises with no global producer.
`Rigid.selected` shows that a matched linear address supplies a
compatible row after mixed substitution and normalization.
`variable_iff` and `keeps_level` retain the lexical variable together
with its optional linear level when intersecting compatible rows.
`remaining_iff` characterizes which variables survive a selection.
Only a charged read removes a level, and a reusable site accepts only
uncharged candidates. `literal_forced` proves that an emitted numeral
agrees with every such witness. The planner follows linked slot numbers
before constructing the telescope, so search order need not match
declaration order.

When neither the ordinary nor the expanded pass forms a program, the
[compiler](PlanTree.lean) can spend the remaining work on live index
calculations encountered in result matching. A serialization or
projection failure cannot request that pass. [`indexLevels_append`](PlanTelescope.lean)
preserves every occurrence in order. [`origin_ok`](PlanApplication.lean)
relates the levels to the actual graded flow, splitting the address
list between the operands of each `add` and `mul`. The permutation
still requires distinct linear addresses. Reusable arguments may read
only uncharged inputs, and erased arguments consume no addresses.

For [arithmetic at a closed target](../BACKEND.md#inferring-a-literal-from-arithmetic),
[IndexInverse.lean](IndexInverse.lean) proves that a natural expression
in one variable using addition and multiplication is constant or
strictly increasing. In the increasing case, any solution is bounded
by the target. The evaluator caps each step at the target plus one.
`capped_eq` proves that it yields the capped mathematical answer, so
bisection can test the exact image without computing large powers.
`inverse_iff` characterizes unique solutions. After a miss,
`constant_iff` and `compatible_iff` distinguish an unconstrained slot
from an impossible equation.

[PlanEquation.lean](PlanEquation.lean) isolates one slot only when
other referenced indices are literals. `Equation.keeps` preserves
every substitution whose original expression normalizes to the
requested numeral. Conversely, `Equation.replay` proves that inserting
the inferred literal gives that normal form. Open equations and the
bounds on closed subterms still pass through the ordinary checker.

For [joint arithmetic constraints](../BACKEND.md#combining-arithmetic-constraints),
[PlanLinear.lean](PlanLinear.lean) keeps the affine consequences of
mandatory observations. It caps nonnegative coefficients at the target
plus one. `row_keeps` preserves each satisfying substitution and
`row_bounded` bounds the integer magnitudes and slot references.
[IntegerRows.lean](IntegerRows.lean) combines repeated coefficients,
removes common factors and eliminates pivots using exact integer
operations. A zero sum with strictly positive coefficients forces
each natural input to zero. `entails` proves that every reported
coordinate has the same value in every solution. Contradiction,
exhausted work and a successful answer with no forced coordinates
have separate representations.

`Linear.infer_keeps` transports these consequences to the indexed
syntax. A slot whose normal form is open can be evaluated with any
fallback value in a closed observation. A coordinate forced under
all such evaluations must have a literal normal form. Linear and
unary propagation share the same partial assignment and work budget.

[PlanTelescope.lean](PlanTelescope.lean) records these steps in
declaration order. `peel_apply` recovers the head and the complete list
of ordinary operands. `apply_stamp` recovers the branch tag, including
erased types, erased indices and dependent live arguments. This
distinguishes several specializations of the same declaration. [PlanApplication.lean](PlanApplication.lean)
checks the required type before each step and its specialized result.
The proof of `invoke` combines these checks with the usage certificate
for every operand and live index.
[ChoiceTape.lean](ChoiceTape.lean) checks ordinal ranges. Each
declaration retains its erased arguments. `ChoiceTape.exact_iff`
characterizes the accepted private words for each selection when
the public slots are fixed. `pack_unpack` and `unpack_pack` make a
sequence of ordinal choices interchangeable with one mixed-radix
index without listing their Cartesian product.

For a [projected function](../BACKEND.md#applying-a-projected-function),
[PlanNeutral.lean](PlanNeutral.lean) distinguishes the type and grade
of the head, the ordered projections and the fixed arguments. The
ordinary permutation still distinguishes equal-typed linear positions.
In [PlanApplication.lean](PlanApplication.lean), `projectRoute_iff`
preserves the original demand and `invokeRoute_iff` splits the addresses
between the head, fixed index reads and ordinary premises with one
distinctness check across all three. Both constructors produce ordinary
rows. The checked first assignment and exact inverse laws apply unchanged.

When [different trees](../BACKEND.md#sharing-inputs-across-different-application-trees)
need the same multiset of linear leaves, they share one address
permutation. In [PlanRow.lean](PlanRow.lean), `Tagged.choice_iff`
proves the union of the branch fillings for disjoint tags.
`Tagged.captures_iff` also handles a partial capture, including the
exchange that relates the two orders. The root declaration identifies
the branch when choosing between application trees.

When [locals compete with constants](../BACKEND.md#sharing-sites-between-locals-and-constants),
an argument's tag is its vector of linear counts by type.
[PlanCounts.lean](PlanCounts.lean) proves `uses_eq`, which recovers
those counts from the selected argument's graded flow. Two type
multisets supported on the given labels agree exactly when their
counts agree (`counts_perm`). In [PlanApplication.lean](PlanApplication.lean),
`prepend_iff` splits the original addresses between operands and
requires a duplicate-free concatenation. Independent groups of
arguments can occupy separate rows. `invoke` checks the chosen
declaration after exchanging the arguments back into its own order.

[PlanTree.lean](PlanTree.lean) keeps one [row](PlanRow.lean) for each
supported vector of counts. Every row carries a proof, `Row.filled`,
that distinct typed addresses and legal choices produce a checked
result with the specified weight and count, and that readback recovers
the same addresses and choices. Reusing a row shares this proof.
`PlanTree.complete` gives a sequence of 256-bit cells for every legal
combination of heads and input permutation within a validated
application tree. Storing those cells at the block's declared offset
satisfies its gates and recovers the chosen term. Each leading additive
arm must exhaust the whole linear context independently.
`PlanTree.unique` fixes one compiled mixed program, including its
decoder and branch table. Two accepted full records reconstruct the
same annotated proof exactly when the records are equal. Identical
integer tapes from different compilers can have different decoders.

For a [linear function premise](../BACKEND.md#supplying-a-linear-function),
`Pattern.abstract_iff` identifies the admissible local occurrence types.
`Permutation.bind_iff` factors a body permutation into the local position
and the remaining assignment in the outer scope. `PlanTree.entered`
proves exact weight, count and readback for partial captures.
`PlanTree.binding_iff` and `intro_iff` give both directions between
complete fillings of an abstraction and of its body, for object and
natural binders respectively. Entering the natural scope weakens all
ambient types. Each captured type has to come from that outer context.

[PlanScope.lean](PlanScope.lean) uses one linear rank across both kinds
of input. `locate_iff` relates it to the same graded lookup as the
event checker. `address_iff` recovers an address exactly when reading
that slot reproduces the supplied variable. Only object locals count
towards the offset of a global declaration.

`liveLevels_iff` identifies the linear natural binders by de Bruijn
level, which stays fixed under intervening binders. `index_iff`
relates a distinguished level to its exact lexical variable and
linear rank. [`ranks_iff`](PlanApplication.lean) proves that reading
these levels back yields exactly the assignments allowed
by the permutation. Newly required levels refine only the enclosing
application plan. Retrying shares the previous pass's remaining
budget. Unrelated declarations leave the ordinary natural class intact.

An independent direct natural argument uses `atNat` with the
weakened remaining codomain. Other natural
proofs, including a function returning a natural, use `app` on an
independent domain.

For [nested additive premises](../BACKEND.md#sharing-captures-in-an-additive-premise),
[Relative.lean](Relative.lean) encodes the right arm's order relative
to the distinct addresses selected on the left. `Relative.rank_iff`
identifies the unique digits for each typed permutation.
[`PlanTree.pair_iff`](PlanBinding.lean) characterizes fillings even for partial captures.
Two legal arm fillings combine into a pair exactly when their address
lists are permutations of each other. Other resources can remain
available for a sibling.

When a monomorphic goal allows different application trees,
[Routing.lean](Routing.lean) tracks both weight and count across
alternatives. A selected branch supplies evidence and an inactive
branch has zero footprint. [ChoiceTape.lookup_exact](ChoiceTape.lean)
recovers the selected unrestricted position and its exact private
values. Inactive choices have a unique encoding. Only a linear read
uses a 256-bit mask. For contiguous positions, [ReadMask.lean](ReadMask.lean)
characterizes the possible offsets in `factors` and forces a unique
inactive pair in `activated`. Masks with gaps use the quotient and
remainder test in `selection`. `Rule.bits` reserves a single power
of two at the largest rank needed by any such mask. `sparse_exact`
preserves every eligible rank and determines its full witness.
Without a sparse read, the shared slot is absent.
Case subjects headed by unrestricted
locals or globals require an explicit graph. The bounded planner
can omit valid terms.

### Natural quantification

[Index.lean](Index.lean) gives natural, type and motive variables
separate de Bruijn stacks. It interprets an opaque family on an ordered
list of naturals and propositions, and a motive as a predicate on an
ordered list of naturals. `Ty.arityOk` checks every use of a motive
against its binder, including uses inside type arguments. `instMany`
substitutes actual indices simultaneously, with the final argument at
slot zero. The other slots retain their ambient meaning when the
formal binders disappear. Specializing a quantified type at `vec n a` under
another natural binder shifts `n`, while crossing a type binder
shifts `a`. Weakening and instantiation commute with this interpretation.
[Indexed.lean](Indexed.lean) checks proof annotations for these
products and families. Closed certificates from the impredicative
core can appear at base types.

[IndexedUsage.lean](IndexedUsage.lean) interleaves natural, type, motive and
object binders for resource checking. It contains worked examples corresponding
to [dependent application](../examples/dependent.no),
[unpacking](../examples/tensor.no) and [refutation](../examples/refute.no).
The [bounded search result](Find.lean) proves that the first false
instance yields accepted evidence at its own index, and that an
exhausted interval has only true instances. The statement is limited
to that interval. The verifier of a proposed counterexample need not
establish minimality.

Build `no-lean` with `(cd formal && lake build no-lean)` from the root.
It also reads [one explicit natural query](../examples/counterexample.no)
and the corresponding certificate.

```sh
target/release/no --proof examples/counterexample.no > counter.proof
formal/.lake/build/bin/no-lean examples/counterexample.no counter.proof
```

The [reader](FindText.lean) accepts a single `%find` with an explicit
natural binder `n : nat.` and a proof of the form `name = counter N decide`.
Use `lt`, `ne`, `&`, parenthesized negation and parenthesized binary
`add` or `mul` applications. Definitions, aliases and extra material
are outside this reader. Its [soundness result](Counterexample.lean)
starts with decoded claims and answers.

Run `python3 tests/indexed.py target/release/no formal/.lake/build/bin/no-lean`
for 432 comparisons with
the implementation. The corpus uses all three grades, closed comparisons,
conjunctions and refutations, including exact values beyond 256 bits.
For a separate host, pass the output of
`lake env lean --run FindCases.lean` in this directory to
`python3 tests/indexed.py bazel-bin/no --stdin`.

### Executable integer checker

Build with `cd formal && lake build no-lean`. Run the resulting
`.lake/build/bin/no-lean PLAN RECORD` on canonical ASCII files emitted
by `no --air` and `no --air-witness`. It accepts one or more revisions
in each record file and prints the public residual exponent on success.
Pass several plan and record pairs to check a batch. Use `--` before the
batch if a filename starts with a dash. For a named command, use a path
such as `./-plan`. Run `no-lean --help` to list the available commands.

Exit status 0 means success, 1 indicates rejected evidence or a file
error and 2 indicates incorrect command syntax. A batch prints one
verdict per pair in order, including any `reject` lines. A file error
reports the problem on stderr and prints no partial batch.

[Record.lean](Record.lean) proves an equivalence between the executable
Boolean check and a unique, bounded assignment satisfying every gate
in the decoded plan. Missing and surplus values fail. The implementation
builds arrays for wire lookup and uses Lean naturals for exact arithmetic.
The [ASCII reader](PlanText.lean), compiler and runtime remain trusted.
This checker does not interpret LF or verify cryptographic openings.

From the repository root, [compare the implementations](../tests/record.py)
with `python3 tests/record.py target/release/no proof/target/release/no-replay formal/.lake/build/bin/no-lean`.
The tests span every supported width, altered constants and outputs,
overflow, invalid addresses and multi-revision records.

### Checking a source relation

`no-lean --relation SOURCE PLAN RECORD` takes one transparent family
over natural arguments, one `%query`, an exported arithmetic plan and
one assignment. On success it prints a closed `%check decide` command
for replay with `no --verify-proof`. See the [worked run](../README.md#independent-verification).
The natural and signed scalar readers accept a typed family with an
inline lambda or a separate equation. For example, the following
definition can also be written as `below : nat -> nat -> type = x y => lt x y`.

```text
below : nat -> nat -> type
below x y = lt x y
%query below _ 4
```

The equation must be the next aligned declaration and repeat the name.
Supply all arguments as distinct names before `=`, or use an explicit
lambda as in `below = x y => lt x y`. A signature alone supplies no body.
[The reader](ScalarNames.lean) passes the original body tokens on for
checking.

For natural families, [LocalLayout](LocalLayout.lean) reads one trailing
`where` group and `let … in …` groups at the start of the proposition
or inside arithmetic terms. Values may omit their `nat` annotation.
Functions require a signature of the form `nat -> … -> nat` and a
fully applied call. A `where` group sees the equation head. A lambda
written after `=` binds its arguments only inside its body. Forward
references work in either kind of group. Every definition must resolve
and typecheck, even if unused. Cyclic groups fail.

[NaturalBody](NaturalBody.lean) expands the helpers to natural indices,
preserving the source order of family arguments. The [substitution
proof](LocalNatural.lean) relates evaluation after expansion to evaluating
the helper in its captured scope with the supplied arguments. The
[local triangle](../tests/fixtures/triangle-locals.no) uses the same
plan and answer records as the [inline version](../examples/pythagoras.no).
The reader checks the proposed plan and assignment as usual.

The local fragment allows 256 KiB of source, nesting up to 256 for
arithmetic terms, and at most 32768 nodes in each expanded helper or
operand. A shared budget of 32768 also charges for reading terms,
attempting bindings and expanding calls, including retries on forward
references. Exceeding a limit rejects the input. The signed reader,
linear and higher-order helpers, and nested trailing `where` blocks are
outside this extension.

The natural reader accepts `lt` and `ne` comparisons, their atomic
negations, conjunctions and parenthesized binary applications of
`add` and `mul`. Arguments may
be literal naturals, `_`, named logic variables or parenthesized queries
using natural addition and multiplication. The single-answer reader
rejects `%query all`, signed operations and subtraction. Every query
calculation must have a gate in the plan, and every gate must occur in
the instantiated formula. An unused calculation can fail this check.

To supply an answer without choosing wire positions, use
`no-lean --relation-values SOURCE PLAN ANSWER`. Write one `$values`
line with all the query arguments in order, including literals and
each occurrence of a repeated variable. For example, `$values 7 24 25`
answers `%query triple _ _ 25`. The command reconstructs the arithmetic
intermediates and checks that the certified answer agrees with the input.
Its output is a record for `--relation` or `--ring-values`.

For a computed query, follow the displayed arguments on that line with
the variables inside arithmetic expressions, once each in order of first
occurrence in the query. A variable that also appears directly must agree
in both places. For example, `%query pair (X+Y) (J+(K*2)) X` takes
`$values 1 2 0 0 1 2 0` for the answer `pair 1 2 0` with inputs
`X Y J K = 0 1 2 0`. The final four numbers can also be `0 1 0 1`.
The two records are distinct. `--relation` emits the same claim for
each with its own `%inputs` line. `computed_order` connects that order
to the source variables read by the query definitions. The source
positions assigned to physical wires remain part of the reader.

You can also supply the `NO-LF-1` graph that `no-check --compile-proof`
produces as the final argument to `--relation-values`. This path reads
the visible fields and `%inputs` directly and checks the same natural
assignment. [CheckedNaturalLink.graphValues_ok](CheckedNaturalLink.lean)
proves that expanding the returned record and opening it under the
compiled plan lets `--link-ring` recover the certificate from that graph.

[SourceText.lean](SourceText.lean) parses the files and proposes wire
annotations by looking up literal and arithmetic slots. [Source.lean](Source.lean)
compares the annotation-free expression with the parsed formula after
substituting query arguments. It also checks the constant positions,
wire bounds, gate set and exact record. The result carries a proof of
the proposition for the returned natural vector. This protects against
a valid record for the wrong plan. Parsing, input position assignment
and serialization are still outside the theorem.

### Replaying a public component assignment

[ComponentReplay.lean](ComponentReplay.lean) checks one split against
the natural query and the unchanged numeric plan. It compares the
ordered source occurrences, including query definitions, paired
inclusive bounds and zero-gate domain checks, before compiling a
reusable table of component owners, local columns and gates.
`schedule_eq` proves that the table agrees with individual
[incidence lookups](Incidence.lean).

A row supplies the full public assignment, its separator key, and one
piece per component including the guards. Each piece lists the source
occurrences and the local wire IDs and values. Piece order can vary.
`verified` recovers the original record check and source proposition,
and `no_splice` rules out replacing a child at a fixed row. The
[differential](../tests/bench/components.rs) uses the solver's actual
split on [overlap](../examples/overlap.no) and both cuts of the
[computed pair](../PROOFS.md#two-witnesses-for-one-displayed-answer).

A batch can remove original choice wires supplied in every case from
the local columns. `schedule_stable` uses [FixedPorts.lean](FixedPorts.lean)
to show that changing these values preserves the complete schedule,
including occurrence IDs. Replay takes one current value per required
wire, even when multiple argument names refer to it, and checks each
against the original record. `missing_pin` rejects reuse after a required
binding disappears. The solver can still fall back to ordinary search.
The differential exercises both outcomes and swaps private columns at
a fixed boundary.

Run it after building the Lean library.

```sh
cargo test --locked --features bench --bin no -- scalar::separator::columns::components::public_children --exact --ignored --nocapture
```

The theorem starts at the decoded natural family, original plan and
supplied assignment. Agreement of Rust lowering and Lean's source
reader remains a differential check. This experiment discloses the
whole row and checks its decomposition. It does not combine sampled
proofs or establish exhaustive search.

### Normalizing two boundary wires

[PairCompile.lean](PairCompile.lean) takes the original natural
[occurrences](Incidence.lean), a physical plan, two nominated wire IDs
and private pins keyed by original ID. It derives every span from literal
`between` factors. It orients each comparison relative to its boundary
and combines repeated tests by conjunction. For example, `S ≤ A` and
`A ≠ S` give the strict lower bound `S < A`. Reflexive equality and
reflexive inclusive order add no restriction. Every private wire must
have a supported comparison with each boundary.

For a successful compilation, `layout` recovers exactly the remaining
variable slots in order, once each. `factors_iff` proves equivalence to
all original occurrences and pins for a width-correct assignment with
the plan's literals. `record_iff` applies this to the same physical record
in both directions. It requires successful `Record.prepare` and agreement
of the emitted gates with the plan up to permutation. `represented_iff`
connects the result to the [boundary ranks and product cursor](ComponentRows.lean).
`estimates` bounds each private count at a legal assignment.

These laws start at a lowered natural graph. Choosing a candidate, deciding
whether it saves work, translating source arguments to wire IDs and the
correspondence with the [Rust implementation](../src/scalar/pair.rs)
remain separate obligations. A declined normalization gives no evidence
of an empty relation.

The [full CI comparison](../tests/pair_compile.py) runs the live solver
and [derives the occurrences](PairCompileCases.lean) from the typed
source and its emitted AIR using `ComponentReplay.declarations`. It compares
complete record multisets, resolves aliases and accepts either boundary
order. With `A ≠ S` retained, the original and reversed orders have
disjoint answers whose union is exactly the result of dropping the order.

To run it separately, use Python 3 with assertions enabled, Cargo and
Lean 4.24.0 with Lake. From the repository root run

```sh
cargo build --locked --release --bin no
(cd formal && lake --wfail build PairCompile ComponentReplay)
python3 tests/pair_compile.py target/release/no
```

An optional second argument selects a Lean executable directly. In that
case set `LEAN_PATH` to include the compiled modules and their dependencies,
with the matching `ComponentRows` before any older copy.

### Linking a particular arithmetic derivation

`no-lean --link-relation GRAPH SOURCE PLAN RECORD` checks one proposed
ground `decide` proof against the exact source relation and record.
[ArithmeticLink.lean](ArithmeticLink.lean) reconstructs the instantiated
syntax from the scalar formula and prepared values. It proves that the
explicit core reader computes the same comparison indices. The link
checks both the logical statement and the allocations of intermediate
wires. It rejects an unrelated expression with the same numerical value.
Equality here is equality of the decoded expression tree, independent
of physical graph sharing.

[ArithmeticText.lean](ArithmeticText.lean) connects acceptance of all
four inputs to checked core evidence and the source proposition on
the same prepared values. The readers, elaboration and extraction remain
part of the trusted input boundary. `frequent_link` is conditional on
the nested sampled-trace hypotheses, a single prepared record, pairwise
coprime characteristics of the required size and sufficiently many of
them relative to the public bound. It does not infer those hypotheses
from one serialized proof.

### Compiling comparisons into equations

[CompareBasis.lean](CompareBasis.lean) collects directed weak orders
and disequalities by the source wire addresses. A strict order supplies
both facts. Each pair emits its combined constraint at its first
occurrence. `basis_iff` proves the result equivalent to the entire
original conjunction for every valuation, including contradictions.
`basis_reads` preserves the bounds on each referenced wire, and
`basis_keeps` retains the sequence of original arithmetic equations.

[Compare.lean](Compare.lean) gives the executable compiler and proves
`compile_iff` for every prepared input at positive width. An expanded
record passes exactly when the original passes and the additional
values equal the unique prescribed suffix. The proof preserves the
original wire numbers and covers saturation at the word limit.
When the reduced gates need no auxiliary values, [no_aux](Compare.lean)
proves that the compiled plan keeps the original width and slots.
Only the gate list undergoes reduction. See the [compatibility notes](../PROOFS.md#updating-proofs-after-comparison-lowering)
for the effect on compiled digests.
The same module's `expand_iff` characterizes the executable expansion.
[CompareText.lean](CompareText.lean) renders the plan and the expanded
record independently of how a source query was read.
[CompareLink.lean](CompareLink.lean) transfers the sampled-trace theorem
to that original record. Its `no_side` theorem discharges all side
comparison requirements of the compiled gates.

`no-lean --link-ring GRAPH SOURCE ORIGINAL EXPANDED RECORD` accepts
one full `$values` line or a [compact `$boundary` line](../PROOFS.md#compact-integer-openings)
for the expanded plan. [BoundaryPlan.lean](BoundaryPlan.lean) identifies
fresh sum and product destinations, counting every use including comparisons.
[BoundaryText.lean](BoundaryText.lean) reconstructs them with the original
width bound. A product of two private inputs can be absent from the compact
line while its equation remains in the trace. For either opening, the verifier checks the expanded
plan against its own compilation and checks the original equations and bounds.

For a `NO-CORE-1` graph, [ArithmeticText.lean](ArithmeticText.lean) checks the
exact instantiated syntax and reports `accept ring link`. For a
`NO-LF-1` graph from `no-check --compile-proof`,
[CheckedNaturalLink.lean](CheckedNaturalLink.lean) recovers the original
arguments and the ordered private inputs. It requires an all-natural
source accepted by both scalar readers. [SignedGraph.lean](SignedGraph.lean)
checks the declaration, query rows, applied tuple and individual input
nodes, using the same graph check as the signed compiler. Success
prints the complete LF certificate. `fixed_inputs` proves that a fixed
opening and source cannot link two different private rows.
[The worked example](../PROOFS.md#two-witnesses-for-one-displayed-answer)
checks the returned certificate against the original query.

Lean checks the decoded claim independently of the Rust proof verifier.
The [worked example](../PROOFS.md#comparisons-as-ring-equations) runs
both checks on the same file. [Differential tests](../tests/judgment.py)
cover the two implementations. The theorems do not establish equivalence
of the executable readers or verify the hash computation.

### Lowering wide arithmetic

[GoldAdmission.select](GoldAdmission.lean) chooses the arithmetic
statement from the public plan text and the requested mode. Plain
proofs and already eligible zero-cap padded proofs use the original
plan. For a positive cap in padded mode, the compiler first checks
the original layout and selects a digit expansion by public size.
The verifier makes this decision without a proof or assignment. The
[worked example](../PROOFS.md#padded-proofs-for-wide-arithmetic) uses
a 256-bit multiplication with two nonzero carries.

Let `P` be the decoded input and `R = Compare.compile P`. For width
`w`, [LimbDigits](LimbDigits.lean) uses `m = ⌈w/117⌉` little-endian
digits in base `B = 2^117`. The top digit has `r = w − 117(m − 1)`
bits. [LimbLayout](LimbLayout.lean) places six public constants before
the digits of each retained slot of `R`. The compiler checks the limits
of 4,096 slots and 16,384 gates before building each candidate, then
measures its canonical UTF-8 rendering against the 262,144-byte limit.
It keeps the first fitting layout and its exact text.

The full bank has priority. Only a size overflow allows
[LimbPrefix](LimbPrefix.lean) to omit digit copies of trailing literals
beyond the last private slot and every gate address, including
destinations. The compiler skips an unchanged prefix. If the prefix
still exceeds any limit, there must be room for at least one digit per
retained slot, complements, the fixed pool and the entire public binding.

[Width selection](LimbWidthChoice.lean) takes the maximum of the retained
byte capacities in bits and every retained literal bit length. It rounds
the common width up to a positive multiple of 16 bits. A smaller width
can shorten the top bound in decimal even with the same digit count.
The capacities bound checked assignments. The emitted plan independently
enforces the new width on every private word.
The original ring still passes all width and scope checks. The input
order, gate operands and exact public text suffix are unchanged.
There is no retry on later failure.

Each private digit plus its own complement must equal `B − 1`, or
`2^r − 1` at the top. The [binding proof](LimbLayoutSound.lean)
recovers the original bounded words, including the comparison witnesses.

[LimbEmit](LimbEmit.lean) checks equality digit by digit. For addition
and multiplication it builds a balanced sum for each column. Write
`c₀ = cₘ = 0`. Column `k` checks

```text
xₖ + yₖ + cₖ                       = zₖ + B cₖ₊₁
sum(xᵢ yⱼ for i + j = k) + cₖ     = zₖ + B cₖ₊₁
```

Addition carries are at most one. Multiplication carries are at most
`mB − 1`. Every product `xᵢ yⱼ` with `i + j ≥ m` must separately
equal zero. For example, multiplying `B` by itself gives two zero
low digits but cannot yield zero in a two-digit plan.
[LimbColumns.good_iff](LimbColumns.lean) proves the exact integer
equalities in both directions. With at most five digits the column
totals fit 240 bits. In [LimbCompilerSound](LimbCompilerSound.lean),
`Target.total` maps each satisfying input to a checked digit assignment.
`Target.reflect` recovers a satisfying input from any checked digit
assignment and proves that encoding it reproduces that exact assignment.

The public suffix binds the exact UTF-8 plan text used for this step,
before comparison lowering. [LimbSuffix](LimbSuffix.lean) splits each
length-preserving 31-byte chunk into low and high parts at bit 240
and appends the chunk count and tag `2`. Recovering the text distinguishes
different lowered originals. The expanded plan is itself an ordinary
`NO-NAT-1` statement. Checking it alone requires the verifier to establish
the intended source link separately.

The original and effective plans must pass the comparison compiler's
size and decoding checks. Each plan has at most 4,096 slots, 16,384
gates and 256 KiB of text. The input width is a multiple of 16 from
16 through 512 bits. Padded admission also requires at most `2^15`
native rows and `scalarBytes + 2048 < 2^18` for each layout. The
compiler counts digit slots, complements, intermediate values, gates
and public suffix cells before expansion. The resulting plan must have
cap zero. [LimbCap](LimbCap.lean) proves this for any decoded source
and successful lowering. Each multiplication reads bounded factors
from literals or complement-constrained cells. [LimbWidth](LimbWidth.lean)
bounds the retained replay cost by 241 bits, including byte rounding.
For a decoded positive-cap input, [select_positive_iff](GoldAdmissionSound.lean)
proves that padded admission succeeds exactly when comparison expansion
is supported and the rendered limb plan decodes to the same layout.
These conditions imply the padded size limits for both plans and the
zero cap of the effective plan. The packet format, late-prime AD tape
and verifier limits are unchanged.

For unmarked natural and signed queries the reader checks the original
plan against the source before admission. For a marked query
[PublicAdmission](PublicAdmission.lean) specializes first. The writer
projects the original record onto that same residual plan. A fully
determined case with no equations takes the direct route.
[GoldLFAdmission](GoldLFAdmission.lean) applies the same arithmetic
selection to the plan derived from an LF file or module snapshot.

### Checking a signed relation

The [signed example](../PROOFS.md#signed-arithmetic) uses one transparent
family over `int` and `nat`, then one existential query. The
[reader](SignedSource.lean) handles flat conjunctions of `lt`, `ne` and
their atomic negations. Expressions can use `add`, `mul`, `sub`, the
explicit signed operators and `of_nat` on natural arguments. A negative
query literal needs parentheses. Direct occurrences of the same variable
must agree on its sort. Query arguments may also contain parenthesized
arithmetic in prefix form or with infix `+`, `-` and `*`. The
[integer statement](SignedTerms.lean) records the original argument
positions, pins and aliases used by the arithmetic proofs.

- `--signed-plan BITS SOURCE` generates the final ring plan before search.
- `--signed-values BITS SOURCE ANSWER` takes a `$values` line or a
  `NO-LF-1` graph produced by `no-check --compile-proof`. Both supply
  the complete tuple to the same width-checked arithmetic builder.
  [SignedGraph.graphValues_ok](SignedGraph.lean) proves that opening
  the result under the compiled plan links back to that graph.
- `--link-signed BITS SOURCE RING RECORD [GRAPH]` regenerates the plan,
  checks the full or compact record and recovers the source arguments.
  Replay the emitted certificate with `no-check`. The optional graph
  ties this tuple to the actual LF definition and `decide` application.

The `$values` line starts with every displayed argument in order, including
pins, repeated positions and arithmetic results. Append each variable
used in arithmetic once in order of first appearance in the entire query.
Each underscore names a fresh variable. In `%query p A (Y+Z) (sub Z A)`,
append the values of `A Y Z`. The first and fourth values must agree.
The link prints the appended values on a separate `%inputs` line.

After the [signed example build](../PROOFS.md#signed-arithmetic), run
this [computed query](SignedQuery.lean) from the repository root.

```sh
d=$(mktemp -d)
k=formal/.lake/build/bin/no-lean
c=target/release/no-check
cat > "$d/square.no" <<'EOF'
square : int -> type = z => lt z 10
%query square (int_mul X X)
EOF
"$k" --signed-plan 8 "$d/square.no" > "$d/ring"
for x in 2 -2; do
    printf '$values 4 %s\n' "$x" > "$d/answer"
    "$k" --signed-values 8 "$d/square.no" "$d/answer" > "$d/full.$x"
    "$k" --link-signed 8 "$d/square.no" "$d/ring" "$d/full.$x" > "$d/claim"
    "$c" --compile-proof "$d/claim" "$d/square.no" > "$d/graph.$x"
    "$k" --link-signed 8 "$d/square.no" "$d/ring" "$d/full.$x" "$d/graph.$x"
done
```

Both `$values 4 2` and `$values 4 -2` produce `%check decide : (square 4)`
at eight bits. They have different `%inputs` and different compact payloads.
`SignedText.payload_iff` proves that equal payloads require agreement on
both parts of the tuple, and conversely.

An [arithmetic input](Calculation.lean) also appearing directly retains
its declared sort. A positive `int` cannot supply a natural operand.
For an input supplied only by `%inputs`, a negative number is signed and
a nonnegative number can supply either sort. Every use checks its own
domain, even when two results share a calculation. An explicit `of_nat`
checks its immediate operand for natural sort and nonnegative value.
A direct `(of_nat X)` alone requires no extra input. Signed `(-0)` in
the query remains distinguishable from natural `0` in the graph, while
numeric records write both as `0`.

For a multiple of eight `n` from 8 through 256, set `B = 2^(n−1)` and
store `x` as `u = x + B`. Every original wire satisfies `0 ≤ u < 2ⁿ`.
Natural arguments also satisfy `B ≤ u`. If `v` and `w` encode the
second argument and result, [SignedPlan.lean](SignedPlan.lean) checks
the following equations over naturals.

| Signed result | Equation on codes |
| --- | --- |
| Sum | `u + v = w + B` |
| Difference | `u + B = v + w` |
| Product | `uv + B² + B = w + B(u + v)` |

The natural plan uses `2n` bits. Even the product endpoint fits, since
`(2B−1) + B(4B−2) = 4B²−1`. Widening that storage leaves the original
range checks intact. `ring_iff` identifies the unique arithmetic and
comparison witnesses. `frequent` requires the sampled-trace, exact
definition and certified-prime hypotheses for the same integer vector.

[SignedText.lean](SignedText.lean) gives each query variable one wire
at its first occurrence. Pins use literal wires. Interning a repeated
expression preserves the addresses and equations of every earlier one.
For example, in a query with arguments `X X 1 _`, adding the third
argument to either of the first two selects the same sum.

Reversed operands of a sum or product also reuse the first wire.
Subtraction keeps its orientation. For comparisons, a shared translation
can be canceled, and a shared reflection reverses the order.
For example, `k − x < k − y` and `y < x` use the same comparison
witness. `comparison_transport` proves that equality of signed differences
preserves strict and weak order, equality and disequality. Both subexpressions must still fit. In eight
bits the comparison `0 − 1 < 0 − (−128)` has no valid record.

The signed graph comparison still checks every written operand in
source order. Equivalent computations can yield the same ring plan
while requiring different LF graphs.

`SignedText.recovered` proves that checking the generated ring plan
and recovering the tuple imply the entire decoded integer statement.
The producer still compares the recovered tuple with the supplied
answer. The verifier checks the exact source plan. Neither needs a
second evaluation of the formula. `build_eq` and `link_eq` prove that
adding this evaluation would leave the results unchanged, including
rejections.

`SignedText.roundtrip` starts with any accepted full record. Every
computed wire reads earlier slots, and each free wire names a canonical
argument. Running the producer on the recovered tuple therefore writes
the same input words, followed by the same arithmetic and comparison
witnesses. `link_build_iff` gives this result for either opening format,
even when an external enumerator supplied the record. At a fixed source
and width, `unique` proves that equal recovered tuples, equal full records
and equal compact payloads are equivalent conditions. This concerns the
complete tuple before any coordinates are hidden.

[SignedRetained.lean](SignedRetained.lean) derives byte widths from
`SignedPlan.compile` while the original range checks are still explicit.
Start with `d` from `SignedText.problem width source`. For either opening,
`SignedRetained.pack d ring record` checks the ring and returns the full
assignment and retained bytes. `replay d` checks the residual equations
and recovers the same assignment and complete tuple. `link_iff` proves
agreement with the signed linker. For the [Rust compiler](../proof/src/ring.rs),
use `original d` as the input plan and `middle d full` as its assignment.

On [guards-96](../proof/bench/destinations.py), sizing the ring alone
takes 40,800 bytes and leaves 785 equations. Transferring the signed
bounds takes 19,072 bytes and leaves 591. The [comparison test](SignedRetainedCases.lean)
checks the same bytes in Lean and Rust. These counts exclude the recipe
and expanded assignment. The payload discloses the witness and provides
no authentication. The proof and opening formats are unchanged.

Once a width and source produce a plan, `SignedText.succeeds` gives an
exact criterion for a tuple to have a record. The decoded statement
must hold. Every original argument and every subexpression on either
side of a comparison must lie in the signed range, including a natural
after widening and an argument unused in the body. At eight bits
`not (ne (sub (add x 1) 1) x)` holds over the integers at `x = 127`.
Its intermediate 128 prevents a record at this width. The same tuple
has a record at sixteen bits. `Application.realizes_iff` proves that
the generated statement is equivalent to satisfying the original family
on the displayed tuple, respecting pins, aliases and input domains, and
executing every query expression at the recovered inputs.
`SignedText.application_iff` combines this equivalence with the width
criterion, including subexpressions of the query itself.

[SignedSupport.lean](SignedSupport.lean) applies this criterion to
[bounded answers](#enumerating-bounded-scalar-answers). For a draw
that retains a particular witness, `selected` tests the range of that
whole witness. Two completions of one visible key can have different
intermediate ranges. If every tuple in the census fits, `sufficient`
proves that a visible key is accepted exactly when a checked record
exists for some completion.

At a narrower width use `visible d.query mask (within d)`, where `d`
is the generated problem. The extra predicate tests each private
completion before accepting a key. `rank_iff` proves the key survives
exactly when a record exists. `draw_exact` gives this same set without
duplicates after a complete sparse shuffle. For every emitted witness,
`draw_record` gives a full record and its unique compact payload.

For example, take natural numbers `x < 4`, `h < 3` and `h < x`. Hide
`h` and require that subtracting `(2 − h) × 64` from itself gives zero.
At eight bits `h = 0` overflows before cancellation. For `x = 1` this
rules out the only witness. For `x = 2` the search can continue to
`h = 1`. Both `x = 2` and `x = 3` survive. At sixteen bits all three
positive keys survive.

When two widths compile the same decoded query, `wider_record` gives
a new record for every tuple that fit the smaller width. The public
ranks stay fixed. For the same sequence of shuffle choices, `wider`
proves that filtering the wider stream to the earlier accepted keys
recovers their original order. The search can find a different hidden
witness first. Each width uses its own plan and record.

#### Checking the elaborated signed definition

Run `no-check --compile-proof CERT SOURCE > GRAPH` on the emitted
certificate and pass that graph as the last argument to `--link-signed`.
[SignedGraph.lean](SignedGraph.lean) reads one `NO-LF-1` query with
its transitive primitive declarations. It checks the family type, the
order and sorts of the arguments, the definition under its binders,
the query pattern and the final application. Closed arithmetic terms
can supply the arguments if their sorts and values agree with the
recovered tuple. The successful command prints the same certificate
as the link without a graph.

Binder names disappear in the graph. Coercions remain explicit.
On a natural `x`, `lt x 2` and `int_lt x 2` can give identical integer
plans. The latter LF definition widens both inputs with `of_nat`.
The graph check distinguishes them. The query row numbers free
variables by first occurrence, skipping pins. Repeated occurrences
reuse that number. For computed queries the checker regenerates the
[ordered query definitions](QueryRows.lean) and compares all of them.
Every `input` row must point to the corresponding recovered signed
literal. An outer `of_nat` in the pattern requires the same cast in the
application. The source still fixes the query, including pins and aliases.

For parsed scalar expressions, [`QueryRows.resolve_eq`](QueryRows.lean)
tracks the original operand of each cast, visits arithmetic definitions
backwards and removes each temporary from the ordered set of inputs.
The remaining free IDs are exactly the source variables used in
arithmetic, in increasing ordinal order. [`Application.input_order`](SignedQuery.lean)
places them in that same order after the visible tuple. The proof
uses the slot mapping from the remapped equations.

In the [Rust replay check](../tests/bench/answer_trace.rs), `X` and
`U` appear directly before `Y + Z` and `X + Y`. The input order is
`X, Y, Z`, since `U` has no arithmetic use. The test repeats `Y + Z`
and widens `X` explicitly. Even when `Y` and `Z` have equal numeric
values they occupy different input positions.

`SignedGraph.linked` relates evaluation of the decoded de Bruijn body
to the source comparisons at every tuple of the declared arity. It
also proves that the graph applies the family to the displayed tuple,
that the comparison holds there, and that the supplied hidden inputs
produce those results. This checks agreement for one
[elaborated graph](../tests/signed.py). Proving that Rust always
elaborates the same declaration and query remains open.

[SignedOpening.lean](SignedOpening.lean) gives the [destination-order
experiment](../PROOFS.md#ordering-destinations-by-definition) a separate
source link. It derives the wire permutation from the source, checks
the supplied plan against that result and replays its compact bytes.
Inverse readback recovers the original signed assignment. The graph
checker still uses the original source plan and the same compact
numbers. `coordinates` proves that the compact fields coincide exactly
when both the displayed and hidden coordinates coincide. This result
associates an opening with a graph. Rust separately checks the proof
under the actual statement and its own commitment.

[OpeningRanks.lean](OpeningRanks.lean) ties this opening to a unique
candidate rank whenever width-filtered answer support succeeds. Several
private inputs can share that rank. Given a successful computed census,
`matched` proves that exactly one eligible row packs to this opening,
even if the projection picked a different representative.

For computed queries the accepted answers appear in numeric tuple order.
A shuffled traversal can visit them in another order. The
[width comparison](../tests/signed_opening.py) constrains `120 − X²` to
`[−50, 50)`. The first three integer answers are `−49`, `−24` and `−1`.
The first two require a square above 127. At 8 bits `−1` keeps candidate
rank two and becomes the first displayed answer.

[SignedCertificate.lean](SignedCertificate.lean) proves that at one
source and width, equal answer lines identify the same visible tuple.
Equal certificates also identify the hidden tuple. For accepted
openings that is equivalent to equality of the compact fields, even
when the files differ in their optional final newline.

For a bare signed token the [integer reader](SignedSource.lean)
counts the minus sign against its 160-character limit. Canonical
nonnegative tokens therefore fit below `10^160`, and a negative
token must have magnitude below `10^159`. The source expression
lexer handles unary minus separately, including the signed literal
`-0`. The [cursor proof](DecimalText.lean) follows the UTF-8 offset
past the sign into the exact decimal substring. `readback` proves
that the width of a checked opening puts every displayed and hidden
certificate word within the limit and each reads back exactly.

The link checks the source query rows and tracks each `input` row
back to its signed graph symbol and original variable position.
For example, the query `mix X (int_mul X X) (int_mul Y Y)` can
display `mix 2 4 4` with either `%inputs 2 2` or `%inputs 2 -2`.
If `X` is directly bound at `int`, it keeps that sort even at
positive two. The private `Y` is interpreted as natural at two and
signed at minus two. The [signed checks](../tests/signed.py)
exercise altered input rows and changed operand order.

[InputCharge.lean](InputCharge.lean) separates the emitted
`%inputs` suffix from the checked claim. The [LF lexer](LFSyntax.lean)
recognizes the next aligned directive as a new declaration. End of file
closes the last declaration.
[LFFields.lean](LFFields.lean) recovers the printed fields and leaves
the following directive intact. `whole` locates that boundary in the complete generated certificate
using the parsed family name. `complete` recovers the original
private values in input order from the tokens after the claim.
`checked` locates the end of the claim and reads the input count from
the source declaration, independently of the proposed values.
For a [linked opening](SignedCertificate.lean), `charged` traces
each paid or interrupted position back to its input row, graph
symbol, original variable ordinal and source binding. Repeated values can share one graph
symbol while still incurring separate charges. This lexical
result assumes a checked claim and leaves elaboration separate.
The suffix byte length includes the leading newline, directive, spaces,
minus signs and digits.
The [answer reader](../src/core/lf_parse.rs) charges one tick per
magnitude digit. With no inputs, the suffix and charge are empty.

`budget` gives the ordered prefix of paid ticks for any allowance
remaining at the start of the input phase, assuming no external
interrupt. `shortfall` identifies the next unpaid input and digit.
Spending exactly the last tick finishes the inputs but leaves no fuel
for a successful answer. The [Rust trace](../tests/bench/answer_trace.rs)
checks partial reads at the two interior maxima of `X + Y = 201`,
including the later key read at the exact whole-trial limit.

[PooledInput.lean](PooledInput.lean) uses the same scanner for
valid and malformed trailers. Each token retains its digits until
the last byte has been paid for. `prefix_ok` gives the exact ordered
words available at that point, including earlier inputs when a
later token fails. `replay_eq` restores the caller's pool on either
outcome. `certificate` ties those words and paid positions to the
hidden tuple in the original source order. These laws assume a live
pool with its cached minus one and space for the input count.

[PooledSource.lean](PooledSource.lean) passes those same words to
the shared arithmetic replay. It pairs them with the free operand
IDs in original source order. A direct binding keeps its declared
sort. The sign of a purely private value selects its sort. Only
the literal table and arithmetic updates can request new pool
entries after the trailer. `trial_ok` preserves the first arithmetic
failure even when a later displayed occurrence disagrees.
`invalid` restores the pool after a malformed trailer. These are
input and arithmetic checks given an elaborated claim. Pinning,
direct bindings, family predicates and the remaining LF budget
are separate obligations.

[ClaimBindings.lean](ClaimBindings.lean) compares the live words at
the original argument positions. Repetitions use the first
occurrence. A pin test seeks its canonical handle without keeping
any new allocation. The comparison rejects any wrong length, sign,
origin value or pin, even when two distinct variables share a value.

[SignedSource.lean](SignedSource.lean) derives the comparison
domains from the source declaration. [LFBoundary.lean](LFBoundary.lean)
proves that the lexer separates a minus sign from a following digit. An unsigned
literal in a family expression is therefore nonnegative. Each
operand has the declared sort, including inserted widenings.
Natural addition and multiplication preserve nonnegativity.
Subtraction in a family body uses signed operands.

[IntegerCompare.lean](IntegerCompare.lean) derives unsigned and
signed order for live handles. For two negatives the comparison
reverses magnitude order. [FamilyDecision.lean](FamilyDecision.lean)
evaluates the closed family using those comparisons and the live
integer updates. Both sides of every conjunction must be decidable,
including a comparison following a false result.

[FamilyRewrite.lean](FamilyRewrite.lean) follows substitution through
the remaining lambda telescope. A closed subtree or one that omits
the current argument requires no rewrite visits. The traversal
preserves the de Bruijn index of every later argument and visits
every occurrence of the current one. [ProofHead.lean](ProofHead.lean)
interleaves these visits with the head descents that expose the
closed family body.

[ProofVisit.lean](ProofVisit.lean) reads the displayed literals from
the live pool and forces each comparison in the instantiated family.
A conjunction exposes both child heads before either child decision.
A negation reads its comparison again. `check_typed` derives the
ordered visits from the declaration and typed visible fields.
`pooled` proves agreement with the live integer evaluator whether
the family is true or false.

At the proof check, `rejected_iff` characterizes wrong polarity by a
false comparison and enough remaining fuel to report the decision.
If the allowance ends on or before the last proof tick, exhaustion
takes precedence. The exact charged prefix is still determined.
A checked proof must leave fuel for any subsequent key read.
`paid` locates this prefix in the whole-trial cost model.

[PooledClaim.lean](PooledClaim.lean) loads displayed literals and
hidden inputs in one pool, checks these bindings, runs the shared
arithmetic, evaluates the family and restores the original pool.
For the fixed scalar `%check decide` grammar, `trial_eq` derives the
decision for any decoded submission and digit allowance given the
stated pool space. `processed` keeps the displayed words available
to the key visitor up to the final rewind.

A decoded submission may fail before reaching the proof.
`refuted_iff` distinguishes an actual false decision from a bad
binding or a mismatched calculation. For a false decision,
[ScalarTrial.rejection](ScalarTrial.lean) measures the whole trial
through the last proof tick, including any extra digits in a padded
input. At or below that cost the isolated reader exhausts. Above it
the reader reports wrong polarity. No allowance publishes a key or
retains a new pool entry.

[LiteralSpine.lean](LiteralSpine.lean) implements the scalar part of
[argument visitation](../src/core/lf.rs) with registered node IDs.
It follows the application spine from right to left. In the current
LF cost model a natural or signed literal uses one tick. A widening
uses three, one each for the application, the opaque `of_nat`
constant and the suspended numeral. Pushing the widened result
preserves all earlier nodes and does not start a new descent.

[ClaimKey.lean](ClaimKey.lean) uses those reductions for the visible
fields. It appends the actual magnitude limbs and sort tags, then
reverses the buffer into source order before rollback. `published`
ties the owned key to the existing phase model. A trial that spends
its last tick on the final argument still withholds the key.
The [partial key test](../tests/bench/answer_trace.rs) checks each
allowance on a mixed claim, including equal magnitudes at two sorts.
The proof assumes the checked family and primitive registration and
the compiled earlier phase costs. General LF elaboration and the
correspondence with the Rust trace remain independent obligations.

[ClaimVisit.lean](ClaimVisit.lean) checks the same closed application
before the input phase. It descends the application spine and checks
the pending arguments in declaration order. A signed nonnegative
numeral checks the extra application of `of_nat`. `traced` relates
these operations on the literal stack to a scoped instruction for each
visible slot. `paid` identifies the exact part of that trace charged
within any prefix of a trial. This uses the fixed primitive domains
and closed codomains of the signed family parser.

[ClaimElab.lean](ClaimElab.lean) starts with the actual claim words.
The visible lexer rejects `-0`, so a minus sign identifies a negative
cell even after pooling. At an integer domain a nonnegative token
acquires a cast. Both signs require inspection of the argument type.
A declared integer enables elaboration. For natural-only declarations
the kernel mode matters, since an earlier use of signed arithmetic
or implicit arguments can enable the same work.

`issued` combines word allocation, elaboration and checking of the same
stack. It derives every visit before the first input digit for this
closed fragment, assuming the stated primitive registrations, a live
numeral cache with space for the visible words, and the ambient mode.

[ProbeOpening.lean](ProbeOpening.lean) builds the canonical compact
file for the exact witness returned by a private probe. A later hit
at a saved cursor agrees with a fresh search using both allowances.
`opened` uses exact private membership to recover the signed tuple
from the emitted file, without requiring a census of answers. A
correct public projection and a live slot prefix additionally fix the
first displayed key for every continuation. The [driver](../tests/signed_opening.py)
compares both private orders with the files emitted by Rust.

`grouped_hit` follows a successful [grouped draw](GroupedDraw.lean)
back to the exact private offset in either an ordinary or a late table.
The opening contains the full row at that offset. A checker fault
revisits the same position. A width rejection advances to the next
private row. In the shifted square example both 124 and 128 encode
the visible 4 at 16 bits, while only 124 fits at 8 bits. The same
test also opens a late key with two possible hidden inputs.

Given a linked opening and a permutation of each group’s private
positions, `locate_iff` identifies exactly one cursor from the compact
fields. Its public rank comes from the displayed prefix. Its private
offset is the position of the complete input row in the scheduled
group, including earlier width rejections.

### Enumerating bounded scalar answers

`no-lean --answer-support SOURCE` reads one `%query` or `%query all`,
including [computed arguments](#checking-a-signed-relation). It prints
each satisfying displayed tuple once in argument order, or `no_answer`
for the empty set. For example, running it on
[pythagoras.no](../examples/pythagoras.no) gives `triple 7 24 25` and
`triple 15 20 25`. No search trace or arithmetic plan is an input.

The natural query below has ten ordered input pairs.
It prints four lines, one for each of `p 0`, `p 1`, `p 2` and `p 3`.
The checker can recover a private pair for replay with `%inputs` from
each key. The command prints only the keys.

```no
p : nat -> type = z => lt z 4
%query all p (X+Y)
```

Key listing and witness recovery choose the same plan. A public box
can still contain rejected candidates, so listing tests each of them.
With no extra predicate, every group of checked rows has a witness.
A certified polynomial product also provides a witness at every rank.
Listing reads those keys directly. [`published_eq`](AnswerOutput.lean)
proves that the resulting list has exactly the same order as testing
every key for a witness.

Repeated query variables share a coordinate. Literal arguments are
fixed before extracting bounds. The enumerator flattens additions
and subtractions on both sides of a comparison. An equality with two
remaining variable occurrences gives a [signed view](AffineView.lean)
`x = ±y + b`. An equality or order test with one occurrence supplies
bounds. Each natural coordinate also supplies a lower bound of zero.

For example, `x + y = 0`, `-2 < x` and `-2 < y` give the three pairs
`(-1,1)`, `(0,0)` and `(1,-1)`. The enumerator transports both lower
bounds to the same representative. Reflection turns one into an upper
bound. Intersecting them leaves one axis with three values. All original
arguments are restored before checking the full statement, including
cycles, disequalities and nonlinear constraints.

[ScaledObservation.lean](ScaledObservation.lean) handles signed
nonunit coefficients. Keep `d*x = a*t+b` with positive denominator
`d`. The edge `u*x+v*y+c=0` supplies
`v*d*y = −u*a*t−u*b−c*d`. Normalize the sign before comparing
another observation of `y`. Parallel observations can agree for
every seed, contradict each other, or force one integral seed.

The [weighted solver](../src/affine/scales.rs) can cancel a common
factor of the new slope and denominator. That factor must also divide
the offset. `follow_iff` proves the exact reduction in either direction.
For `2x = 3y`, `5y = 7z` and `11z = 13x−163` the only candidate is
`(21,14,10)`. `recover_iff` checks every supplied slot in order, with
no rounding. The proofs start at the integer edges. They leave Rust
row extraction, traversal, resource limits and subsequent posting
to the original goals open.

When `a ≠ 0`, an observation is a partial bijection between the
integral seeds satisfying `d ∣ a*t+b` and the coordinates satisfying
`a ∣ d*x-b`. Each side is a residue class when nonempty.
Given a current seed progression `t = s*k+r`, the next exact read
requires `(a*s)*k + (a*r+b) = d*x`. The [progression solver](Progression.lean)
can return a checked empty family or a pair of progressions for
`k` and `x`. A refusal leaves the constraint unresolved.
`recover_step` proves that substituting the first progression into
the old seed retains exactly the seeds that satisfy every read so far.
`project_iff` gives each coordinate on that same surviving progression
by dividing its new slope and offset exactly.

[AffineProjection](AffineProjection.lean) checks the exact domain of
each representative. Only explicit endpoints and exclusions move through
the inverse view. A reflection exchanges endpoint roles. Omitting other
reads gives the same table as visiting every wire, including the order
and multiplicity of holes. An unrestricted root still has an entry.
A reflected cycle can pin that root before a later union moves it.
`Ready.pin_key` locates its new entry and `reconstruct` recovers the
original assignment in both directions. The theorem assumes the scan
covers both endpoints of every equation and allows either link direction.

[CompactHoles](CompactHoles.lean) checks projected domains with
explicit endpoints at most 63 apart. After testing membership in the
full signed interval, subtracting residues modulo 64 gives the exact
offset. Each surviving bit denotes an allowed value and vice versa.
An empty mask therefore rules out every original assignment, even
when another coordinate had the smallest individual domain.

[AffineListeners](AffineListeners.lean) relates the experimental listener
queues to eager reads on the dense table. Registering before a sequence
of links or reading afterward gives the same domains at the same slots.
Concatenation preserves both groups by moving just the top tag of the
attached queue. Executable checks use the two link directions, shifted
and reflected reads, and one-sided bounds from the
[Rust observer tests](../src/affine/observers.rs). The proof models
integer values and forest lookups. Pool lifetimes and undo records are
tested in Rust.

[Interval propagation](ScalarPropagation.lean) registers each comparison
with the original variables it reads. A newly finite endpoint, a change
of sign or the exclusion of zero wakes the comparisons for that variable.
The first change to a singleton or empty interval also wakes them.
Each endpoint can become finite, reach zero and cross it once, and
an interval with at most one value stays that small. A cycle of small
numerical changes therefore stops without scanning the whole interval.
The resulting bounds can still admit values that no witness realizes.
[Forward and inverse bounds](ScalarBounds.lean) handle sums, differences
and products. A square below ten bounds its input between −3 and 3.
A bounded integral product bounds each factor when the other cannot
be zero. An explicit `ne x 0` can establish this even if the interval for
`x` spans both signs. With no such constraint `X * 0` can have infinitely
many preimages of a single value.

If the ordinary affine box is already finite and within budget, its
ranks stay unchanged. Otherwise the checker looks for products whose
factors are [views of one representative](AffineProduct.lean). In the
first factor's coordinate `x`, the second is `±(x−u)`. Completing the
square gives `(2x−u)² = u² ± 4z` for a product `z`. Integer square roots
and inward division by two give the exterior endpoints and the open
interval to omit. A separate comparison can supply each endpoint.
Reflection exchanges the roles of upper and lower bounds.

For example, `x(x−u) = 0` with `u = 2²⁷⁰ + 1` has two possible inputs.
The [gap map](Gap.lean) puts those inputs at adjacent ranks without
visiting the integers between them. Multiple gaps may overlap.
`Gaps.restore_iff` shows how to recover a retained rank from a signed
view of its original value. The checker sends exterior bounds back
through the inverse view for other comparisons to use. If the product
is compared with a third view, the checker can also remove its slope.
For example, `xy = x + 6` becomes `x(y−1) = 6`.

[Product bounds](ProductBounds.lean) use both representatives and the
zero of each factor. The checker moves the overall sign into the interval
and orders the factors before combining observations. For example,
`x + 1 < xy` and `yx < x + 5` give `1 < x(y−1) < 5`, bounding both
inputs. Either inequality by itself leaves unbounded solutions. The same
analysis accepts a shift of the whole product or a reflection of both
sides. Every restored row still has to satisfy the original comparisons.

Two products can share just one factor. In the
[common-factor example](../RELATIONS.md#bounding-products-with-a-common-factor),
`xy = 3000003` and `x(y+2) = 3000009` imply `2x = 6`.
The checker first gets `x = 3`, then uses the product intervals to
obtain `y = 1000001`. It can apply this step when both original intervals
are finite but much too wide to enumerate.

For `(r−u)(s−v)`, hold `r`, `u` and the identity of `s` fixed and vary
the offset `v`. The [hull laws](SecantHull.lean) `push_ok` and `seek_ok`
justify discarding redundant endpoints and searching by tangent.
The [two sweeps](SecantSweep.lean) give both slope bounds. By `bounds_iff`
and [`Secants.derive_iff`](SecantGroups.lean), the combined bounds impose
exactly the inequalities from all eligible pairs of observations.
The checker never builds the list of pairs. It uses the resulting
intervals to bound each opposite factor once, keeping the original
equations and exclusions for the final check. For example, two zero
products can force `x = 0` while leaving `y` unbounded.

After the first box exceeds the budget, propagation can resume even
with finite endpoints. In the same example, `2w = z+1` may be visited
before `2z = y+1`. Once `y = 1000001` forces `z = 500001`, the checker
revisits the first equality and obtains `w = 250001` regardless of
the initial order.

An enclosing sum or product may supply the first useful interval
only after propagation. The [source reader](AnswerSupport.lean) uses
the same inverse as the ordinary slot update. It passes the resulting
endpoints down to nested products and translated differences. For
example, bounds on `2(xy)` and `2(x(y+u))` can then constrain `ux`.
The procedure also handles a repeated summand and a negative scale.

[LiveSecants](LiveSecants.lean) models the Rust stack of rule indices.
Repeated ports and shared roots post a single pending visit. Once a
rule has been popped, its own writes may post it again. A newly finite
endpoint bypasses the ordinary numerical allowance. A change to a
singleton inside a finite interval can consume that allowance.
`revisited` proves delivery on a draining suffix. `rescan_ok` and
`narrowed` justify combining retained observations with fresh reads
of the original source against the same witness. The late sweep clips
the combined endpoint proposals separately and keeps all existing holes.
`reopened` shows that changing either endpoint posts every subscriber
for another drain. These laws assume the supplied root map, bounds and
notification trace. They do not require propagation to find every bound.

[LiveCredits](LiveCredits.lean) accounts for each numerical request
against the balance of its projected root. Two writes can spend two
units while posting a single visit to a pending reader. Structural
changes need no credit. A late proposal that changes an endpoint posts
once, even on an exhausted root. The next drain inherits the remaining
balance. Given the recorded writes and a completed drain,
`resumed_dispatch` identifies the revisited rule occurrences through
their original ports. Sharing a balance preserves separate factors
and witness coordinates.

[Translated observations](ShiftedSecants.lean) can also share an
unknown output. For example, `xy = t`, `x(y+2) = t+6` and
`(x+2)y = t+2000010` force `x = 3` and `y = 1000005` before there is
any finite bound on `t`. Substitution into the first product gives
`t = 3000015`. Moving the product sign through each comparison leaves a
signed target representative and a constant. `Secants.shifted_ok`
shows that the representative cancels from every slope in its group.
A different origin or opposite sign requires its own group.
The [whole-source checks](../tests/answer_support.py) exercise both
distinctions even when all displayed fields have known values.

One product can supply an endpoint to another. If `xy−t` lies in
an interval and a group narrows `t`, the sum of those intervals bounds
`xy`. With `xy+t` the target interval is reflected first. The
[comparison reader](ComparisonSides.lean) also obtains this observation
from `xy = t+z` when `z` has bounds. A [copy of a factor](FactorDifference.lean)
can shift its peer, as in `xy−x = t`, leaving `t` available as the supplier.

[OrderedSecants](OrderedSecants.lean) takes the relative bounds together
and schedules the absolute bounds by representative. `Ordered.once`
proves that the retained groups are visited exactly once.
[DependencyOrder](DependencyOrder.lean) counts each distinct internal
supplier once and ignores self-edges. `ready_before` orders every ready
job after its suppliers. `blocked_iff` identifies the remaining cycles
and the jobs waiting on them. Those jobs all read the same completed
acyclic prefix. A job cannot use its own update to schedule itself again.

[Registration](DependencyRegistration.lean) visits the supplied ports
in order. A job is added only if the producer’s latest reader differs.
Even interleaved repetitions such as `a,b,a,b` create just two pending
dependencies. `registered` proves the reader order and waiting counts.
`released` accounts for each decrement, and `still_waiting` identifies
the blocked suffix by the residual counts. The
[Rust scheduler](../src/affine/secants.rs) publishes temporary bounds
only from ready jobs with readers. A reader in a cycle still counts.
`Ordered.selective_eq` proves this policy yields the same final updates
as exposing every ready proposal while freezing the blocked snapshot.

The checker retains the original query and private input order. Only
inferred endpoints are clipped. Recovered answers still have to satisfy
all original operations, comparisons and exclusions. The Rust queue and
the Lean source reader can find different bounds, particularly for large
cycles. Either can decline an unresolved query even if a finite answer
set exists. Such a refusal does not certify an empty set.

A [fixed scale](GroundedSecants.lean) can be literal, pinned by the query,
or determined by the initial intervals. For example, `2 < y < 4`, `xy = t`
and `5x = t + 2000010` give `3x = t`, then `x = 1000005`.
The collector reads each linear row in both directions when its target
coefficient is a unit. For `kx − t`, the offset `−k` on a constant zero
peer supplies the secant column. Negating the entire row reverses both
interval endpoints and the offset. This step uses the fact that the
peer is fixed at zero. A free peer still requires matching target signs.
No extra slot enters the assignment, so reversing the first occurrence of
two hidden inputs changes their certificate order just as before.

The same views supply bounds inside larger expressions. For example,
`Y(−Y) ≤ 0` holds even before either endpoint of `Y` is known. In
`X² − Y(−Y) < 5` both squares must therefore be below five. The
[shared-root bound](AffineProduct.lean) gives the finite extremum
and projects the resulting interval back to the factors. A nonzero
product excludes zero from each factor. A fixed summand transports
the exclusion through addition and subtraction.

[Quadratic observations](QuadraticRegion.lean) combine all linear and
square contributions on each representative. For example, bounding
`x² + x + y²` uses the minimum of `x² + x`, even if the two occurrences
of `x` are separated by the other square. The [integer extremum](QuadraticWindow.lean)
uses the two integers bracketing the vertex. Scaling `x²+x` by a large
positive coefficient still gives a minimum of zero. Prefix and suffix
intervals bound the other terms in one pass. The discriminant gives
each root's surviving interval and any open gap.

[Polynomial preimages](QuadraticExtension.lean) subtract the constant
term from each supplied bound. For a nonconstant line, signed division
rounds each endpoint inward to the exact integer interval. A constant
polynomial accepts every input or none.

For `x² ≠ 4` remove just `−2` and `2`. For `x² ≠ 5` keep both. A quadratic
can attain the forbidden value only at an endpoint of the equality
hull. At an interior integer both neighbors would obey the outer
bound, contradicting the sign of the second difference. A nonconstant
line cannot tie its neighbor. The preimage computation tests both
endpoints in the original polynomial before excluding either one.
`preimage_iff` covers the whole band and all its forbidden values.

For [ordered source equalities](OrderedDefinitions.lean), a field can
be reconstructed from earlier fields. The [reverse pass](QuadraticSweep.lean)
combines the signed weights of all uses belonging to one observation
before visiting the producer. `schedule_order` proves that targets are
visited at most once. `work` counts the dispatched coefficient entries,
independently of the weight or number of paths through a shared sum.
Distinct consumers and excessive weights can leave an intermediate
as a boundary. Nonlinear products of independent roots keep their
original constraints. Inference may still miss finite bounds.

If the direct box exceeds the budget or lacks an endpoint, the checker
can rank the remaining inputs and reconstruct ordered outputs from
left to right. For example, `t₀ = x²+x` and
`tᵢ₊₁ = (tᵢ + y) + (tᵢ − y)` share each previous value twice. After
64 steps, `t₆₄ + y² < 10` leaves exactly 14 rows with every `tᵢ = 0`.
The [test](../tests/answer_support.py) replays all of them.

The ordered fallback checks each intermediate before using it in
another operation. A magnitude of `10^320` or more rejects the entire
census, even if an earlier candidate succeeded. This limits growth
through repeated squaring even for a single row. No value is rounded
or clipped in the original statement check.

If the independent box still fails, the checker can
[split an original input](SplitSupport.lean) and repeat the analysis
inside each branch. For example, with
`1 < y < 5`, `xy = t` and `5x = t + 6000030`, the scale of the first
product has three possibilities. Pinning each value makes the difference
`(5−y)x = 6000030` available in that branch.

The [choice](BoundaryChoice.lean) uses the incidence of original
arguments, independently of which representative the affine forest
selected. It prefers an input that makes an entire operand of a mixed
product constant. A small unrelated interval therefore need not take
priority. `choose_slot` proves that permuting the candidate list leaves
the selected argument position unchanged. Each branch constrains that
same position in the full source row. Different values cannot duplicate
a private row, though their visible keys can coincide.

Another scale can still be unknown in a branch. For example, add
`1 < v < 5`, `uv = r` and `5u = r + 6000030`, then require `x < u`.
Splitting `y` and `v` in either order recovers the same three rows.
The split uses original input slots throughout, so a private completion
retains the argument order needed for the certificate.

The last value of a coordinate can emerge after the coefficient pass.
For example, `y > 0` and `y² = 4` leave the interval `[1,2]` before
the gap removes 1. The checker can specialize the original slot to 2
and rerun the same analysis. `choose_productive` preserves priority for
a multi-value input that grounds a product. A newly fixed product
operand comes before an unrelated axis. `choose_fresh` excludes an
already used source origin, including its other named occurrences.

During fallback the checker can [prove a branch empty](RowConflict.lean)
before constructing its grid. It groups observations with the same
coefficients on the same original representatives, moving a shared
expression's sign and constant into each allowed interval. For example,
at `y = 5` the equations above require `5x−t` to be both zero and
6000030. A contradiction closes this branch even when the remaining
inputs have no finite bounds.

Excluding every integer in the intersection has the same effect.
`exhausted_iff` proves that a surviving integer exists exactly when
`exhausted` returns false. The scan advances through sorted exclusions.
A duplicate or an exclusion outside the intersection cannot cover a
missing point. `conflict_ok` connects this test to the collected rows.

Without a contradiction certificate, each independent class, including
every hidden input, still needs finite endpoints after transport.
To limit growth under repeated squaring, the analysis forgets derived
expression endpoints of magnitude at least `10^320`, the product scale
of two maximum-length literals.
The final statement check uses exact integers.

The first plan in [ComputedSupport.lean](ComputedSupport.lean) enumerates the classes
containing original input coordinates. It reads their bounds from all
occurrences, including computed results that share an affine class.
For inference, it also substitutes the computed fields into the family
comparisons. `analysis_iff` proves that adding these comparisons preserves
the full statement at every tuple. For example, exposing the expressions
behind two fields fixed at `XY = 0` and `X+Y = 3` gives the two input
pairs `(0,3)` and `(3,0)`. Dropping the sum leaves infinitely many
completions. The checker evaluates each computed field from the inputs
before checking the original statement. The budget is 65,536 cells counting the complete tuple
length times the product of independent class widths. Each width counts
at least one so that an empty class cannot mask an excessive independent
class.

Nested splits share that single budget. A child pays setup before
planning and passes only its unused allowance to its next sibling.
The strict decrease proves termination without a separate depth limit.
Setup charges the argument cells,
one per comparison, each operand node and one extra visit per argument
reference. It also charges one cell per query. Each branch adds its
pin during setup. Proving a contradiction pays for that setup alone.
Every enumerated box pays for all candidate cells before filtering.
The `solve_cost` and `split_ok` bounds include setup and the
retained input rows.
All branches must resolve before a split can yield rows. Exceeding
the shared budget declines the census. Successful unsplit boxes keep
their original ranks and charges.

When the existing enumerators decline, [PolynomialFields.lean](PolynomialFields.lean)
tries the first unpinned source origin as a single integer parameter.
It follows original equalities, solving additions and subtractions in
either direction. Products of known fields use the same degree-two
[arithmetic](PolynomialRow.lean) as span validation. The table keeps
the original hidden and repeated coordinates. A stalled table,
a surviving higher-degree term or an excessive coefficient can leave
this path unavailable.

Each equality waits for exactly one unknown occurrence. The reverse
index retains repeated reads of the same origin, so filling one slot
removes all of its occurrences from the pending counts. A priority
queue preserves source order among competing definitions, including
an earlier definition that must wait for the next pass. Each count
can reach one only once. Equations whose inputs are already determined
still contribute their final guard, without repeated lowering during
propagation.

[PolynomialRuns.lean](PolynomialRuns.lean) intersects exact polynomial
preimages. One sweep removes open gaps and forbidden roots.
[PolynomialSupport.lean](PolynomialSupport.lean) applies these tests
to every pin, alias, natural domain and source guard. A nonconstant
affine field distinguishes the surviving roots. The returned rows
contain precisely the original satisfying assignments, once each,
within the same 65,536-cell output bound. A missing finite endpoint
is a refusal. A contradiction gives empty support.

For example, `2x(x + 2) < 30` admits the integers from −4 through 2.
Adding `y = x(5 − x)` and querying with `x = 1 − X` and `y = Y + 3`
recovers both input values for every answer. Existing successful
enumerations retain their original ordering.

[AnswerOutput.lean](AnswerOutput.lean) keeps any successful projection,
including its witness choices. If all previous plans decline, it tries
[an independent polynomial product](#ranking-independent-polynomial-components).
For example, the shared literal `k` below leaves two axes of seven
values apiece. Each of the 49 keys determines the inputs `X = 1 − x`
and `Y = y − 2`.

```no
p : int -> int -> int -> type = x y k =>
  lt (int_mul (int_add x x) (int_add x k)) 30 &
  lt (int_mul (int_add y y) (int_add y k)) 30
%query all p (sub 1 X) (int_add Y 2) 2
```

The full row width includes the hidden inputs. Each inspected component
costs one full row of the 65,536-cell field table. A local polynomial
with no surviving integer rules out every global assignment. For
example, excluding all seven values of `x` settles the query even if
`y` has no upper bound. `QuadraticProduct.empty` proves this by
restricting any proposed witness to the contradictory component.

A component whose coverage is unknown cannot justify an empty answer.
The checker can still inspect later components for a contradiction
while the field allowance lasts. Otherwise every component must provide
a checked axis. Each axis divides the remaining rank allowance by its
size, and the complete product must fit the 65,536-cell output bound.
An unresolved or excessive product declines before any output.

A wide query can also have disconnected coordinates. Remove the
condition `x < u` from the two-scale example. Each independent triple
has three solutions. Solving each triple once and joining the results
gives nine rows. Six copies give 729 rows. A repeated variable keeps
all its occurrences in one component, while two atoms that share
only a fixed literal can separate.

[SourceComponents.lean](SourceComponents.lean) labels the original
argument origins with the same [incidence computation](FactorLabels.lean)
used for natural factors. Each component retains its own atoms and
the original argument layout. `component_source` proves that selecting
the owned positions of local assignments reconstructs exactly a source
witness. This includes private inputs interleaved across components.

[ComponentSupport.lean](ComponentSupport.lean) passes the remaining
allowance from one component to the next. A failed search returns
only its unspent units. Another component can still prove the
whole query empty. For example, `x² = 2` leaves no integer solution
regardless of an unbounded `y`. Replacing 2 by 1 leaves the unresolved
axis and the checker declines.

The solver reserves all intermediate and final product cells before
assembling any rows. Singleton tables are combined first, preserving
the relative order of every actual choice. If a join would be too
large or a component is unresolved, the checker can spend the remainder
on directly observable local predicates and retry. It never publishes
a partial product. The incidence scans, local solves, any extra tests
and every materialized product share the same budget.

[ComponentProduct.lean](ComponentProduct.lean) proves distinctness
and coverage on the selected positions. Reconstruction and the final
statement check run on the joined tuples. Several private completions
can still give a single displayed key.

For example, if `X+Y` and `Y+Z` are natural and both below 20, the
input box contains at most `20³` triples. Each candidate has five cells,
including the two sums. The budget charge is `5 × 20³ = 40,000`. The
two calculated sums contribute no additional axes. All 400 displayed
pairs occur, since `Y = 0` is always available.

[AnswerSupport.lean](AnswerSupport.lean) and `computed_exact` prove that
on success each full tuple occurs exactly once if it satisfies
`SignedText.Statement` and never otherwise. `support_exact` proves the projected keys are distinct
and a key survives exactly when it has a completion. `support_witness`
recovers the full row by appending the chosen inputs to the displayed key.
For signed plans, [support_iff and support_record](SignedSupport.lean)
apply the width test inside the search for a completion. At a wider
width additional keys may appear before earlier answers. `support_wider`
proves that filtering the wider stream by the original acceptance test
recovers exactly the earlier order for the same shuffle choices.
[Tests](../tests/answer_support.py) replay
the resulting judgments with `no-check` and compare the projected set
with weighted [answer draws](../RELATIONS.md#drawing-distinct-scalar-answers).
In one example 42 completions give 14 keys. The proof concerns the
decoded statement. Completeness of Rust search remains open.

#### Splitting a connected source before a large join

```
p : nat -> nat -> nat -> type = s x y =>
  lt s 2 & lt x 200 & lt y 200 &
  lt (mul x (mul x x)) (add 1000 s) &
  lt (mul y (mul y y)) (add 1000 s)
%query all p _ _ _
```

Pinning `s` leaves 200 × 200 possible pairs by interval bounds.
Fixing its *occurrences* separates the two tests. At zero each
axis keeps ten values, and at one each keeps eleven. The two
products therefore contain 100 and 121 answers.

[BoundarySlice.lean](BoundarySlice.lean) proves that replacing every
free alias by the selected value preserves exactly the corresponding
slice of the original statement. `specialize_ports` removes only that
origin from the ordered factor incidences. The remaining component
labels are independent of the chosen integer. Even a value already
known by affine analysis can separate two components. When a field
will be reconstructed later, only a proved singleton can use it as
a boundary without spending a separate input digit.

The [planner](ComponentSupport.lean) first tries the ordinary box at
the rank it will visit first. If that box fits a proportional share
of the allowance, it reuses the result and keeps ordinary search for
the other values. A contradiction that costs no candidate cells gives
no estimate for the remaining values. On an expensive probe, the
planner can pay once to label the specialized graph. It reuses these
labels and the same original column order in every slice.

A join larger than its projected share can trigger local screening
before the product is built. The checker compares the cost of each
screen with the remaining product size, accounting for contractions
already found. Even a rejected row pays for its test. The share guides
the decision, while each finished slice can use the entire remaining
allowance. `connected_ok` and [`solveAt_ok`](SplitSupport.lean)
account for setup, the optional probe and graph scan, each branch
and the retained rows. An unresolved slice declines this enumeration.
No choice of separator guarantees that every finite set will fit.

#### Competing definitions at one original coordinate

Take `y = x+x`, `y = x*x` and `z = y*y`. Using `x²` first makes the
expression for `z` quartic. Using `2x` keeps it quadratic. The other
equation still restricts `x` to 0 or 2. At `x = 3`, the formulas
disagree on `y` and both fail the original constraints.

[WriterPlan.lean](WriterPlan.lean) checks proposed writes at physical
pivot addresses through the signed class views. A translated origin
or reflection preserves degree. Algebraic cancellation may lower it,
so the comparison uses the actual result. For the same external
coordinates, `alternate` proves that successfully compiled schedules
agree on acceptance and on the full accepted assignment. `atRank_ok`
then reads the requested slots in their original order, including
private or repeated inputs. Failure to compile is inconclusive.

[WriterQueue.lean](WriterQueue.lean) models the competing offers after
compulsory writes. It keeps the oldest available offer at the lowest
degree, with unrepresentable results last. Each strict improvement
posts one entry, at most four per live class. `dispatch` proves
that skipping obsolete entries preserves the choice. `execute`
connects a saved proposal to its original equation after intervening
writes, provided earlier inputs remain intact and its output is free.

[QuadraticMinimum.lean](QuadraticMinimum.lean) finds the least absolute
value of a multiplier on the surviving integer runs. It splits the
legal ranks at the [quadratic turn and sign changes](QuadraticProfiles.lean).
Between cuts the magnitude is monotone. Test each start, its predecessor
when present, and the last rank. For `x² − 8` on `−10 ≤ x ≤ −1`,
the sign changes at `−2`. Its predecessor `−3` gives the minimum
magnitude of 1. A gap can move that predecessor to a different run.
`minimum_eq` proves agreement with exhaustive evaluation. An empty
support gives no minimum. A minimum of zero means a legal rank
makes the multiplier vanish.

The same scan records the original ranks where a probe found zero.
`zeroPositions_length` bounds that list by two. For a nonconstant
multiplier, `zeroPositions_exact` proves it contains every surviving
root. A constant zero multiplier can vanish throughout a run while
only the first and last positions are probed. A zero identifies a
case for checking the original constraints. Removing that position
requires a separate contradiction.

#### Checking signed arithmetic through a producer schedule

An arithmetic definition can outgrow a quadratic projection while
the candidate input remains finite. With `x = 1−X` and `−1 ≤ X ≤ 5`,
retaining the signed endpoints gives `−4 ≤ x ≤ 2`. Bounding the
magnitude of `X` alone would lose that upper bound. The interval for
`x*x*x` fits a magnitude allowance of 64.

[DirectedBounds.lean](DirectedBounds.lean) checks a proposed sequence
of original equation positions. It retains the extreme legal ranks,
consults the actual runs for a zero divisor, and uses the signed
interval laws in either direction. A final pass checks the arithmetic
of every right-hand side, including one with an already fixed result.
The allowance covers indexing, the seed, every queue pop and that
final pass after the caller’s heap scan.

[ProducerBoundary.lean](ProducerBoundary.lean) allows a bounded
part of this graph to share one mutable slot and any literals with
the remaining equations. For `x = 1−X`, the cube of `x` can be checked
locally while an exterior product `x*y` waits for `x`. The check
excludes exterior rows that could already assign a slot, including a
product with a literal zero and an invertible repeated addition.
`Certificate.interleaving` proves that the exterior must wait until
the shared slot is assigned. No exterior write can then overwrite a
covered slot. The original equation positions identify the same
writers even when a zero product fires early. Agreement on the seed
and the supplying equations determines the required fields. The
remaining equations and guards still decide whether a full row survives.

[ExteriorWrites.lean](ExteriorWrites.lean) lets several definitions
agree on a component controlled by one physical pivot. For example,
`y=x²` and `y=(x+1)(x−1)+1` agree throughout the input range. A
further `z=y²` followed by `d+d=z` leaves two equations for the two
remaining slots. A trial at odd `x` can still fail the division by two.

`retained_ok` checks the local identities over signed runs using the
transported forms and their physical owners. `partition` counts every
original equation touching a remaining slot once. When this count
equals the number of remaining writes, each of those equations has a
unique destination outside the component. Even a zero shortcut respects
this assignment because an inverse product required a nonzero divisor.
`safe` proves that every legal prefix respects the signed interval
bounds. It requires no completion of the exterior equations.

[ProducerOwnership.lean](ProducerOwnership.lean) explains the count
check. When the number of initially live equations equals the number
of fresh writes, every legal alternative prefix uses the same writer
for each slot it supplies. `safe_prefix` bounds those writes assuming
only the initial values and the equations used so far. `completion`
then gives agreement of the requested fields for full solutions at
the same seed. The model takes the original ports, legal runs,
magnitude limit and pop positions as inputs.

When more equations than writes are active, two producers may both
supply the same slot. For example, `y=x²` and `y=(x+1)²−5` agree
only at `x=2`, giving `y=4` and `z=y²=16`. After the interval pass
bounds every computation, [PointReplay.lean](PointReplay.lean) checks
the recorded writes at each retained seed and tests every arithmetic
equation against the resulting row. A nonconstant quadratic difference
leaves at most two ranks. Identical formulas can leave many more.

`checked` accounts for one selection, all recorded writes and every
equation per rank. The caller supplies a separate ceiling on the total.
`Checked.safe` shows that every legal prefix agrees with the same
arithmetic row, including inverse writes through a competing producer
and early zero products. Logical guards can still reject a rank. An
unpaid check, a nonintegral inverse or a single incompatible equation
leaves this attempt inconclusive, even after earlier ranks succeeded.

[InteriorDivisor.lean](InteriorDivisor.lean) checks a multiplier
derived from the same physical pivot. If `x` ranges over −4 and 4,
then `2x` has magnitude 8 at both ranks, although the interval between
its endpoints contains zero. In `(2x)z=(x²)²`, this gives `|z| ≤ 32`.
`Issued.bounded` intersects the ordinary inverse interval with the
symmetric quotient bound before checking the original operation.

`inspect_ok` accounts for each distinct endpoint after the profile
cuts are available. A repeated request for the same physical slot can
reuse a positive minimum or a witnessed zero. A different owner cannot
reuse this result. When a derived divisor supplies an inverse, the
ordinary count alone no longer suffices. The solver needs the local
equations and exterior count, or complete point replay.

`Exterior.safeWith` tracks prior writes and destinations still waiting.
An early zero product can only read a multiplier that is already known.
By then the actual wire agrees with its retained polynomial, so the
certified lower bound applies.

[InverseQueue.lean](InverseQueue.lean) derives the order of delayed
inverses from the original reader index. Each ordinary write wakes its
readers on the stack. A parked equation has one missing operand. Its
next ordinary wake can only mean that this operand is already known,
so a stale entry needs no divisor check. When ordinary work drains,
the newest still-needed inverse runs first. Its writes can wake more
ordinary readers before the next delayed visit.

For `n` original equations, `visits` bounds dispatches by `5n`. Each
position starts with one visit and can reserve one delayed visit.
Each newly known wire wakes its reader list once, accounting for at
most three port occurrences per equation across the whole queue.

[InverseDiscovery.lean](InverseDiscovery.lean) starts with literal and
seed slots, assigns physical owners and computes which multipliers
need a minimum. `discovered` proves that the structural fuel suffices,
that the queue is drained on success and that the resulting cache is
sound. The debit record distinguishes the per-equation visit from
the profile search and its endpoint samples. The separate component
checks still decide whether the resulting bounds can be used.

A retry can use several finite pivots when no single pivot supplies
the component. Each mutable wire has one physical owner. A defining
equation may share literals, but all its mutable ports must agree on
the owner, including a result another equation already supplied.
[ProducerSections.lean](ProducerSections.lean) filters the original
sequence into these sections. The local address counts preceding
retained equations, so equal equations keep separate occurrences.
`safe` transfers the per-section bounds back to the global order.
Original comparison guards still see the joined values, and
`observations` preserves repeated and private reads in caller order.

The bound for an inverse is about magnitude. At `2d=81` the signed
endpoints give the interval [40,41]. Exact replay rejects the rank
because neither endpoint solves the equation.

[TrialLedger.lean](TrialLedger.lean) starts at the balance left after
the first attempt. A retry pays for its own heap scan, indexing,
each visited producer, partitioning and each component audit it reaches.
Only deferred components enter the common point-check ceiling.
Two groups of 390 ranks at 21 jobs per rank cost 16,380 jobs together.
If a point fails, earlier work stays spent and later groups cost nothing.
Insufficient credit or a missing certificate leaves the retry unresolved.

#### Checking a possible zero before retrying

Suppose a multiplier vanishes at ranks 1 and 3 of the original
interval [−3,1]. The corresponding values are −2 and 0. If a
contradiction removes −2, the second probe still tests 0 at the
original rank 3. A divisor of zero by itself proves nothing about
the rest of the assignment.

[ConflictRanks.lean](ConflictRanks.lean) groups requests by physical
pivot and sorts distinct original ranks. Each probe uses a fresh
[ZeroProbe](ZeroProbe.lean) trail with the original pins, arithmetic
and guards. Only a proved conflict removes a rank. An unresolved
hypothesis remains available. An exhausted scan returns no partial
edits. `witnesses` preserves complete original assignments and every
ordered read from them. `impossible` requires the input domains to
cover every assignment before a fully removed axis can refute a goal.

[DivisorRetry.lean](DivisorRetry.lean) also examines waiting multipliers
that belong to finite pivots. Each contributes at most two sampled
zero positions. Its profile work precedes the per-rank charges and
the sparse run edits. A changed domain needs a new certificate.
`refreshed` starts discovery with an empty cache on the new runs and
the remaining allowance, keeping every original address.

[RetryReplay.lean](RetryReplay.lean) follows a physical axis through
this retry. For a nonconstant waiting multiplier, `nominated` places
every legal zero in the ordered requests when the retry publishes a
result. The probe still needs to demonstrate a conflict.
`receipt`, `edited` and `paid_cut` recover the scan and the exact
span and hole debit for a changed axis. Unresolved probes retain their
ranks. A zero balance cannot publish a change or refute the clause.

For a fixed axis, `Edit.replay` preserves the ordered concatenation of
any witness-backed results, including repeated answers. If a checked
query row extends to the original probe snapshot at the selected slot,
`Edit.rechecked` recovers the same specialized query at the rank shifted
by earlier omissions. This assumes the physical rule and slot mapping.
It does not assert the same enumeration order if a retry selects a
different pivot. The [comparison](../tests/bench/retry.rs) checks the
Rust decision, remaining budget and surviving signed values against
[Lean](RetryReplayCases.lean) on two interacting requests, including
the exact credit boundary.

#### Late choices on original coordinates

Ordinary search can use a finite *necessary* set after the existing
choices stall. Consider `2x(x+2) < 30`, `2y(y+2) < 30` and `x < y`.
Each independent projection gives seven integers from −4 through 2.
The two runs include 49 pairs, but only 21 satisfy the source. The
digit for `x = 2` has no completion. Empty candidate runs prove
infeasibility. A missing certificate or excessive width leaves the
branch unresolved.

[LateBindings.lean](LateBindings.lean) supplies equivalent reads of
shared arithmetic and unit products. [The producer sweep](PolynomialFields.lean)
can start from a supplied free origin, including a private input or a
member of a cycle. For example, choosing `x` in `x = 2y`, `y = 2x+3`
lets the second equation supply `y`. Rechecking the first leaves only
`x = −2`. [PolynomialSupport.lean](PolynomialSupport.lean) checks
every retained equation, even when its output was already populated.

[LateChoice.lean](LateChoice.lean) keeps occurrences by their source
positions. It projects each requested component with the same source
labels and placeholder construction used for polynomial products.
`restored` connects each recovered field to its original port path.
Each full witness belongs to one digit of the selected axis. Every
branch reinstates all source obligations at that value, including
comparisons between owners.

[LateInverse.lean](LateInverse.lean) normalizes a destination in one
original coordinate. `lowerAt_bound` handles pins and repeated aliases
before any equality is assumed. For a signed unit view, `destination_iff`
inverts either orientation. For a nonzero scale, `target_iff` requires
an exact quotient. For example, in `2x = 3y`, a fixed `x` determines
at most one `y`. A remainder rejects that digit alone.

[LateSupply.lean](LateSupply.lean) checks the proposed pivots and an
ordered list of source equalities. Every independent axis needs finite
runs. At each step the available inputs must determine the destination.
Addition and subtraction work in either direction. Inverting a product
also requires a nonzero factor. For a signed view, `rank_zero_iff`
transports its zero to the pivot and tests whether that rank is absent.
With `x*y = z+2`, omitting `x ≠ 0` can leave `y` free at
`x = 0, z = −2`.

[ZeroProbe.lean](ZeroProbe.lean) checks another source of nonzero
evidence. If `x*y = t−3` and `t ≠ 3`, assuming `x = 0` forces
`t = 3` even while `y` remains unknown. Changing the guard to
`y ≠ 3` leaves the assumption open. A zero multiplier fixes the
product and leaves the other input free.

When `d*y=n` has a known nonzero integer factor and a known integer
product, [ProbeValues.lean](ProbeValues.lean) checks the Euclidean
remainder for either sign of `d`. A nonzero remainder refutes the
hypothesis. An exact quotient supplies `y` on this probe’s trail.
If either expression still depends on a parameter, the inverse waits.
For example, `2*y=T+3` has integer solutions despite its odd constant
term. The model uses magnitude limits for coefficients. Exceeding
the limit or spending the final work unit supplies no evidence.

For `y=x²`, `2*z=y²+3` and `w*(x+1)=z²`, testing `x=−1` forces
`z=2` and the impossible equation `0=4`. On the original interval
`[−4,2]`, the [rank check](ConflictRanks.lean) removes ordinal 3.
Testing that rank alone leaves six positions for the original search,
including the even inputs where `2*z=y²+3` will fail.

[ReaderIndex.lean](ReaderIndex.lean) registers each rule once per
distinct wire in original order. The probe visits newly known wires
in FIFO order. `budget` bounds one fresh hypothesis by one plus the
number of port occurrences, after indexing. Repeating a hypothesis
can reuse its verdict only for the same snapshot. `determined`
combines this evidence with an existing nonzero test when checking
an inverse step.

The same index supports an indeterminate input. Consider
`x*y = k*y + z` after two completions agree on `x`, `k` and `z`.
The two observations of the common result imply
`(x−k)*(y₁−y₂) = 0`. If the pivot ranks omit `x = k`, the values of
`y` agree. Otherwise [ProbeValues.lean](ProbeValues.lean) holds the
pivot fixed at `k` and keeps `y` symbolic. The shared terms cancel,
forcing `z = 0`. A guard `z ≠ 0` therefore rules out this pivot value.
Without such evidence the probe declines. It never assumes that a
factor missing from its table is nonzero.

[FiberLabels.lean](FiberLabels.lean) transports the difference of two
completions along original equations in either additive direction.
A product requires an agreed multiplier with a known formula.
[Fiber.lean](Fiber.lean) checks compatibility at one signed pivot
and bounds the unknown from the interval of constant differences.
The nonzero slope is an integer, so division cannot increase that
magnitude. [WriterBounds.lean](WriterBounds.lean) then joins ranges
from all writers before any dependent read, checking each right-hand
side before cancellation. [FiberRecovery.lean](FiberRecovery.lean)
uses that same pass to transport both agreement and interval
membership to every required original slot.

[FiberAgreement.lean](FiberAgreement.lean) derives the marks that
permit these comparisons. Two solutions need agree initially only
at the chosen pivots. Each visit names an original producer. A reverse
product needs a nonzero divisor justified by a literal, a transported
rank exclusion or the current snapshot’s zero probe. A cached failure
leaves the slot open. Among the given free slots exactly one unmarked
input must remain after removing every producer destination.

`Proposal.checked` assumes the signed views, producer formulas and
pivot ranges describe the original assignments. It proves agreement
at all requested slots for any accepted order of visits. It also gives
a lower bound on the work through the proposed collision. Choosing
the visit order, proving a solution exists and accounting for later
search remain separate obligations.

For `(x−h)²*y = y+z` either `x = h−1` or `x = h+1` can leave `y`
free. `Delta.screen_ok` requires a contradiction for every distinct
integral zero that has a legal rank. A repeated root costs one probe.
`probe_budget` threads the remaining allowance through both attempts.

A stored polynomial uses the physical pivot of its original owner,
even when only a subset of axes survives restriction. `produced_ok`
uses [QuadraticOrigin.raw_eval](QuadraticOrigin.lean) to transport
the producer formula to that pivot. For a large translation, `image_ok`
intersects the raw interval with one centered at its first legal rank
when the width and translated coefficients fit. Both enclosures cover
the same values. The original interval remains valid on its own.

With independent pivots the slopes may be `a*r+b` and `c*t+d`.
If the two offset intervals are disjoint, the slopes cannot agree on
a completion. Otherwise [FiberCross.lean](FiberCross.lean) checks
the equation `a*r+b = c*t+d`. Equal magnitudes give a translation
or reflection. For other nonzero coefficients, [Progression.lean](Progression.lean)
checks a signed Bézout identity `u*a+v*c = g`, both reduced strides
and an integral base pair. If `g` does not divide `d−b`, there is no
such pair. Width or work exhaustion leaves the question open.

From a checked base `(r₀,t₀)`, every solution has the form
`(r₀+(c/g)*T, t₀+(a/g)*T)`. In `2*x*y = 3*z*y`, for example,
a nonzero `y` requires `x = 3*T` and `z = 2*T`.
[RunIntersection.lean](RunIntersection.lean) pulls each physical run
back to an integer interval for `T`, skipping empty preimages. It
compares run heads in matching order, advancing at least one each
time. A shared parameter can recenter both progressions without
changing their image. `canonical_paid` counts the Euclidean steps.
`cross_budget` covers the subsequent sweep and symbolic probe.

[ProbePlane.lean](ProbePlane.lean) represents a wire by `A(T)*Y+B(T)`
with degree at most two in `T`. The missing input `Y` remains independent
of the common parameter. Under `x = 3*T` and `z = 2*T`, a guard
`2*x ≠ 3*z` is contradictory. `x ≠ Y` can still hold. Constant terms
can be compared only when all nonconstant terms agree.

The missing input can also use an origin `C` for interval arithmetic.
`recovered` bounds `|Y−C|` for the proposed center. A successful
certificate writes the interval back as `[C−radius, C+radius]`
and checks all original writers again. The choice of center does
not add a search coordinate or change any rank.

After recheck the complete vector of digits determines the full
witness. The narrowest axis wins, with the supplied address breaking
ties. These laws check proposals. They leave discovery of the proposal,
the heap address mapping and execution of Rust wakeups open. In
particular Rust may choose a temporary like `x*y` in `2*(x*y) = z+2`
while a source projection on `z` also includes odd values.

[LateRows.lean](LateRows.lean) supplies an executable fallback for
`--answer-support` when the existing projections decline. It tries
each original input against the factors mentioning only that input
and pins. The available finite runs seed a schedule of defining
equalities in either direction. For example, `2x(x+2) < 30` supplies
seven candidate values. Under `2x = 3y` only `(−3,−2)` and `(0,0)`
have integral quotients. A nonintegral quotient rules out one candidate.
A missing source field or failed arithmetic bound declines the census.

A guard outside the polynomial fragment can wait. In
`2x(x+2) < 30` and `x³ < 8`, the first condition supplies all seven
candidates. The second removes 2. A field already determined by the
other seeds needs no extra axis. Every recovered candidate evaluates
both operands of every source comparison, even after an earlier
comparison failed. If an intermediate magnitude reaches the
reconstruction limit, the entire attempt declines.

[LateWriters.lean](LateWriters.lean) compiles the schedule once per
set of seed addresses. `Program.run_ok` proves that a completed visit
recovers any original witness agreeing on those addresses.
`Program.run_paid` bounds the balance passed to the next visit.
When a coefficient depends on an earlier digit, the schedule
substitutes known reads into the chosen side of the equation.
For example, `z = 5(xy − x) + x` supplies `y` after `x` and `z` are
known. Each inversion requires a proved nonzero coefficient.
At `x = 0` the right side becomes the constant zero. A different
`z` rules out that choice immediately. When `z = 0`, the checker
can still refute the choice with a source guard such as `x³ ≠ 0`
whose operands are already known.

A source equality can read the same unknown on both sides. For
`xy = y + z` the remaining equation is `(x−1)y = z`. The schedule
charges one writer for that source occurrence. It lowers each operand
using [the checked polynomial reader](PolynomialRow.lean) before
subtracting the coefficients. The quadratic terms must cancel. Every
intermediate coefficient and every original operand evaluated on a
completed row must fit, including terms that later cancel.

A compatible constant leaves the field undetermined. Another source
equality with known inputs may supply it. For example, if `xy = z`
and `(x+1)y = z+2`, the first equation is silent at `x = z = 0`,
while the second forces `y = 2`. Each additional writer consumes one
cell from the balance shared by all candidates. If the field has a
deferred finite axis, the checker may instead retry the whole table
using that axis and only the unspent balance. It keeps the first
complete result. An ambiguous branch without a paid recovery declines
the attempt. Neither an unsupported operation nor arithmetic overflow
permits another attempt.

`completeRows_ok` accepts any covering axes and proves that the resulting
full rows give exactly the source witnesses. Every recovered tuple
passes the original statement before grouping by its public key.
Each discovery pass over the source and each candidate include hidden
fields. The discovery estimate (one setup per argument) and the
full-width candidate box must each fit 65,536 cells. An empty certified
axis needs no enumeration.

The seed positions retain their original addresses. `Program.seed`
proves that reconstruction leaves them unchanged. Reading these
positions from every accepted row yields an ordered subsequence of
the completed box, including after a retry (`rows_order`). Each full
witness occurs once. `private_inputs` proves that collecting the
groups in public key order permutes those original rows and that
within a group the hidden input suffixes are distinct. For example,
`(int_mul 0 (of_nat (2-T)))` contributes one displayed zero with
three possible private inputs, 0, 1 and 2.

### Filtering a uniform permutation

Take a list of `n` distinct candidate keys. A fixed predicate accepts
`m` of them. Draw a uniform permutation of all candidates and skip
each rejected key. [AnswerOrder.lean](AnswerOrder.lean) counts how many
of the `n!` permutations start the accepted stream with a given prefix.
The count is zero unless the prefix can be completed to a permutation
of the accepted keys. If `r` of those keys remain, the count is
`n! × r! / m!`. Thus every complete accepted order has the same count,
including the single empty order when `m = 0`. After a feasible prefix,
each remaining key has conditional probability `1/r` for `r > 0`.

For [bounded scalar answers](#enumerating-bounded-scalar-answers),
`AnswerSupport.coverage` proves that the source-derived candidate rows are
distinct and cover every satisfying tuple. `AnswerOrder.source` projects
these candidates to a set of keys and applies the counting law with
an executable membership test. A key passes if some candidate with that
key satisfies the whole statement. A key with ten witnesses therefore
receives the same probability as one with a single witness. This reference
test can scan every row. The count assumes a uniform permutation and
says nothing about the distribution of pseudorandom seeds. Timeouts
remain unresolved.

When the observation selects original coordinates, `AnswerSupport.visible`
can construct candidate keys directly. A bit for each argument says
whether to keep it. Only classes with a visible member participate in the
candidate product. A visible reflection determines its hidden representative
through the inverse view. Membership searches the remaining classes until
one complete assignment passes every constraint and projects back to the
requested key. An optional predicate can require an additional property
of the complete row, such as [fitting one width](#checking-a-signed-relation).
`same_ranks` shows that changing this predicate preserves every candidate
rank. The same cell budget covers both products together.

For example, if `x + y = 3`, `h < x`, `x < 4` and `h < 3` on naturals, the
mask selecting only `y` gives four candidates. Three keys survive. Their
respective witness counts of three, two and one give each key the same
one-third chance of being first under a uniform permutation.
`AnswerSupport.visible_exact` proves the projected support.
`AnswerOrder.visible_next` gives the equal next-key count, its unique
candidate rank and a checked original tuple.

For direct arguments, `Projection.key?` reads a rank below `size`
by mixed-radix division.
The first visible class supplies the low digit. `rank_unique` and
`rank_exact` prove that distinct ranks read distinct candidates and the
accepted ones give exactly the projected answers. The counting theorem
uses a list of all candidate keys. Reading one rank and searching for its
witness requires neither that list nor the product of private assignments.
With no visible classes the sole candidate is the empty tuple. It passes
only when the original statement has a solution.

Computed queries group all the satisfying integer rows by displayed tuple.
`preimages_exact` shows that each group contains every completion once.
The sorted keys supply the ranks in lexicographic integer order, independent
of hash-table order, multiplicity and the later width test. These ranks
can differ from the mixed-radix ranks. `Valid.perm` proves the accepted
key lists are permutations of each other whenever both procedures succeed.

[AnswerShuffle.lean](AnswerShuffle.lean) starts with either set of ranks
and follows the [experimental Rust sampler](../src/solver/ambient.rs).
A missing map entry means that slot still holds its original rank.
Choosing a slot removes its current rank, moves the last rank into that
slot if needed and shortens the array. `remove_perm` proves this step
loses exactly the reported rank. For four slots, choosing slot 1 twice
returns ranks 1 and 3.

Assume an independent uniform choice at each remaining width. The
`n!` full sequences of slot choices then have equal weight. `all_orders`
shows that each candidate order occurs exactly once. `exhaustive` proves
each valid sequence returns every supported key exactly once, and
`next` gives the equal next-key count. Only the counting argument needs
to consider all sequences.

An unresolved check retains the selected rank, its key and the unused
choices. A conclusive rejection moves on, and an accepted key retains
a full checked witness. `suspension` shows that resolving the pending
check and finishing with the exact test produces the uninterrupted
trace when all earlier replies agree with the test. If the replies agree
only on acceptance, `same_keys` gives the same projected order even when
the private witnesses differ. A truncated or out-of-range choice sequence
is invalid.

[AnswerProbe.lean](AnswerProbe.lean) checks private assignments by
mixed-radix rank. Each inspection recovers every original coordinate,
including hidden members of visible affine classes. `private_exact`
characterizes the successful inspections for each key.
`computed_probe` identifies the permitted rows with the corresponding
preimages of a computed query when both constructions succeed.
The private bounds use the instantiated expressions in `analysis`.
For example, a product of zero and sum of three admit the two input
pairs (0,3) and (3,0). Either may be required independently while the
displayed key stays (0,3).

`advance_add` proves that resuming at a saved private offset agrees
with giving the probe both allowances at once. A rejected assignment
leaves later private ranks available. Only exhaustion licenses a negative
reply. `negative_iff` requires enough fuel to reach the end of the
private range. `first_empty` characterizes an empty draw over a full
transcript with sufficient fuel. `permuted_keys` allows a different
permutation of private ranks for each public key. This can change the
chosen witness and the number of inspections while preserving the
visible draw order after resumption.
`first_prefix` proves that a successful prefix fixes the first key
of every valid completion of the slot transcript and supplies a checked
witness. For a parsed computed query, `application_first` also recovers
the original inputs and proves the selected row realizes that query.

[GroupedProbe.lean](GroupedProbe.lean) uses the same table for public
ranking and the private cursor of each key. A cursor holds just that
key’s original rows, before any extra acceptance test. Its width can
differ from its neighbors. An absent key costs no inspections and
`group_total` sums all widths to the original row count. The affine
producer continues to use a constant width.

For example, the private input `T` in `(T−1)²` can be constrained to
0, 1 and 2. The public value 0 then has one completion and 1 has two.
If only `T = 2` is permitted, the second key needs two inspections
in ascending order and one in reverse. `ordered_hit` locates the first
successful position. `first_add` preserves the held key and unused
slot choices across a pause. `late_retry` recovers the original inputs,
and `late_order` gives the same distinct public keys after resumption.
These allowances apply per key.

[DrawCursor.lean](DrawCursor.lean) models one global allowance per
call to [`Draws::next`](../src/solver/ambient.rs). It reserves a rank
only when work is available. Each inspection charges one row. A public
mismatch skips the branch, a guard failure advances the private cursor,
and a checked hit finishes the call. An empty deck with no pending
cursor finishes even if the last inspection spent the final unit.

`next_add` proves that splitting the allowance across pauses preserves
the exact trace, saved cursor, deck and unused slot choices. After a
checker error, `retry` proves that any positive allowance with unchanged
replies revisits the same row without a new choice.
The remaining budget sums the private widths of live ranks and the
unread suffix of the held rank. Only reachable ranks need positive
widths. Given a valid slot transcript, `outcome` bounds a fresh call
by the sum of all the original widths. By then the call has found an
answer, exhausted the deck or reported a checker error. For a fixed
branch layout, `Plan.total_fixed` recovers the product of the public
rank count and the sum of the branch widths.

The exact `balance` law separates inspections from skipped rows.
A branch mismatch skips its remaining suffix. A hit skips all work
left at that rank. A checker fault consumes one inspection while
leaving the row live. Across any sequence of calls with changing
checker faults, [the grouped history theorem](GroupedDraw.lean)
therefore gives

    remaining positions + inspections + skipped rows = original rows + faults

The [comparison](CursorCases.lean) uses decisions from Rust's actual
row evaluator. It checks calls with multiple inspections against runs
sliced one row at a time, including overlapping clauses and a failed
LF check after a branch change. This isolates the cursor. The branch
planner, validity of the replies and bit generation remain separate
obligations.

[DrawSemantics.lean](DrawSemantics.lean) gives the cursor a precise
contract. Supported keys must have a witness at some private position.
A hit establishes one there, a miss rules out that row, and a public
mismatch rules out the rest of the branch. A checker error carries no
such information. Given these conditions, `advance_future` proves that
a pause or error preserves the remaining public sequence, a hit removes
exactly its head and exhaustion leaves no answers.

```sh
(cd formal && lake --wfail build DrawSemantics)
cargo test --locked --release --features bench -p no --bin no solver::ambient::cursor_steps -- --exact --ignored
```

[GroupedDraw.lean](GroupedDraw.lean) applies the global cursor to a
parsed ordinary or late table. Every rank has exactly the width of
its own group, before the acceptance test. The initial budget equals
the number of original rows. For sums 0, 1 and 2 from two natural
inputs it is six inspections, with respective widths 1, 2 and 3.
Private reordering preserves the sampled public order and recovers
each hit at its original input coordinates. A checker fault retains
the pending position. Clearing it rechecks that exact row, without
spending another public choice.

#### Weighted paths and public draws

[Exposure.lean](Exposure.lean) checks completed intervals in a common
dyadic grid. Endpoints must partition the whole grid after sorting.
A second delivery of an interval cannot fill a hole of the same size.
A checked failure occupies its own interval. Pending work contributes
no completed interval. The checker uses endpoints only. The grid of
individual cells is a counting specification.

[DyadicExposure.lean](DyadicExposure.lean) accepts each endpoint at
its own precision. The upper endpoint 1 uses the range coder's sentinel.
The longest endpoint supplies a common scale. Finer precision multiplies
all cell counts by one power of two and preserves the table and every
private cursor. A proper prefix of a complete traversal cannot release
an answer, even if it already contains every successful proof.

[RangeBound.lean](RangeBound.lean) follows the emitted prefix, deferred
complement bits, upper carry and removal of trailing zeros in
[`Range::bound`](../src/range.rs). Its `mass` theorem identifies the
displayed interval width at any sufficient precision with the local
width divided by `2^(32 + emitted + deferred)`. The premise is a
nonempty 32-bit local interval and the already emitted bits.

[RangeWindow.lean](RangeWindow.lean) derives that prefix from the
window of possible completions of the consumed address. Each
renormalization doubles both local intervals. A half shift emits all
the bits it has justified. A middle shift defers the complements.
`normalized` proves that at most 32 shifts suffice. `preserved`
checks both endpoints at a common precision.

[RangeSelect.lean](RangeSelect.lean) covers uniform cuts and rounded
weighted cuts with one reserved slot per remaining child. Binary
search selects a branch exactly when it contains the entire known
window. If the input ends earlier the decoder retains the unresolved
window. `append` proves that additional input resumes there, or extends
the unconsumed suffix of an already resolved choice.

[RangeReplay.lean](RangeReplay.lean) checks a sequence of fanouts,
weight vectors and claimed ordinals against one address. Over-wide,
pending and inconsistent requests cannot supply a terminal observation.
`interval` places the consumed prefix inside the resulting callback
interval. `published` combines the checked callbacks, persistent
frontier, mass test and independent check of the original rows.

[RangeRefinement.lean](RangeRefinement.lean) follows two requests on
the same finite decoder. When synthesis infers an implicit argument
from checked operand spines, it applies the weight to the head once.
The spines split that rounded interval into disjoint shares differing
by at most one local cell. `Cursor.Valid.refined` accounts for changes
in precision between requests. A singleton consumes no bits. These
widths measure branch choices, including branches that later fail.

[RangePreference.lean](RangePreference.lean) follows an ordinary walk
when the supplied address ends inside a choice. The decoder keeps the
whole intersection with the hinted child, falling back to the first
overlapping child. Even when this intersection has no single binary
prefix, `completion` gives every retained slot a replay address extending
the supplied bits. `siblings` proves that witnesses for distinct children
cannot extend one another.

[RangeAddress.lean](RangeAddress.lean) gives every finite sequence
of valid requests with in-range ordinals an exact replay address
of at most 32 times the number of requests plus 32 bits. It covers
weighted menus and singletons and leaves every appended suffix
untouched. The construction starts from the root. An already supplied
prefix can rule out some later requests.

[LiteralAddress.lean](LiteralAddress.lean) represents rank `r` by
the low bits of `r+1` first, each preceded by a continuation bit.
A final zero supplies the implicit high one. This costs exactly
`2 * log₂(r+1) + 1` binary decisions with the logarithm rounded down.
A leading sign distinguishes the two zero spellings for integers.
`between` allows arbitrary valid menus before and after the code.
[LiteralGaps.lean](LiteralGaps.lean) proves that skipping a sorted
list of closed magnitude intervals makes ranks correspond exactly
to the remaining magnitudes, even with tied and overlapping intervals.
These results model decision ticks and assume the cuts are supplied.
They leave host arithmetic costs and scheduling to the enclosing walk.

[RangeEmission.lean](RangeEmission.lean) models the writes in
[`Range::prefer`](../src/range.rs). A half shift appends only the
missing part of a bit and its deferred complements. The buffer can
still be too short to force the branch. `Stored.display` proves that
every exact replay extending the supplied key through those choices
agrees with the stored bounds. [RangeFrontier.lean](RangeFrontier.lean)
uses these bounds in the frontier removal model. At sufficient depth,
`selected_removed` deletes the selected replay addresses and
`pending_survives` preserves the visit count of every address replaying
another live child, even after further preferred choices.

[PathMass.lean](PathMass.lean) models the carry in
[`Mass::add`](../src/decoder/answers.rs) using a 64-bit word.
Each addition starts at its own depth. A shallower charge leaves the
stored finer digits intact. The model proves exact addition on success
and gives the arithmetic condition for overflow. An error aborts the
walk, with no claim that the scratch table rolls back.

[CallbackMass.lean](CallbackMass.lean) uses this loop to add each
terminal width to the total or to a selected class, including failure.
For disjoint callbacks inside the unit interval, `covered` proves that
`is_one` succeeds exactly when the endpoints cover the interval.
A missing address prevents success even if no continuation is known.
Without disjointness, two copies of the same half pass the numerical
test. The callback law assumes storage and depth fit on the host.

[FrontierCut.lean](FrontierCut.lean) proves the prefix cuts in
[`Frontier::remove`](../src/frontier.rs) on a list of live binary keys.
The last key at or below an endpoint is the only possible ancestor
in a prefix-free set. Splitting at each endpoint and deleting the
intervening keys removes exactly that interval. The proof compares
ASCII key order with the arithmetic endpoints at any sufficient depth.

[FrontierRelease.lean](FrontierRelease.lean) separates the active
round from the persistent frontier. A watchdog can park an interval
and empty the active round. Retrying restores the persistent keys.
In the range traversal of [`decoder::walk`](../src/decoder.rs), only
terminal callbacks remove persistent keys and add mass.
`release_iff` proves that persistent exhaustion and `is_one` together
are equivalent to exact coverage. Exhaustion checks the union, and
the sum counts every occurrence, so the combined result needs no
disjointness premise. `table_iff` retains the independent check of
original rows. This law treats keys up to permutation. The storage
proof below tracks each specific slot.

[RetrySchedule.lean](RetrySchedule.lean) gives a sufficient step bound
for the [all-path scheduler](../src/decoder.rs). Fix a finite partition
of the decoder interval into `N` terminal paths, counting failures and
repeated answers separately. At a common endpoint depth `D`, `resolved`
shows that every continuation of a `D`-bit prefix stays in the same
terminal region. Use the actual rounded cuts for mixed radices. A
shorter bit limit may strand a cell that crosses a boundary.

Each funded probe must reach a live path and either commit it or park
an interval containing that whole path. `cut` checks every cell, and
`decreases` counts paths with any active cell. Each round therefore
takes at most `N` probes, even when a parked interval covers several
descendants. `retained` recovers every unpaid cell at restart. Selection
order and the relative widths of the paths do not affect the bound.

Choose `C` to bound the global charge of each probe, including the
deterministic prefix and the one-step minimum. For a timed-out probe
both the actual work and the logical effort must be strictly below
`C`. A checkpoint counts skipped effort against the slice while only
executed steps consume global fuel. `raised` shows that the last timeout
cannot lower the pending retry, even when growth within the round has
reached its ceiling. Restarts double the expired slice, saturating at
the largest host step count.

If `FIRST * 2^k ≥ C` and the caller can supply at least
`(k+1) * N * C` representable steps, `progress` bounds the walk by
`k` restarts and `(k+1) * N` probes. At a normal stop `saturation`
recovers the original paths up to permutation and the mass of every
selected outcome. `released` links this to the callback check. The
result assumes adequate address precision and successful live draws.
It excludes separate resource limits, unresolved censuses and
first-success exits. Completeness of LF discovery and enumeration of
all possible proofs do not follow.

[RangeTraversal.lean](RangeTraversal.lean) connects a retained active
key to this schedule. For an ordinary terminal, `ordinary` constructs
a live grid cell from the stored interval. `forced` covers a terminal
reached before consuming the entire key. Both give a strict decrease
in active and persistent path counts and leave every other terminal's
cells unchanged. At a funded stop, `all_failed` rules out a missed
success and `distinct_witnesses` recovers different intervals even
when the answers print identically.

The bridge assumes a genuine terminal in the closed partition, a
common depth at least as large as the terminal window depth and the
retained key length, and the charge and funding premises above. It
does not establish that each [decoder probe](../src/decoder.rs)
returns in time or that the [Rust frontier](../src/frontier.rs)
implements the model. Watchdog yields still require a whole-path park
and the retry bounds. A cutoff cannot establish exhaustion.

[RangeContinuation.lean](RangeContinuation.lean) compares a provisional
receipt with the receipt after later requests. A genuine split shrinks
the interval. A forced request consumes no bit but a later check can
still change success to failure. `pending` constructs a longer replay
from an unfinished choice independently of the terminal partition.
Given a genuine downstream receipt, `premature` rules out committing
the earlier interval when either its bounds or its verdict changed.
An expired slice may park it, and `interrupted` restores the unpaid
cells on retry. At a funded stop, `filtered` preserves all occurrences
accepted by a total check on completed paths. An unresolved check
cannot supply a conclusive rejection.

[RangeWitness.lean](RangeWitness.lean) needs one finite checked replay.
Other branches may time out in every round. For the
[ordinary scheduler](../src/decoder.rs), assume the round starts at
`FIRST`, each grant reaches at least the round quantum, and retry
takes the largest saturated double of the timed-out grants. Choose
`k` with `FIRST * 2^k` at least the witness cost. Only the first
`k+1` rounds need common bounds on endpoint precision `D` and probe
charge `B`. Each active attempt removes a live grid cell for that
round. At most one bonus can follow before another active attempt.
Thus `2 * (k+1) * 2^D * B` is a sufficient mathematical budget. It
can exceed a host word. The proof never constructs this grid in Rust.

`Responsive` requires each funded probe to return a legal reply.
For a probe overlapping the witness, a terminal must agree with it
and a timeout must genuinely fall short of its cost. These premises
require metering even on divergent paths and finite precision for
the bounded probes. They exclude unbounded work before a watchdog,
unsupported fanout and external cutoffs. `first_answer` allows an
earlier checked success. `targeted` needs a selector distinguishing
the requested witness.

[RangeHeight.lean](RangeHeight.lean) extends this one-witness result
to ordinary first-answer search with no explicit depth. The tree stays
fixed at maximum height `M`. After a genuine fork, an ordinary attempt
can yield above the current height. Such a yield sets a flag to double
the height at the next restart, capped at `M`. A work timeout instead
offers a doubled work grant, capped at the host limit. If a round loses
the witness from its active frontier, the saved retry advances at least
one allowance. A bonus can use a smaller grant and cannot postpone that
advance.

Choose `w` with `FIRST * 2^w` covering the witness cost and `h` with
`initialHeight * 2^h ≥ M`. Under the same precision and charge bounds,
`first_answer` gives a checked first success within `w+h` restarts if
`2 * (w+h+1) * 2^D * B` steps are available. For `ordinary_first`, six
height doublings suffice from 5 to 256. This mathematical budget may
exceed a host word. `accounting` bounds the debit of `n` probes between
`n` and `n*B`, including bonuses and replay before a fork.

The result assumes responsive, metered probes with accurate fork,
height and interval reports. An ordinary work timeout overlapping the
witness must satisfy the strict expiry bound. Bonus spacing suffices
without modeling the debt counter. `retained` and `refusal` preserve
the witness in the persistent frontier through legal prefixes even
without funding. A cutoff or refusal cannot certify absence. The proof
does not verify Rust execution, predict runtime or establish that LF
search can construct a particular witness.

[RangeReceipts.lean](RangeReceipts.lean) derives terminal agreement
for a deterministic client. At each state the client either stops with
a verdict or fixes the next fanout, weights and successor for each
ordinal. The two probes can read different addresses and prefer
different siblings. `Trace.preferred` uses the replay extension of
an ordinary emitted buffer, even when that buffer alone is too short
to determine the path.

If a terminal and a parked receipt share a cell, `Trace.nested` proves
that the parked requests form a prefix of the terminal requests.
Every cell of the terminal lies inside the park. A forced step can
preserve the entire interval while a later check rejects the tentative
answer. Two overlapping terminals must agree on the requests and
the verdict. `height_terminal` uses this to discharge the agreement
condition above. The client must still justify its traces, including
a stable menu and weights after each common history. In particular,
a resource yield must leave the continuation open.

[RangeLiteral.lean](RangeLiteral.lean) handles a literal pause in
ordinary first-answer search. The round quantum `Q` sets a quota
of `Q / FIRST` continuation markers across the entire probe. A magnitude
of rank `r` uses `⌊log₂(r+1)⌋` such markers. Repeated ranks in separate
slots count each time. Sign and payload choices consume no quota.
The client must mark the continuation menus consistently from the
request history.

If the next marker selects continuation with no quota left,
`height_literal` uses the paid receipt through that choice and
`Trace.nested` to justify a pause before the payload bit. The persistent
frontier keeps that interval. The retry offers twice the round quantum
with host saturation and preserves any larger pending retry. It adds
no height increase. The actual debit still comes from the probe meter.

For a witness requiring work `W` and `N` continuations, use
`max(W, FIRST * N)` as the sufficient quantum in `RangeHeight`. It must
fit the host limit, the per-probe bound `B` and `FIRST * 2^w`. The same
precision, responsiveness and funding premises give the same `w+h`
restart bound. This covers uncapped ordinary first answers only.
A separate cap for `--all` can leave live continuations unresolved.

Exact-once reporting also needs a live persistent hit.
[RangeParked.lean](RangeParked.lean) proves that padding the larger
of the supplied key and the parked lower endpoint with zeros stays
inside both. `Protected.finish` applies the prefix result to preserve
that cylinder through intervening active terminals. A yielding bonus
can save a new key even if it stops sooner. `Protected.resave` keeps
the original hidden interval and shows that the new key extends the
old one. `Protected.bonus_live` transfers a replay hit through that
key to the persistent frontier.

The ordered query solver has a separate [trail](../src/solver/trail.rs)
and [queue](../src/solver/fair.rs). [QueryFork.lean](QueryFork.lean)
proves that reversing writes to a copied heap prefix gives exactly the
visible state of a full restore. Repeated writes and nested marks keep
their original IDs. `park` compares serial restoration of the deeper
stack with queuing the oldest untried suffix and the current job.
For any fixed finite continuation on the restored view, saved payload
and original child ordinal, the two lists of occurrences are permutations.
This also holds after a downstream check. `accounting` checks heap and
suspension totals after the next FIFO pop.

The law requires valid saved lengths, in-bounds edits at each restore,
append-only auxiliary vectors and unchanged saved roots. An alignment
restores its complete snapshot. No live mark may span that replacement.
The comparison assumes fresh reader caches preserve the continuation
and switching occurs outside speculative trials. It does not prove
termination, a fixed answer order or equivalence of Rust storage.

[PickRoute.lean](PickRoute.lean) inverts [`Frontier::pick`](../src/frontier.rs)
from a physical level and slot. The first occupied level has one seat
per leaf plus one seat per pair of deeper proposals, rounding up.
Drawing an unpaired empty half retries from that first level on the
remaining tape. `pick_iff` identifies the exact successful prefix,
including repeated rejected proposals and rejected top-level codes.
An incomplete tape can stop inside either loop.

[PickTickets.lean](PickTickets.lean) counts equal-length bit strings.
Fix a prefix of rejected proposals and the number of rejected codes
in the final top-level selection. With fresh uniform bits, each live
leaf at depth `j` contributes `2^(D-j)` strings at any sufficient
depth `D`, times the same code multiplicity. This counts completions
of a shorter selection. Its unused bits stay on the tape.

[PickLayout.lean](PickLayout.lean) assumes the level rows contain
exactly the live keys at their physical depths. It recovers the
specific ordinal of each leaf, including after slot swaps.
`total` counts all accepted strings and `resumed` identifies their
live cells after a watchdog restart. The resulting root draw weights
leaves by live interval width. The later public draw assigns one slot
per distinct answer. The counting argument makes no freshness claim
for a random generator, retained prefix or mutated tape.

[FrontierSlots.lean](FrontierSlots.lean) proves the inverse between
each map entry and its position in an array of level rows. Insertion
grows the array through any missing depths. Deletion uses the same
[`SwapRemove.remove`](SwapRemove.lean) as the answer table, repairs
the displaced key’s slot and trims trailing empty rows.

[FrontierEdits.lean](FrontierEdits.lean) carries that inverse through a
complete range removal. It reads the predecessor from the ordered
keys, appends split siblings in descent order, then removes the
selected keys in the snapshot’s order.

[StoredWatch.lean](StoredWatch.lean) derives the picker’s level layout
directly from those arrays. Terminal updates, parking and retry use
the same stores as the coverage test. A parked interval can split
an active key without splitting its persistent ancestor. `chosen`
tracks that ancestor and the actual active slot. The results assume
representable sizes and sufficient storage for live keys and swaps.

[RetainedDraw.lean](RetainedDraw.lean) handles the local branch of
[`Frontier::draw`](../src/frontier.rs). A populated prefix uses
map order within each temporary row. If a live key strictly contains
the requested prefix, the draw returns that prefix without spending
a bit. An unavailable prefix falls back to the original root order.
`relative_row` and `ancestor_draw` check these cases, and `resumed`
identifies the available cells after a watchdog restart.

For a fixed supported prefix and fresh uniform bits, `conditional`
counts equal-length strings over just the live cells inside that
prefix. On a reused or mutated tape the deterministic selection and
suffix laws still apply. No probability claim about that tape follows.

Under a uniform choice among live cells, `live_mass` counts the tickets
for any selected outcome. Removing one terminal interval consumes its
entire width, even if another interval yields the same proof. Splitting
a path into two nonempty intervals with the same payload adds one
occurrence and preserves its mass.

[WeightedTable.lean](WeightedTable.lean) keeps a callback’s proof
payload and its complete row, including the private suffix.
`complete` independently compares the set of these rows with a computed
or late scalar census. Repeated proofs keep distinct positions. Distinct
proofs may also project to one original row. For example, the two sums
`X+Y` and `J+K` constrained to total four give 35 assignments. Their five
public keys have groups of 5, 8, 9, 8 and 5 occurrences. The comparison
table keeps every success for cursor replay. The Rust answer table
stores the counts, mass and optional first proof per public key.

[WeightedDraw.lean](WeightedDraw.lean) connects each terminal address
to one scheduled cursor and recovers the original witness after a
checker retry. A permutation of the observations preserves each
address and class mass. Reweighting can change the addresses and
masses. Either way, equal row support gives the same sorted public
deck and the same keys for every slot transcript. Under independent
uniform public slots, each remaining key has conditional probability
`1/k` when `k` remain. The first retained proof may change.

[FirstEvidence.lean](FirstEvidence.lean) distinguishes a class’s
sorted rank from its evidence slot in [`Table::insert`](../src/decoder/answers.rs).
The slot counts the distinct keys seen before the first successful
occurrence. Further arrivals can increase the class mass and proof
count while retaining that first payload.

[EvidenceDraw.lean](EvidenceDraw.lean) reads the sorted key from the
first bounded draw, then swaps out the proof at its arrival slot.
`publication` identifies the exact first interval, original private row
and untouched tape suffix. `packed` relates class ownership to the
packed-key comparator for typed readbacks of the same signature.
`rescheduled` proves that complete arrivals for a single query choose
the same public key with the same remaining tape. They may return
different proofs, even for coincident private coordinates.

For signed LF graphs, `GraphEvidence.draw` derives its rows directly
from the supplied proof text. [SignedGraph.coordinates](SignedGraph.lean)
checks the graph and tests the source statement on the displayed
arguments followed by the ordered private inputs. The natural link
uses the same check and additionally requires both parts to round-trip
through natural numbers. `GraphEvidence.read_ok` recovers the original
terminal sequence, including failures. A malformed success rejects
the whole sequence, even after the first proof of its key.

`draw_iff` requires a closed interval partition at the supplied depth
and equality of full row support with a successful source census.
`draw_ok` ties the selected graph to its original interval and proof
slot. These checks establish neither the origin of the bytes nor that
the supplied schedule, multiplicities or failures describe a particular
solver run. A timeout cannot count as terminal failure. The generic
payload theorems still take a caller-supplied row function.

[DrawOpening.lean](DrawOpening.lean) connects that saved graph to the
signed arithmetic opening. `graph_values` uses the exact displayed and
private coordinates from the selected text. `opening_iff` checks the
ordered plan and compact bytes against the source record for this
tuple. `opened` locates each private input in both the graph and the
source. Given a legal ordered statement, `issue_iff` requires the tuple
and intermediate computations to fit the chosen width.

A different complete partition can change the first proof while keeping
the public key and unused tape. The same bytes open either proof exactly
when their ordered private inputs agree. Width-filtered sampling is a
separate choice. If the selected proof does not fit but the key survives
filtering, `alternative_iff` requires a different private completion.

[RangeEvidence.lean](RangeEvidence.lean) starts one step earlier.
`drawRange` takes terminal addresses, ordered fanouts, weights and
ordinals, and a graph or completed failure at each position. Replaying
the requests derives both endpoints. A fold from the root commits each
terminal to the stored frontier. `complete_range` combines persistent
exhaustion and exact callback mass with the independent row census.
`draw_eq` recovers the same graph draw on the derived partition.

`ordered` preserves every arrival position, including failures.
`selected_trace` connects the selected occurrence to its address,
consumed and unused private bits, original tuple, proof slot, sorted
key rank and unused public tape. `opened_trace` checks the signed
opening of that proof. The addresses, requests, outcomes and arrival
order are supplied. This proof does not establish that a particular
solver or scheduling policy produced them. A pending choice request
fails replay. The producer is responsible for labeling only completed
failures as such and for omitting unresolved or suspended attempts.

[EvidenceOrder.lean](EvidenceOrder.lean) follows the whole permutation.
Removing a live key can move the last key into its position. Its
original sorted rank and the slot of its first proof stay fixed.
`Evidence.available` shows that attaching those proofs needs no more
bits than drawing the key order. `published_order` checks the range
callbacks and proves that the live choices and unchanged suffix come
from one public tape. Every key and every original proof slot occurs
once. Each graph retains the first successful callback for its key,
including the displayed values and ordered private inputs.

`isolated` constructs a separate single-rank packet to check any one
delivery independently. That packet plays no part in the permutation.
`opening` ties a successful signed opening to the same original tuple.
Width fitness remains a separate check.

The [Rust comparison](../src/decoder/range_law.rs) records successful
ordinals and the actual weight vectors at `Decoder::select`, including
checkpoint replay. Only a terminal frontier removal delivers a request
list. A watchdog retry starts with its own decoder. The observer
discards an unsuccessful walk before collecting another one.

[RangeEvidenceCases.lean](RangeEvidenceCases.lean) checks each delivered
address, both bounds and the exact mass in arrival order. It compares
the public rank, saved slot, graph, signed opening claim and remaining
tape with Rust. The shifted square runs with and without checkpoints,
using uniform, all-one and unequal weights. Exchanging two arrivals for
the same key preserves the rank but changes the first graph. A shifted
ordinal or a changed unused public bit must fail the comparison.

For `%query all`, Rust emits only public names. The bench observer
records the live choices and looks up each emitted name in the original
class table. It takes the saved claim at the fixed slot, compiles its
graph and replays it against the corresponding single query. Lean
checks every such graph and signed opening against the permutation.
The ranked scan may use another private completion. The comparison
requires the same public order and also the same graph when a private
field has a unique value. A single certificate still cannot establish
exhaustive enumeration.

```sh
(cd formal && lake --wfail build EvidenceOrder)
cargo test --locked --release --features bench -p no --bin no decoder::range_law::compare -- --exact --ignored
```

The [signed opening suite](../tests/signed_opening.py) runs the
[graph test](EvidenceDrawCases.lean). To run it alone after building the
modules and checker, use
`lake env lean --run EvidenceDrawCases.lean ../target/debug/no-check`
from this directory. The CLI compiles claims for `X = -1, 0, 1` to LF
graphs. The test supplies a legal partition in both arrival orders.
Inputs `-1` and `1` both give key `-1` for `X² - 2`. Substituting one
legal proof for the other can lose private support while preserving
both public keys.

The shifted square `(X−126)²` gives key 4 at both 124 and 128. The
test replays three binary choices for each of seven proofs and a
terminal failure. It rejects a shifted ordinal, a missing interval,
overlap, and loss of a private completion behind a repeated key. At 16
bits each graph opens its own bytes. At 8 bits only 124 fits. When
128 arrives first, the draw retains its graph and the opening fails,
even though the filtered deck can supply 124 for the same key.

#### Ranking independent scalar fields

[Rectangle.lean](Rectangle.lean) handles independent original fields,
each restricted by comparisons with literals. `compile_ok` derives
the exact set of satisfying tuples from these comparisons and the
nonnegativity of natural fields. Signed intervals can have repeated
exclusions and either endpoint can be negative.

The last field supplies the low digit. `select_eq` proves that reading
one rank by division and remainder agrees with indexing the full list
in lexicographic integer order. The executable operation uses the run
widths and never constructs that list. For example, hiding a final
coordinate with 10²⁷ possible values leaves the ranks of a four-by-four
public product unchanged.

For a nonempty hidden suffix, `source_witness` completes any public
rank with the first private tuple. `census_rank` compares each rank
with the sorted existing visible census whenever both plans fit.
`no_completion` covers an empty private product.

For a public spine containing pins and repeated coordinates, `display_lt`
proves that first occurrences determine the entire tuple order.
`original_rank` reconstructs the complete key at each numerical rank
after the domains have been combined on representatives.
`original_census` compares the two executable visibility masks on the
same decoded query. Expanding the compact sorted census gives the full
sorted census even when some earlier occurrences are hidden or the
constraints couple different coordinates. These proofs leave Rust
dispatch, LF elaboration and extraction of the source guards open.

#### Ranking interleaved affine classes

[RankTransport.lean](RankTransport.lean) separates the count from the
order. An invertible change of labels on two duplicate-free finite
supports preserves the count. The reference table `positions xs f ys`
sends each original rank in `xs` to the position of its new label in
`ys`. This is a permutation. `compose` follows the forward maps in
order. `inverse` recovers the original rank using the inverse action,
so undoing two changes visits the intermediate ranks in reverse order.
Strictly increasing and decreasing maps need only the original rank
or its reversal. The proof assumes no uniform spacing of values.

[AffinePivots.lean](AffinePivots.lean) starts from affine equations,
per-slot domains and a saturated public spine. Each class needs a public
pivot and a bounded root window. The first unpinned slot of a class
determines its place and direction in the mixed-radix order.
`orientation` proves that reversing a reflected digit on the root runs
gives the same result as selecting the public integer in ascending order,
even across gaps. `rank_iff` checks every repeated slot and literal when
recovering a rank. `canonical` gives the same rank as the sorted set of
all satisfying public keys. `witness` recovers the requested original
slots, including private inputs, from that key. These laws assume the
equations and domains supplied to [projection](AffineProjection.lean).

[ComputedPivots.lean](ComputedPivots.lean) derives those inputs from a
parsed signed application when every comparison reduces to a checked
constant, a one-variable bound or exclusion, or an equality of two
signed occurrences plus an offset. Unsupported comparisons decline the
plan. `recover_iff` proves that a key recovers exactly the complete
`Application.Realizes` record, with the original displayed fields and
private inputs in order. This includes widening, repeated origins and
pins. `independent` checks that each source comparison reads free slots
from a single class for the replay-cost calculation. These proofs leave
Rust dispatch and LF elaboration separate.

#### Ranking independent polynomial components

[QuadraticProduct.lean](QuadraticProduct.lean) starts from the original
signed source incidence graph. Each arithmetic test belongs to the
owner of all its free inputs, including hidden aliases. Fixed literals
retain their values without connecting owners. A constant-only test
still goes to one part. For local compilation, `freeze_ok` proves that
zeroing the free slots outside this part preserves every satisfying
assignment on the part itself. Every full row must still satisfy the
original query.

The first unpinned displayed field in each component is its coordinate.
The checker requires that field to be the identity polynomial and
every component to have a public pivot. It varies one coordinate at a
time against a common reference row and checks those full rows on the
supplied integer spans. The source generator derives the fields and
spans by [polynomial compilation](PolynomialSupport.lean) on each
part, proving coverage in addition to validity. A leading square with
an undetermined private sign cannot pass this procedure.

Each field keeps its original pin or the polynomial at its owner.
The checks share these fields and their values at rank zero across
all axes. For output the same layout stores the digit position of
each owner. `gather_eq` proves that reading preselected pivot positions
gives the original digits even for short or long proposals.
`projection_eq` recovers the original selection and inverse functions.

[QuadraticOrder.lean](QuadraticOrder.lean) uses the pivots in display
order. For example, with fields `x, 100 − x², y, 100 − y²`, the second
field need not distinguish `x` from `−x`. Equal first fields already
fix its value. A rank reconstructs all original coordinates from the
two digits, and the inverse compares the entire displayed tuple.
`supported` describes a supplied image. `full` covers all source
answers after successful generation. These results concern the
decoded signed fragment. They do not establish that the Rust producer
queue finds every polynomial accepted by this compiler.

[PrivateComponent.lean](PrivateComponent.lean) checks a separate
scalar component after the public pivots have been chosen. It freezes
unrelated slots and compiles the original equations, bounds and
exclusions at the private pivot. An empty local support rules out any
full row. Two or more survivors give distinct local assignments.

With one survivor, `fixed` identifies the private values at every
original occurrence and preserves any list of charges on those slots.
`same_rank` proves that appending this component leaves all public
indices and the total width unchanged. The component assignment comes
from the decoded scalar query. Parsing the corresponding named LF
constructor and ordering its argument spine are checked in the
[Rust comparison](../tests/bench/answer_trace.rs).

#### Ranking one correlated group

[AffineSampler.lean](AffineSampler.lean) takes alternative scalar queries,
each with a mask selecting the same public fields in order. The selected
columns must share one affine representative in each alternative, or
all be fixed. The first selected coordinate is the anchor. A nonconstant
branch determines the sign of each other field relative to the anchor.
The compiler rejects conflicting signs or missing endpoints.

For example, two clauses can give `y = x + 1` on `−2 ≤ x ≤ 3` and
`0 ≤ x ≤ 5`. Their common offset is one. The [ranked runs](RankedRuns.lean)
combine those overlapping intervals into eight anchor values. A third
clause giving `y = x − 1` on `0 ≤ x ≤ 2` contributes three more ranks.
An additional proof of `(0,1)` contributes no new rank.

[RunDifference.lean](RunDifference.lean) subtracts one union of integer
intervals from another. Both input lists are normalized once. Each
step consumes a run or a blocker and may emit the surviving part of
a split run. Repeated exclusions count once. `difference_select` proves
that selecting a surviving rank agrees with filtering the sorted union,
without enumerating integers in either interval. Independent fields
and [single affine classes](#one-affine-class-in-source-order) use this
same operation with singleton blockers. A tail-recursive sum computes
the width even when many holes leave a long list of surviving runs.

[FreeShift.lean](FreeShift.lean) takes a list of distinct vertices
with each strict edge pointing to a later position. Assigning position
`i` the value `s + i` satisfies every strict edge and separates every
pair of distinct vertices. A forbidden literal `h` at that position
rules out only `s = h − i`. With `H` literal exclusions, `translate`
therefore finds a legal shift among `H + 1` consecutive integers from
any signed start. The executable selector uses ranked runs.

For bounded vertices, `anchored_iff` covers common shifts in the
intersection of the bounds translated by each negative position.
Some solutions need gaps, for example two vertices fixed at 0 and 2.
If the nonempty bounds have been propagated along each strict edge
and their endpoints avoid the holes, `fallback` proves that clamping
a clear progression preserves strict edges and literal exclusions.
Clamping can make unrelated vertices equal. These lemmas assume the
supplied order and bounds. They do not verify the [Rust proposal
pass](../src/solver/offer/links.rs) or replace the LF checks.

[RunOmission.lean](RunOmission.lean) removes positions supplied in
strictly increasing order. Each position refers to the original
support. Deleting ranks 0 and 2 from `[3, 4, 9, 10]` leaves `[4, 10]`.
The scan advances through the spans and omitted ranks once and
rejects repeated or out-of-range positions. `omitRanks_rank` and
`omitRanks_select` recover each survivor at its old rank minus the
number of earlier omissions. The input span count plus the omission
count bounds output storage and gives the upfront step charge.

[AffineCover.lean](AffineCover.lean) orders offset vectors lexicographically
and the signed anchors within each vector in increasing order. Splitting
a compressed interval at gap boundaries preserves every original value.
`Plan.rank_iff` proves that lookup and selection are inverses.
`origin_iff` recovers the original representative in every contributing
branch. The executable selector visits runs without expanding the
integers between endpoints. Its controls include an interval of
`2^241 + 1` points and two singleton runs separated by more than `2^270`.

`Sampler.projected` derives coverage, distinctness and the shuffle count
from successful construction. The private probe checks the original
assignment and any extra condition separately for each alternative.
Its per-key budget still applies. Changing clause order can change the
chosen witness. `Sampler.single` gives the projection contract used by
the resumable probe for a single alternative, and `Sampler.agrees` proves
that a successful direct enumeration yields the same supported keys.

[AffineCursor.lean](AffineCursor.lean) derives the global cursor contract
for every successful affine sampler build. Empty private products
contribute no inspection. When all are empty the public deck starts
empty. A missing affine inverse rules out every private row in that
branch. Otherwise the original private probe decides one row at a time.
`first_draw` proves that a sufficient allowance returns the head of the
same shuffle or finds the support empty. `recovered` reads the exact
input clause and assignment at a successful cursor. The controls visit
every slot order of a small overlap with the clauses in both orders.

For a computed application, `computed` proves that each recovered row
belongs to its key's full preimage when the census succeeds. The affine
and numeric orders may differ. [`ProbeOpening.cursor_hit`](ProbeOpening.lean)
writes the concrete signed opening for a hit without requiring a census
or any future slot choices, provided the ordered statement fits.
The model starts at decoded integer queries. Extracting alternatives,
partitioning multiple groups and relating the Rust planner's physical
rank table to this model remain open.

#### Numeric order across affine lanes

Consider `(x, x−1)` and `(x, x+1)` over `0 ≤ x ≤ 4`. Offset order
starts with `(0,−1), (1,0)`. Numeric tuple order starts with
`(0,−1), (0,1)`. A public choice at the same position can therefore
ask for a different tuple.

[NumericLanes.lean](NumericLanes.lean) counts candidates whose first
coordinate is below a threshold. Each closed run contributes its width
clipped at that threshold. Selection bisects the interval from the
least anchor to one beyond the greatest. Each step scans the runs.
The step bound depends on the interval width, so translating every
anchor by a large constant leaves it unchanged. The selector sorts
only the tuples tied at the chosen coordinate. `select_eq` proves
agreement with sorting the entire list. The controls include reflected
coordinates, overlapping branches and a jump to a singleton at `2^270`.

[NumericCursor.lean](NumericCursor.lean) maps between the two ranks
and retains the original branch and private row. In the example, set
`x = X²` and require a negative input for the lower offset and a positive
input for the upper. The raw ranks for zero fail the private check.
The first two admitted keys are `(1,0)` and `(1,2)` with inputs `−1`
and `1`. `dense_iff` proves that the raw ranks index the sorted admitted
list at every position exactly when every candidate survives.

#### Certifying a completion at every rank

[DenseLanes.lean](DenseLanes.lean) takes decoded integer queries with
their visibility masks. For each original branch it probes the two
endpoints, then tries to interpolate an integer affine function for
each argument, including hidden ones. [SpanRows.lean](SpanRows.lean)
checks all aliases, pins, natural ranges, displayed coordinates and
source comparisons. [SpanCheck.lean](SpanCheck.lean) decides each
constant, linear or quadratic comparison throughout the interval.
For example, `(x − 2)² ≠ 0` succeeds at both ends of `[0,4]` but fails
at two. A nonintegral slope or unsupported product cannot certify a row.

The checker merges the branches that passed. Their keys form a subset
of the original candidates. Equality of the two distinct key counts
therefore proves full coverage. Duplicate branches cannot compensate
for missing keys. A failed proposal can be harmless if another valid
clause covers its entire range. `issued` recovers the original branch,
representative and full witness at the sorted answer rank. An
inconclusive coverage test retains the original private probe. The
empty deck has its own result.

For the parsed query `p (int_add X 1) (sub 7 X)`, constrain the first
field to `[−2^240, 2^240]`. The middle rank gives `(0,8)` and hidden
input `−1` without a census of the `2^241 + 1` keys. This path checks
unbounded integer statements. Arbitrary extra admission predicates,
machine rank limits and LF replay budgets remain separate obligations.

#### Replay at sign changes

[SignEnvelope.lean](SignEnvelope.lean) assumes the caller provides
accurate input metadata, an evidence-shape eligibility test and an
isolated checker returning the typed key and complete charge. For
each certified region, test its low endpoint and the first nonnegative
position of every rising argument in range. Coincident positions
require one check. At any other position, the latest preceding test
has all the same nonnegative slots and possibly more. This includes
the private arguments, even when the public signs stay constant.

The replay assumption is explicit. Removing widenings must preserve
a successful check at the corresponding key and cannot increase the
charge. Under that assumption `checks_iff` covers every issued row.
For example, with public `(x,2−x)` and private `x−1`, the most expensive
sign pattern can occur strictly inside the interval. A fixed shape
with a base charge and nonnegative widening costs satisfies the
assumption by `additive`.

The Lean model characterizes successful preparation. Preparation
requires the direct certificate, a nonempty count within the rank
limit and successful checks strictly below the replay budget. It
excludes `%inputs` because each serialized digit incurs an extra tick.
`first_rank` checks the selected row through key extraction and agrees
with the same draw from the sorted answers. This is a conditional
specification. The Rust reader's eligibility and cost behavior still
require separate justification.

[ReplayTrace.lean](ReplayTrace.lean) derives the replay implication
for fixed scalar evidence shapes. The model resolves each de Bruijn
reference in its own telescope prefix. A repeated-name check requires
equal source origins and declared sorts. Equal numeric values alone
cannot establish this identity. Each syntax visit has a fixed sequence
of tick sites. Widening inserts visits around a literal. `subtrace`
proves ordered inclusion of the original sites, `phase_trace` restricts
the same comparison to a phase and `same_signs` gives exact equality.

The [Rust audit](../tests/bench/answer_trace.rs) records tick sites in
the real isolated trial, including the weak-head traversal shared with
the public key reader. It tests nine phases, matching and proof errors,
and final key reads at 999,999 and 1,000,000 ticks. These are measured
examples. The theorem `first_rank` requires `Corresponds`, a fixed layout
and exact agreement on each eligible source row with the model's
returned key and trace or the paid prefix on exhaustion. Establishing
that condition for Rust in general remains open.

[RunEnvelope.lean](RunEnvelope.lean) handles one affine assignment
over several disjoint runs. A binary search on legal ranks finds the
first available value at or above a threshold. A crossing inside a gap
therefore moves to the next legal value, if any. Include the minimum,
the first nonnegative point of each rising slot and the first strictly
negative point of each falling slot. These checks cover every attainable
sign pattern with at most one probe per slot plus the minimum. The
empty set requires no probes.

For example, the private equation `x + y = 0` on `−1 ≤ x ≤ 1` has two
widenings at zero and only one at either endpoint. The Rust control
compares those three replays using the same unpinned query. Excluding
zero leaves just two legal profiles. `profile_test` requires agreement
only within each profile. `replay` derives this agreement under the
same fixed-reader correspondence for every legal row. A gap requires
no valid assignment inside it. Different formulas or checker shapes
need separate coverage.

```sh
(cd formal && lake --wfail build PoolChains AnswerDisplay RecordBytes)
cargo test --locked --release --features bench -p no --lib lf::answer_trace
cargo test --locked --release --features bench -p no --bin no decoder::answers::bit_tape -- --exact --ignored
```

#### One affine class in source order

[AffineLine.lean](AffineLine.lean) specializes the signed query to one
root shared by all free fields, including private ones. It restores
pins, translates exclusions to the root and checks the entire
assignment across every remaining run. Each proposed exclusion must
make the original disequality false. For instance, `2x ≠ 3` removes
neither one nor two.

The first varying visible field determines the order. For
`(7,x,y,y)` with `−5 ≤ x ≤ 5` and `x + y = 0`, displaying `(7,y,y)`
reads the roots in the opposite direction to displaying `(7,x)`.
The check also excludes `x = 0` and `y = 2`. Both masks retain nine
keys, and selection agrees at every rank with the sorted independent
census. The proof includes both directions between legal roots and
satisfying source assignments.

[AffineInverse.lean](AffineInverse.lean) inverts a displayed tuple at
the first varying field and checks the entire tuple against that root.
`index_iff` locates the root in the surviving runs and reverses its
rank if needed. `recover_iff` identifies exactly the full assignment,
including hidden fields. Neither lookup enumerates the answer table.

The resulting projection accepts every rank. For any valid sequence
of live slot choices, `published` gives the same order as the sparse
shuffle if every replay returns its expected key within budget. If
one replay fails, no prefix can be published. With a fixed checker
and limit, a feasible prefix leaving `r` answers then has either
`r!` completing slot sequences or zero. These laws take the slot
choices as input and leave the random bit source separate.

[ComputedLine.lean](ComputedLine.lean) uses the original family arity
as the display boundary. Given successful parsing and affine compilation,
the inverse recovers exactly the rows that realize the source application.
A displayed answer then fixes its hidden operands in their original
order. For two associated openings of the same problem, equality of the
rendered answers is equivalent to equality of the compact fields.

Each decimal digit in `%inputs` costs one tick. With `X + Y = 201`,
the hidden pairs `(99,102)` and `(100,101)` have the same signs but
cost five and six ticks respectively. [RunProfiles.lean](RunProfiles.lean)
bisects legal ranks. For affine views, matching signs and input widths
at the endpoints guarantee the same profile throughout the range.
The search records the first rank after each change, even across
excluded roots.

`preserves` covers input widths, lexical sorts and literal traces,
including extra affine views supplied for setup and proof fields.
`first_rank` and `published` assume the reader agrees on each legal row
with that trace and the input digit charge. Proving that the executable
reader uses exactly those sites and accounts for every private view
remains open. The full traversal checks each recovered witness.

For the fixed `%check decide` form, [AnswerPhases.lean](AnswerPhases.lean)
derives the matching and key visits from the parsed application.
A shared arithmetic definition costs one tick. Every use of its result
still reads the corresponding claim argument. Key extraction visits the
arguments from the outside in, then restores declaration order.
The declared natural slots retain their domain through query layout.
This lets `key_value` prove that reading a natural cannot truncate
a negative source value.

[AliasVisit.lean](AliasVisit.lean) follows a repeated direct variable
back to its first occurrence. The [source parser](SignedQuery.lean)
proves the two matching sorts agree after peeling any requested
`of_nat` wrapper. A shared node ID or two immediate literals bypass
conversion. Two separately allocated widenings trigger equality
and force both delayed operands. `matching_eq` derives the matching
charge from the current scalar reductions at each allowance.
Equal numeric values in different variables do not introduce an
alias check.

[SharedCalc.lean](SharedCalc.lean) evaluates the generated arithmetic
bindings in definition order, using the original operand slots and
typed literal table. `walk_eq` proves agreement with evaluating each
source expression. Each visible use of a shared result still receives
its own check. For example, `X-2` and `of_nat (X-2)` share a subtraction.
At `X = 1`, the negative result fails the cast even if both proposed
outputs equal minus one.

For an open scalar comparison, `SharedCalc.equations` reads the same
bindings as simultaneous integer equations. A successful calculation
provides a solution, and every solution has the computed value at the
result address. The proof uses the earlier operands of each definition.
It imposes no order on how search solves them.

[NumericView.lean](NumericView.lean) places the equations for one
[checked arithmetic body](../src/core/frontend/views/arithmetic.rs)
after its parameter links and domain guards. Each formal reads its own
earlier caller address. Two addresses can coincide, and even an unused
natural parameter requires a nonnegative value. This ensures that
erasing the widenings of a well-typed body preserves its integer result.

`Call.target` fixes one output. `Call.equality` places two fresh blocks
and equates only their outputs. An assignment to the original wires
extends to a solution exactly when the two guarded source evaluations
produce the same integer. For instance, opposite inputs can have equal
squares. The proof assumes faithful extraction of the checked scalar
telescope, arithmetic body, operand links and ANF layout. It concerns
mathematical solutions. Native reduction, allocation, fuel, search
completeness and LF evidence replay remain separate.

[ApplicationCalc.lean](ApplicationCalc.lean) constructs the input
assignment in the order recovered from the bindings. The parser
bounds each original variable, and the equation layout retains the
output index and sort at every occurrence. `accepts_shared` proves
that using this walk gives the same answer for valid and invalid
assignments. It assumes mathematical integer operations. The
[Rust reader](../src/core/frontend/computed.rs) separately performs
LF reduction, pool access and fuel accounting.

[StreamCalc.lean](StreamCalc.lean) groups visible uses by result
address before evaluation and initializes a register table with
the resolved inputs and literals. `lookup` keeps repeated uses in
source order. Each internal result with no visible use still has
to compute successfully. `stopped` identifies the successful prefix
and first failing definition. At a mismatched use, `unpublished`
proves that the result and all later destinations remain absent.
The success decision agrees with the arithmetic walk above.

[PooledCalc.lean](PooledCalc.lean) uses the same prepared rows and
groups with four-word handles and a live [number pool](PoolChains.lean).
The evaluator resolves both operands and their casts before taking
any arithmetic shortcut. Each addition, subtraction or multiplication
uses the integer operations below. Updating the pool can allocate an
entry before a visible use rejects the result. `replay_ok` proves that
the live register values and first failure agree with the streaming
evaluator. `application` restores the caller’s pool on either outcome,
given space for at most one new address per initial register and
definition. An address beyond the live prefix fails even if its
partner is zero. A recycled address still needs the original scope
invariant.

The [Rust trial](../tests/bench/answer_trace.rs) computes `(X+1)-1`
twice with `X` just below the inline limit. The intermediate needs a
pool entry even though the result fits inline. The test observes the
allocation and checks rollback on failure at the second use and on
successful replay.

[ProbeWork.lean](ProbeWork.lean) accounts separately for the
bisection work on one cell. If there are `n` legal ranks and `c`
transitions, the number of midpoints is at most both `max(0,n−2)`
and `d × c`, where `d` is the least nonnegative integer with
`n−1 ≤ 2ᵈ`. The two endpoint observations are cached.
With `m` midpoints, the search evaluates `2 + m` profiles and makes
`1 + 2m` profile comparisons.

[CellProfiles.lean](CellProfiles.lean) bounds transitions for affine
views. A sign-only cell changes at most once. For an input, let `B`
be the larger of the two endpoint magnitude widths. There are at most
`2B − 1` changes because a sign and width occupy a single interval.
After the searches share their ranks, reflection and removal of the
reference leave at most `n−1` local LF trials, also bounded by one
plus the sum of these transition bounds.

For forty independent equations `aᵢ = Xᵢ + 1` with `−1 ≤ aᵢ ≤ 1`,
each of the eighty cells needs a midpoint. That gives 240 profile
evaluations and 240 comparisons. The [solver](../src/solver/line.rs)
reserves 83 LF trials for this example, comprising a common reference,
two changed ranks per axis, one combined maximum and one selected
answer. If fewer than two axes improve the reference, it can skip
the combined trial.

[QuadraticProfiles.lean](QuadraticProfiles.lean) splits each
quadratic field at its own turning point. For `a x² + b x + c` with
nonzero `a`, it searches the legal ranks for the first value where
`2 a x + b` is zero or has the sign of `a`. The two resulting pieces
are monotone. A nonempty piece always contributes its first rank,
even if a gap removes the vertex or the two neighboring values tie.

[QuadraticReplay.lean](QuadraticReplay.lean) combines those ranks for
all fields. On `12 ≤ x ≤ 30`, the input `x (42 − x) − 341` needs three
digits only at `x = 21`. Testing the endpoint profiles alone misses
that charge. The legal probes cover each joint observation on a single
source row, preserving input order and every extra sign. The span
checker verifies pins, aliases and the source predicates throughout
each supplied run. Under the fixed visit model, replay of the probes
then agrees with reading every generated certificate on those runs.
Completeness of the supplied runs is a separate obligation.

[QuadraticOrigin.lean](QuadraticOrigin.lean) checks whether one
integer origin `t` works for every supplied producer. In the coordinate
`u = x − t`, the coefficients of `Q` are `Q(t)`, `Q′(t)` and the original
quadratic coefficient. An affine class can store the constant relative
to a member’s zero. When the distance between the extreme zeros fits
the coefficient cap, their two acceptance intervals overlap. A trial
origin must fit all producers. Otherwise the exact integer windows
and a sorted scan of their open gaps give the least feasible origin,
or establish that none fits.

The origin need not satisfy the query. Guard preimages translate back
to the public coordinate, preserving excluded integers. The complete
ranked projection, including private witnesses, is invariant under a
translation or reflection of the supplied line. These laws take the
producer forms and class views as inputs. They do not verify the Rust
dependency queue or derive its limb cap.

[QuadraticCertificate.lean](QuadraticCertificate.lean) checks the
source guards over every supplied span. It accepts a constant visible
prefix followed by an affine field with nonzero slope.
[QuadraticRanks.lean](QuadraticRanks.lean) uses that field to order
the keys and recover the root. Every later field
can be quadratic, including a hidden input. Inversion checks the
entire displayed tuple against the recovered root and verifies that
the root survives the supplied runs. A leading quadratic cannot
be skipped in favor of a later affine field.

`valid` identifies exactly the source assignments represented by
the checked spans. The separate `full` theorem needs coverage of all
source assignments. `generated` derives this coverage for the fields
and runs returned by `PolynomialSupport.compile`. Both use the same
rank and inverse machinery.
`printed_count` combines the replay decision at the polynomial
probes with the bit-prefix count for each feasible displayed order.

[ComputedReplay.lean](ComputedReplay.lean) scans the generated
`%inputs` suffix, checks pins, aliases and the typed source equations,
and verifies the family predicate. Every accepted stream determines
the same hidden preimage as the checked inverse. For this interpreter,
`correspondence` derives the reader premise above. Matching profiles
give identical ordered ticks, including the prefix spent at exhaustion.

When a query wraps a computed field in `of_nat`, [QueryRows.lean](QueryRows.lean)
keeps the original operand address alongside the fresh cast address.
`wrapped_binding` proves that the operand names a real arithmetic
definition, including when an earlier field introduced it.
`wrapped_match` reads the natural operand during matching. Key extraction
still visits the integer application required by the declared family.

`read` consumes the entire fixed-shape certificate. The source sets
the family name and both arities. The same scanner reads the visible
claim and the hidden words in sequence. An explicit `-0` in the
claim falls outside this shape since the generator emits zero as
a nonnegative numeral. The raw input list accepts either spelling.
`serialized` proves agreement with replay of the generated row.
`readback` ties every accepted text to its exact affine preimage.

[ScalarTrial.lean](ScalarTrial.lean) assembles every phase for this
fixed `decide` form. Successful parsing supplies the argument scope and
a nonempty family body. When elaboration is enabled, `decide` visits
the same weak-head target as proof checking, with a separate entry
charge. The natural-only bypass still performs the full check.
`ready` constructs the program without a supplied visit list and
`visits` gives its ordered trace. This fragment has no projection
registrations or implicit holes. Larger LF programs still require
their own correspondence with the reader.

#### Combining independent replay costs

[ReplayBudget.lean](ReplayBudget.lean) separates the ordered replay
cost into fixed work and a list of charges on original slots.
A literal may be visited repeatedly at different sites. Each such visit
depends on one slot. Every hidden input contributes its magnitude width.

Vary one independent class at a time against the same reference row.
If that row costs `b` and the local maxima cost `m₁, …, mₙ`, the
joint maximum costs `b + ∑ᵢ (mᵢ − b)`. Every class can keep its
reference value, so ties contribute zero. `maximum` proves the formula
and constructs a legal row attaining the maximum. The assembly proof
requires aliases to share an owner and the unpinned operands of each
atom to share its assigned class. Fixed arguments retain their values.

[ReplayProbes.lean](ReplayProbes.lean) computes those maxima using
one-dimensional sign and decimal profiles. Affine rows keep the
single monotone scan. For nonlinear rows each field contributes its
own vertex and transitions along the two monotone halves.
`from_roots` requires
a necessary enclosure of the source rows by the supplied affine views
and checks the actual probe replays. `admitted` proves that all legal
rows pass exactly when the joint maximum is strictly below the budget.
These results use the fixed visit model above. Applying them to other
evidence requires a corresponding derivation of its charge structure.

[AffineOffsets.lean](AffineOffsets.lean) identifies the public rank
of the assembled maximum. Start at rank zero and measure each chosen
root by its rank when only that root changes. The sum fits in the
product and issues the complete selected assignment, including hidden
inputs. Orienting each digit by its first public occurrence already
accounts for reflected roots. A repeated occurrence adds no digit.

[AffineInspection.lean](AffineInspection.lean) starts with a parsed
application and a fixed visit model. It recovers the full reference
row at rank zero and finds each class in the compiled list of public
pivots and runs. Composing the inverse pivot view with the view of each
occurrence produces the one-dimensional probes in source coordinates.

`inspect` reports the maximizing rank and charge after every local
trial passes. The combined charge can still exhaust the supplied
allowance. `inspected` proves the rank issues a legal row at that
charge. For any new allowance, `text_threshold` proves that reading
all generated certificates succeeds exactly when the allowance
strictly exceeds the reported charge.

[ReplayAdmission.lean](ReplayAdmission.lean) proves the converse for
a compiled independent product with a supported visit model, positive
width and at least one free source coordinate. Each class has a public
pivot. Taking any legal value of that pivot back through its inverse
preserves the projected domains. Therefore every probe is a legal
source row. Requiring a successful inspection and a charge strictly
below the allowance then gives exactly the decision obtained by
reading every generated certificate.

[QuadraticAdmission.lean](QuadraticAdmission.lean) uses the same sum of
offsets for independent polynomial rows. Each component can have a
different interior maximum, including one caused only by a hidden
input crossing a decimal boundary. `peak_rank` proves that the combined
rank issues the complete row at the joint charge. `text_iff` relates
the strict threshold to every generated certificate for the supplied
reader visits.

For a generated deck, `ScalarTrial.threshold` identifies one attaining
rank and the exact cutoff for publication. With a larger allowance,
every legal certificate produces the typed visible key and restores
the original pool. At the cutoff or below, the attaining certificate
restores the pool and withholds the key. This uses the stated live
cache, capacity, registration and elaboration mode premises.

The [phase comparison](ProductPhaseCases.lean) issues every
certificate on single axes and small interleaved products. Lean supplies the
rank, public values, input visits, local offsets, and the sign and
decimal profiles. The [Rust test](../tests/bench/answer_trace.rs)
checks the actual isolated reader through key extraction. In addition
to parser, input and key work, it compares the ordered visits of claim
elaboration, claim checking, matching, proof elaboration and proof
checking up to renaming the tick sites.
It exercises every prefix of those traces, including both elaboration
modes for the same natural telescope and signed aliases alongside a
repeated natural under an explicit cast. Equal profiles must give the same
ordered visits within each phase.

For each joint row the test compares the multiplicity of every
measured site with its multiplicity in the separate component trials,
accounting for the shared baseline. It computes the peak from actual
probe charges, checks the Lean prediction and tests every row at
the peak allowance and one tick above it. Different attaining ranks
may tie. Lean also exercises pooled publication at that boundary.
These comparisons test the Rust correspondence on the chosen sources.

#### Ordering and displaying checked answers

[SwapRemove.lean](SwapRemove.lean) compares the [ordinary census
iterator](../src/decoder/answers.rs) with the sparse rank deck.
`rank_step` identifies the removed rank and the entire remaining array.
`widths` gives the decreasing choice bounds. `census` proves exact
order for the same slot transcript, including failure on invalid
choices. Duplicate payloads may occupy different slots. For the
single affine class, `sorted_table` allows any independently collected
and sorted table with exactly the source support. `publication`
transfers the checked output law to that traversal.

[AnswerKey.lean](AnswerKey.lean) starts from the signed magnitudes
returned by the [number pool](../numbers/src/lib.rs). It splits
inline words into 32-bit limbs, trims high zeros, reverses the LF
arguments and recovers the groups marked by type tags. Pooled
magnitudes must already be minimal. Zero has no limbs and a
negative tag requires a nonzero magnitude.

The [Rust comparator](../src/decoder/answers.rs) orders tags first,
then compares magnitudes, reversing their order for negative values.
Its final packed-length comparison handles a proper tuple prefix.
Equal keys have exactly the same sorts and values. For a fixed
signature, `numeric` and `aliases` recover lexicographic integer
order and the number of occurrences of each tuple. Given a
complete census of the declared sorts, [`sorted_table`](AnswerDisplay.lean)
identifies the resulting deck with the affine source order. The
[decoder test](../tests/decoder.py) compares mixed signed, natural
and implicit arguments with Python integer tuples.

[AnswerDecimal.lean](AnswerDecimal.lean) follows the [shared
division loop](../numbers/src/nat.rs) from high limbs to low.
For any nonzero 32-bit divisor, `divideLimb_exact` recovers the
normalized quotient and the exact remainder. Each incoming carry
is below the divisor, the intermediate fits in 64 bits and the
quotient digit fits in the vacated 32-bit slot.
The decimal printer uses the same operation with divisor ten.
`decimal_eq` proves the exact spelling for any magnitude, including
zero and high padding.

[AnswerDisplay.lean](AnswerDisplay.lean) connects these arithmetic
results to the source and the sampler. `write_eq` restores every
argument from the packed key. An implicit negative argument prints as `{-3}` and an
explicit one as `(-3)`. For an explicit spine, `explicit` proves
agreement with `AnswerSupport.render`. This output law imposes no
record width or source token limit and does not imply LF acceptance.

The display proof uses the same [decimal spelling lemma](DecimalText.lean)
as the record reader.
With a fixed head, the line determines every argument value and
each implicit position. The signature supplies the sorts, since
natural zero and integer zero print alike. At a fixed signature
and implicit mask, two lines agree exactly when the packed keys
agree. `printed_count` carries the bit-prefix count to
prefixes of whole explicit answer lines in the checked single
affine class.

[WordPool.lean](WordPool.lean) pairs the 32-bit digits of a
canonical magnitude into four 64-bit words. The first positive
integer requiring a pool address is `2^256 − 2^64`, where all bits of
the upper three words are set. Negative nonzero values use the pool.
Both signs of zero give the same inline word. A host index of
width `w ≤ 64` exists exactly for values in `[0,2^w)`.

The source pool must still own an imported address. `import_ok`
shows that resolving it there and interning in the destination
preserves the typed answer key and the destination's live values.
The proof allows arbitrary candidate chains and checks the full
sign and magnitude at each candidate. It assumes space for an
address, canonical input digits and a legal source sort. The caller
supplies the live source and destination pools.
The [Rust test](../numbers/src/lib.rs) gives the same address in
two pools opposite signs at the reserved threshold.

[PoolChains.lean](PoolChains.lean) proves that each bucket chain
lists exactly the matching indices in descending order for any
fixed hash of the magnitude. Interning stops at the first full
match of sign and magnitude.
Within one live pool, two four-word handles are equal exactly
when their resolved integers agree. Import re-establishes this
property at the destination, even with a different hash.

Copying a prefix rebuilds bucket heads in insertion order.
Rewinding pops entries and restores their previous heads.
`History.copy_eq` proves the resulting states equal for a
valid mark. Inline values and earlier addresses keep their
meaning. An address from the deleted suffix no longer resolves
at the mark. A later allocation may reuse that address for a
different integer, so clients must preserve the original scope.

[WordKeep.lean](WordKeep.lean) checks the single result that can
outlive a temporary table of affine comparisons. An inline base
or an address below the mark stays unchanged. A later pooled base
is read before the rewind and interned again at the mark. Its raw
address changes exactly when its previous slot was beyond the mark.
`saved` characterizes every old handle that still names its original
integer, even if another value now owns its former slot. Adding
any original machine offset still yields the same signed candidate.
The next rewind restores all prior bucket heads and links.

[IntegerColumns.lean](IntegerColumns.lean) proves that a double-width
sum or biased subtraction supplies the right low digit and next
carry or borrow. [IntegerWords.lean](IntegerWords.lean) uses the
same recurrence for four 64-bit limbs and for variable-length 32-bit
magnitudes. A sum can fit in 256 bits and still need a pool address.
The inline path succeeds exactly below `2^256 − 2^64`. Subtracting
the smaller inline operand from the larger always stays inline.

[ProductRows.lean](ProductRows.lean) proves the full carry bound
for a product plus a previous digit and a carry. Inline rows reject
any contribution past the last limb, including a nonzero high term
even if the current carry is zero. For variable-width magnitudes,
each row starts with an unused high cell for its final carry.
`unrestricted` proves that the sum of the two lengths suffices.
`positions` derives index bounds on both 32-bit and 64-bit hosts
from the byte bounds of the two source vectors. Allocation of
the output vector remains an implementation condition.

[IntegerPool.lean](IntegerPool.lean) and
[IntegerProduct.lean](IntegerProduct.lean) model the
[signed operations](../numbers/src/lib.rs) including the zero
and unit shortcuts, cancellation and sign choice by magnitude.
The compact addition and subtraction branch accepts exactly when
both operand magnitudes and the result magnitude are strictly below
`2^256 − 2^64`. A negative result reuses the canonical prefix of the
eight little-endian 32-bit limbs, with cancellation yielding zero.
`combineWords_eq` identifies the whole result and updated pool with
the arbitrary-width fallback, including reused addresses under hash
collisions.

For two words in one live pool with room for one additional
address, the returned word and the entire updated store agree
with interning the exact mathematical result. Reusing an existing
word leaves every bucket unchanged. The proofs cover executable
Lean operations. Rust correspondence is checked separately.

[IntegerDivide.lean](IntegerDivide.lean) proves Euclidean division
for the unsigned 64-bit shortcut and for any numerator when the
divisor magnitude fits in one 32-bit limb. A zero denominator
returns no pair. For a negative dividend with a nonzero residual,
the quotient moves one step in the direction determined by the
divisor sign. The new remainder is nonnegative and strictly smaller
than the divisor magnitude. The live pool preserves the provisional
quotient, any corrected quotient and the final remainder until
rewind.

[IntegerWide.lean](IntegerWide.lean) proves the remaining case of
larger divisors. Binary division processes each input limb from
the most significant bit down, then stores its quotient in the
vacated limb. It needs no separate quotient buffer or machine-sized
count of all bits. The inner loop keeps the remainder below the
divisor and the partial quotient within the bits produced so far.
`divide_eq` composes this loop with the signed wrapper for arbitrary
magnitudes.

[IntegerWidth.lean](IntegerWidth.lean) tests an absolute magnitude
against a bit budget. It skips the covered limbs and inspects the
uncovered bits of the next limb and all higher limbs. This works
with both the inline and borrowed pool representations without
forming the full bit count in a host index. `fits_bound` separately
derives the magnitude bound from the solver's physical 32-bit limb
limit, which counts even the unused high limbs of an inline word.

[IntegerRoot.lean](IntegerRoot.lean) shares the shift operation with
long division. For each pair of input bits it updates a root `r`
and a residual `e` so that the processed prefix equals `r² + e`
and `0 ≤ e ≤ 2r`. The final root therefore agrees with
[ScalarBounds.radius](ScalarBounds.lean). An empty final residual
characterizes a perfect square. Both root operations reject negative
inputs and the exact operation also rejects nonsquares.

[WordViews.lean](WordViews.lean) evaluates and composes signed
views on live words. Its [domain intersection](../src/integer_domain.rs)
reads the lower image before the upper one and swaps their source
endpoints under reflection. It appends transformed exclusions in
encounter order, retaining duplicates. Only explicit facts travel.
An input's default enumeration start remains local.

[WordDistance.lean](WordDistance.lean) handles both host-index
subtraction and the signed pool path. A nonnegative distance fits
even when both endpoints require pooled words, provided the distance
itself is small enough. [WindowOffsets.lean](WindowOffsets.lean)
checks the scan that appends the ranges between consecutive holes.
After moving the lower endpoint it drops exclusions outside the new
bounds, combines old and new holes and counts each position once.

[LiveWindow.lean](LiveWindow.lean) connects those operations to
[window restriction](../src/integer_domain.rs). Given a valid
selected window, `restrict_ok` proves that its intersection fits
the original offset limit and the shift fits a machine index.
`ranked` follows the selected base through the scratch rewind.
An empty intersection restores the previous pool. Otherwise each
rank reads exactly the corresponding survivor of the original
candidate list, including when the root view is reflected.
The argument requires live inputs, a representable maximum count
and room for the temporary arithmetic. It leaves the search's
choice of initial window to the caller.

[WordWindow.lean](WordWindow.lean) composes the live arithmetic
operations in [Domain::centered](../src/integer_domain.rs). Given
the center, discriminant and a positive step, it computes both
endpoints using the floor root and signed Euclidean quotients.
Reflecting the lower numerator before division gives the exact
ceiling. A negative discriminant gives no interval, and even a
nonnegative one can yield reversed endpoints. Removing the inner
interval at the lower discriminant minus one gives exactly the
allowed band. The result covers collected convex terms and reflected
products given their corresponding discriminant words.

[WordRoots.lean](WordRoots.lean) starts from the live offset and
target of [View::product_roots](../src/affine.rs). It derives the
center and discriminant using the view's orientation, then takes the
exact root and divides both signed numerators by two. The returned
list contains exactly the allowed first coordinates in increasing
order. Its length is at most two, even for unbounded domains.
Live word equality implements holes and removes the repeated answer
when the discriminant vanishes. Pool growth preserves the inputs
and can be rewound to the initial mark.

[WordResidue.lean](WordResidue.lean) follows
[Domain::unique_residue](../src/integer_domain.rs) from the signed
remainder through the first two surviving points. Without both
bounds the solver defers. With bounds it also defers on a zero
divisor. Otherwise the result distinguishes absence, one forced
value and multiple solutions. Each probe consumes a distinct hole
or one of two survivors. The bound counts candidate visits, excluding
the cost of indexing the supplied holes and arithmetic on wide words.
[Projection::forced_product](../src/affine.rs) translates the unique
representative back to the original product coordinate, including
reflected views. This decision is restricted to plain search.

[WordProjection.lean](WordProjection.lean) uses the final
[forest](../src/affine.rs) representatives, orientations and live
offsets supplied by lookup. The selective scan recovers the keys
and contents of [AffineProjection](AffineProjection.lean), including
roots without bounds. Saved fixed points follow their original
positions through later merges. The physical scan uses encounter order.
Commuting singleton intersections justifies the model's reverse order.
Crossed endpoints reject even before exclusions are examined.

For a fixed product of two views of one representative,
[the direct choice](../src/affine/products.rs) reads both operand
domains in order. The resulting roots are exactly the permitted values
in the first position for that local equation. A full solution must
still satisfy every independent constraint on the same original
assignment.

[SquareChoice.lean](SquareChoice.lean) covers the separate
[square inversion](../src/solver.rs) at an original typed query site.
`solve` relates the exact numeric result to the restoring square root.
`retained` uses the signed forest and the original domains to show
that every legal negative operand passes the inverse-view test. After
the other obligations are imposed on the same assignment, selecting
the candidates is equivalent to imposing the square equation. The
principal root can still need rejection by a remaining constraint.

A natural input may produce a negative intermediate. For
`(X−5)² = 4`, the operand order `−2,2` gives inputs `3,7`. Reflection
to `5−X` gives `7,3`. A direct natural demand keeps only the principal
root. `charged` characterizes the late two-way decoder choice and
`ordered` excludes duplicate roots, including zero. When inversion
defers to an existing finite window, `deferred` preserves its wire
and every ordered position at this decision.

The law assumes correct extraction of the operand, original query
site, domains and unit equations. The typed gate requires an expression
inside the query prefix with registered computed inputs. Earlier
support decisions and subsequent window refinements remain separate.
The untyped default carries no completeness claim.

[WordFind.lean](WordFind.lean) follows parent pointers, accumulating
each live signed edge on the right. At a root the stored size equals
the [number of original positions](ComponentSizes.lean) in its
component. Attaching the smaller root increases every affected path
length by one and at least doubles the size above those paths.
A walk of length `n` therefore ends in a component of size at least
`2^n`. The sum of the merged sizes fits whenever the number of
distinct original positions fits.

[WordRelate.lean](WordRelate.lean) follows both lookups and
`f⁻¹ ∘ h ∘ g` through the live pool. It keeps the actual tie direction,
inverts the edge when the left side is larger and returns the child
that acquired a parent. A closing translation must be the identity.
A closing reflection either rejects an odd offset or records its
signed half at the current root.

[WordForest.lean](WordForest.lean) folds those steps over supplied
signed links. All and only the original positions appear as keys.
Rejection implies that the original equations have no solution.
An accepted forest supplies the live coordinates and saved pins for
`root_domains`. The snapshot proof budgets a complete lookup pass.
Selective reads may allocate words in a different order. These laws
start with the chosen signed links and retain the separate factor
constraints on the original observation ports.

[ForestSlots.lean](ForestSlots.lean) checks the
[compact parent array](../src/affine.rs) against that original-ID
model. The index and stored IDs are mutual inverses. Each translated
parent is in the array and carries the same signed edge and size.
Inserting an existing ID reuses its slot. Inserting a missing ID
appends one self-root without renumbering the others.

[RefineOrder.lean](RefineOrder.lean) checks the
[domain scan](../src/affine.rs). Looking up a previously selected ID
visits the same slot as filtering the ordered map. With no selection,
the parent-only walk recovers the root ID and reflection of the full
signed walk. Only the least original ID for a requested root needs
the full view. Once every requested root has appeared, no later ID
can add a candidate. Ordinary root projection covers all its keys.
An extra domain from a comparison can belong to an unlinked wire,
which the final pass still considers under its own ID.

[ForestJoin.lean](ForestJoin.lean) connects the indexed operations
to the full link fold, including inverse links, pin order, cycle
rejection and the resulting word store. The slot order is a
permutation of the original positions. Lookup still reports the
original parent ID to the [listener queue](../src/affine/observers.rs).
Moving a queue to that parent composes its signed tag with the
child edge and preserves the registration slots.

[SlotUndo.lean](SlotUndo.lean) and [TrailUndo.lean](TrailUndo.lean)
check the [test-only reversible observer trial](../src/affine/observers.rs).
Rollback restores the recipient's old head before the displaced
child's head, resets the child to an identity root and subtracts its
saved size from the parent. Newly appended entries pop in reverse
insertion order, including entries from a rejected relation.
The saved lengths then recover the earlier pins, pairs and listener
count.

Registration and relation updates derive their integer-pool growth
from live tags and the corresponding signed walks. After the caller
rewinds that pool, both the exact trail and the original signed lookup
are restored. This includes a mark taken before a slot or word address
was reused on a sibling branch.

[WordEdges.lean](WordEdges.lean) derives the links from the original
three [producer ports](ProducerQueue.lean) and their free, numeric
or other heap entries. For addition and subtraction, any one fixed
port relates the two free occurrences. Multiplication requires a
known factor equal to `1` or `-1`. Testing a negative candidate reuses
the cached negative unit without changing the live pool.

[Collection](../src/affine.rs) processes each selected link before
reading the next equation. This gives the same forest and pool as
the ordered list of links, including the exact stopping state when
a merge fails. Self-links keep their original IDs. The integer
reconstruction law retains every unselected row and independent
obligation. Its [natural factor](Incidence.lean) specialization
preserves ownership tags and occurrence order for residual factors.

[WordQuestion.lean](WordQuestion.lean) builds a comparison's two
exceptional points or interval from the old and new live pin words.
[WordClip.lean](WordClip.lean) intersects that question with incident
constraints in their recorded order. It uses only permanent literals
and the current table entry's separator value as fixed operands.
The order matters when several equalities could supply the next wire.

[WordGuard.lean](WordGuard.lean) follows the selected affine producer
or equality through the [checked incidence graph](Incidence.lean).
A completed [review](../src/scalar/guard.rs) charges the degree of
each visited wire, including repeated visits around cycles. The same
walk can be replayed with exactly that allowance. A smaller allowance
stops at a failed debit. These are setup charges, separate from
arithmetic costs.

For a moved comparison pin with a free peer on a natural component,
a disjoint result supplies [Avoids](ComparisonWindow.lean) on the
peer's own component and separator key. Every full row of that entry
therefore gives the same comparison result. Tightening, inconclusive
search and exhaustion take separate paths. This check concerns one
comparison and leaves other edits to their own reviews.

[FlatRows.lean](FlatRows.lean) follows the in-place column removal
of [Filter::fix](../src/scalar/guard.rs). Newly pinned positions
are visited in descending order. Each surviving row moves its prefix
before reading the old final cell. Even with overlap, the destination
ends before that cell and the next unread row stays intact.
`fix_ok` gives the exact successful output in original survivor order.
The minimum allowance includes the initial width, row tests, copied
cells and tail writes. A short allowance gives no completed output.
The caller must discard partially overwritten data on failure.

[WordRows.lean](WordRows.lean) decodes only live input cells and
the pins for their original positions. The unused suffix may be stale.
The compacted payload agrees with the [logical edits](ComponentRows.lean)
and the [stored column layout](StoredColumns.lean). When reconstructible
choices leave no columns, the count distinguishes no witness from the
one surviving empty tuple.

[RowRetention.lean](RowRetention.lean) follows the
[answer cache](../src/scalar/separator.rs) when the case only adds
pins and leaves all previously pinned values unchanged. The model
starts after input observation and piece classification. It takes
the current setup allowance, exclusive ownership and recent-use
status of each resident entry. The same compaction traversal reports
the unspent allowance on failure, even after a partial row copy.

A failed local check retires the entry and charges the work already
performed. A surviving table with several rows requires an order
check before reuse. If the enclosing budget cannot pay for a check,
the caller aborts and clears the cache. The threshold for completing
all checks is independent of hash iteration order. The balance at
the first failed debit can depend on that order.

[ProjectionSlice.lean](ProjectionSlice.lean) follows the
[backward trace](../src/scalar/projection.rs) on original factor
occurrences. The retained visits stay in chronological order, including
repeated visits. Each required pin is recorded once, even when several
ports read the same wire. The scan includes bound reads from signed
difference cycles. Clearing just the current component's marks makes
the result independent of stale marks elsewhere.

[ProjectionReuse.lean](ProjectionReuse.lean) checks that these
dependencies belong to the component that justified the projection.
A conclusion is reusable when its required words still match in the
same live pool. Adding a new local pin since the most recent case
triggers recomputation even if the stored assumptions still match.
The work count subtracts the union of the required wire IDs from
the set of supplied IDs. Shared reads count once. Different IDs
with equal values count separately. `irrelevant` gives exactly the
number of supplied but unread IDs. With unique private owners the
union size equals the sum of the individual counts. Two derivations
with the same numerical conclusion can depend on different pins.

The replay checker supplies the [conditional bound](Separator.lean)
for those exact factors and pins. Given that evidence, `Checked.excluded`
rules out the separator value in every checked record of the current
case. A [reduced cover](ReducedCover.lean) promotes an empty residue
mask or missing runs to a crossed hull. On the same reduced state
and trace, `frontier` proves that testing just that hull keeps exactly
the same visits and pins as testing all three channels. New transfers
can change the trace itself. Each trace carries its own dependencies.
Individual transfers and cycle weights still need their own checks.

[WordSplit.lean](WordSplit.lean) proves the arithmetic of the
[private split](../src/scalar/projection.rs). Only the positive
width must fit the host index. The starting value and the sentinel
after the last interval use live words. Dividing the remaining length
builds a partition without multiplying by an index. Independent
validation accepts exactly nonempty partitions of the replayed hull.

[PrivateSplit.lean](PrivateSplit.lean) combines the fresh root bound
and a conditional result for each private interval. Even an empty
branch accounts for only its own interval. All branches must complete
before an exclusion can survive outside the split. An oversized image
contributes its enclosing hull. A missing proposal, failed replay,
invalid partition, missing pin or failed debit yields no new evidence.
The model starts after proposal construction and requires space for
word operations. It assumes successful allocations for returned values.

[ProjectionImage.lean](ProjectionImage.lean) checks the forward transfer
from the two operand covers. It sends each run through the opposite hull,
reverses the subtrahend stream, and intersects both unions. A shift by a
whole number of residue periods lets the checker represent signed
intermediate differences until it intersects with the natural target.
For distinct input wires, addition and subtraction compute the residue
image exactly. For multiplication, [MaskFold.lean](MaskFold.lean)
halves the period until at most 64 distinct input pairs remain.
The product mask repeats across the original period. Narrower inputs
can only keep or refine the chosen period, so the transfer remains
monotone. A singleton at one gives the exact identity in either order.

When a gate reads the same original wire twice, `diagonalMask_iff`
gives the exact image of the residues common to both input masks.
Each such residue contributes its double, zero or its square, according
to the operation. Even a full mask needs only 64 pairs at period 64.
`Conditional.diagonalTransfer` uses the same wire index in both
positions of the directed gate, including for a reversed addition.
It keeps the usual interval tests, meets the result with the current
target and preserves the gate and pin assumptions. Different wires
can take different values even with equal covers, so
`Conditional.transfer` continues to apply there.

The single [DFS sweep](../src/residues.rs) can also read the current
signed affine forest. Given `x=f(t)` and `y=g(t)`, the relative view
`g ∘ f⁻¹` maps every left residue to its unique partner.
[Linked.survives](UnitEdge.lean) checks the inverse rotation or reflection
of the right mask and the signed result modulo 64. `Linked.bounded`
limits this image to 64 pairs per equation, including negative offsets.
These laws require the shared-root equations themselves. Equal masks
alone provide no such evidence.

[RootResidues.lean](RootResidues.lean) brings product outputs back
to a common signed root. `live_digit` reads the low residue from the
original inline or pooled magnitude, including the sign. The proof
assumes the signed views hold on the original assignment. Coarse masks
are sufficient if they contain every legal product residue. A skipped
occurrence preserves the table. `survives` shows that intersections in
any order retain the original root values, so an empty meet rules out
the assignment.

For a scale between two roots, `image_iff` characterizes every bit of
the 64-trial image. Each trial uses wrapping 32-bit arithmetic to
rotate a 64-bit one. The accumulated mask contains exactly the
residues of `X*g(k*f(X))` as `X` ranges over one period.
`reduced_comp` permits reducing signed offsets along the path.
`reduced_live` supplies the low digit of each live offset.

`selected_fact` takes the two original [producer
equations](DirectedBounds.lean) `B=k*A` and `Z=X*Y` in either operand
order, evaluated under the signed forest lift. If `X` shares a root
with `A` and `B` shares one with `Y`, the relative views give
`A=f(X)` and `Y=g(B)`. Together with the live literal these suffice
for `directed_fact` and the meet at the root of `Z`. The proof assumes
the forest represents the wires and the selected ports refer to
the original producers. It does not depend on how candidates are sorted.

The [cross-language test](../tests/bench/residues.rs) recovers the
Rust mask through singleton output intersections and compares it with
[Lean trials](DirectedMaskCases.lean). Moving the shift in `2*X+1`
inside the scale loses the product 3 at `X=1`. Reversing the last
link of `3*(X+1)+1` loses 7 at the same input.

[DistinctSupport.lean](DistinctSupport.lean) interprets a residual
`allDifferent` group using the original wire IDs and natural values.
`Complete.select` restricts an assignment to any subset in any order.
`Complete.hall` proves the necessary counting inequality for a finite
cover of those domains. At equality every covered value must occur.
Only then can a value with a single supporting wire force that wire.
With spare capacity a sole support may go unused.

The [finite-domain check](../src/solver/matching.rs) starts with a
common base from the explicit lower bounds. `words_eq` and
`mem_residual` translate signed bounds, holes and occupied values into
the one-based positions used by [DynamicReplay](DynamicReplay.lean).
Bit zero denotes the base, including when the base is zero.
`packed_eq` equates the scan of union and unique bits with `support`
on the ascending union. `forced` identifies the unique original owner
and proves the decoded value fits the supplied machine limit.

`injection_safe` preserves every complete assignment. It allows a
shortage at the 65th exact row, but an earlier unavailable mask makes
this check decline. A failed matching search can propose any set of
values. `shortage` counts the original rows whose entire domains lie
in that set, including repeated masks at distinct wires. It rejects
only if the count strictly exceeds the number of proposed values.
An insufficient proposal leaves the group unchanged.
`Complete.no_shortage` proves this test safe independently of how
the search produced the set. There is no assumption about the
owners or the traversal. The LF proof still uses the original
[list constructors](../src/core/constraints.no).

[Capacity.lean](Capacity.lean) interprets the hit and miss clauses of
[`limitCopies` and `atMost`](../src/core/constraints.no) on natural
values. `holds_iff` gives the bound on the multiplicity of each value.
At capacity one this is exactly the distinctness condition.
`AtMost.cut` in [DistinctSupport.lean](DistinctSupport.lean) counts
every occurrence, including repeated wires and equal pins. More than
`K * |S|` positions confined to a value set `S` rule out a solution.
At equality all other positions must avoid `S`.

`pin_count` relates singleton mask rows to the count of pins inside
the cut. `preserve` keeps each legal assignment through any sequence
of cuts, including overlaps. Each cut tests confinement on the original
masks and removes values from the current masks. The law assumes the
bundled relation, faithful extraction of the original positions and
valid domain bounds for the common window. It covers the value
semantics and packed mask operations. The [Rust projection and
updates](../src/solver/capacity.rs) remain implementation obligations.

[`Capacity.completion`](Capacity.lean) checks the [first-answer
proposal](../src/solver/completion.rs) for unbounded naturals. A partial
assignment leaves a list of distinct roots free. One shared assignment
gives those roots consecutive successors in scan order and preserves
every other value. The starting bound must cover all participating pins,
strict lower bounds and excluded literals. Every guard must name a
selected root. Under these assumptions the assignment satisfies all
lists and guards exactly when, in each list, no free root and no fixed
value occurs more often than its capacity. Repeated reads stay in their
original positions. The lemma assumes faithful extraction. It does
not establish LF replay or license an enumeration cutoff.

[CapacityTable.lean](CapacityTable.lean) handles a selected block of
finite domains. The selected occurrences may be any permutation of
a sublist of the original reads. Dropping one of two reads of a wire
weakens its demand. Dropping both leaves its domain untouched.
`Capacity.mapped` transports the same cut law through an injective
value map. The original window theorem uses the identity map.

`columns_iff` identifies the sorted union of the selected domains
after all original exclusions. Overlapping windows share one column
per value. A block supports at most 64 distinct values, regardless
of their magnitude. Exterior values receive distinct codes above 63, so a
pin contributes a singleton exactly in blocks containing it.
`Table.published` gives the exact change to each original membership
decision. `Table.preserve` carries an assignment through a whole block.
`Table.invariant` allows reordering the selected occurrences and pins,
and repeating or reordering the same set of cuts. Different cuts may
give different pruning.

The proof assumes that the [selected windows](../src/solver/coordinates.rs)
supply complete finite domains for the included occurrences. All
reads of a repeated ID share the same domain and value. Extracting
the windows, managing pooled integers and checking workspace limits
remain implementation obligations.

[PermutationCover.lean](PermutationCover.lean) uses the original wire
IDs and the missing values of each permutation group. `Ready` assumes
that the extracted table lists exactly the participating wires once.
Within each group the free wires are distinct, the pins are distinct
and in range, and the two counts add to its size in 1 through 64.
A wire can participate in several groups, including repeated groups.

`mem_rows` checks the intersection of missing-value masks for a wire.
`compressed` identifies the local column number with the number of
missing bits below the chosen value. The first block assigns columns
1 through the wire count in increasing ID order. Subsequent blocks
follow group order. `layout` shows the links on a row are distinct and
in range. `project_iff` says that a valuation solves all the groups
exactly when its projected rows cover each numeric column once.
`accept_iff` and `replay_ok` recover that valuation from returned rows
in any order and preserve the previous values of unrelated wires.

[ResourceCover.lean](ResourceCover.lean) extends the same matrix with
unit-capacity resources. Both `allDifferent` and [`atMost 1`](Capacity.lean)
require distinct values, including fixed pins. A resource can share
wires with several permutations and other resources. Its free wires
must already have primary columns. Repeating a wire or pin within
one resource violates distinctness.

`Projection.row_iff` intersects the original rows with unary domains
and all incident pin exclusions. A pin outside 1 through 64 cannot
collide with a permutation value. After these intersections,
`shared_iff` identifies the dates supported by at least two free members.
Only those dates get secondary columns, numbered in resource order and
by the count of lower set bits within each resource. An unused secondary
column is allowed. No pair of selected rows may share one.

`pure_iff` recovers the original permutation covering condition.
`Projection.project_iff` and `replay_ok` give both directions for the
represented constraints, assuming distinct pins and free IDs within
each resource. The [solver](../src/solver/cover.rs) checks these
conditions before suspension. It can propose a positive resource
assignment only for a fully represented store. The ordinary constructor
and proof checks still apply.

A projection may instead relax a mixed store by omitting scalar
guards. `Projection.reject` needs only that every joint solution
respects the retained domains, even when omitted goals share wires.
A cover alone cannot establish those omitted guards. These results
assume faithful extraction of the groups, pins and domain masks.
They do not assign decoder addresses or justify pruning an enumeration.

[CoverTrace.lean](CoverTrace.lean) checks a negative traversal against
the original matrix. Only an uncovered primary may start a branch.
`branch` derives the remaining alternatives by testing every column
of each candidate against the current path. At least one such row must
belong to each possible completion. Trying a row leaves the other
alternatives pending. Before resuming them the checker expects a
restoration event for that row. Closing a column requires that all its
alternatives have been discharged. `refuted` rules out a cover when
the checked stack empties. `unfinished` shows that a proper prefix
of a valid traversal still has obligations.

The [comparison](../tests/bench/cover.rs) checks actual rows, primary
headers and optional links against [Lean](PermutationCoverCases.lean).
It checks restored links and sizes against their saved state, validates
selected assignments and enumerates the small negative cases. On each
distinct matrix it tries every shorter search budget. All interrupted
traces must leave work pending. Production search emits no trace.
The proof applies to checked traces and does not verify every native
search or link update.

[Shared affine forms](../src/scalar/forms.rs) can sometimes rule out
two original equalities before direct search. The optional check must
preserve every assignment satisfying the original graph. It cannot add
a witness or change the coordinates that own one.

[ResidualBuilder.lean](ResidualBuilder.lean) starts with the empty
graph and follows the [builder](../src/scalar.rs) after call expansion.
A fresh ANF temporary follows its operands in the source node vector.
Wire allocation can use a different order. In `X+1`, the builder can
allocate the output before the literal. In either order the writer is
the first factor incident on its output, which differs from both inputs.
The inputs may coincide. Sharing reuses a wire across calls. A pre-bound
destination adds an obligation and leaves any earlier writer in place.
The proof takes expanded edits and the operand order from the front end.
Case pins leave the original graph intact.

[ResidualExpansion.lean](ResidualExpansion.lean) uses this first occurrence
to order producers. Picking the latest producer from
the [pending terms](ResidualBuffer.lean) coalesces both demands on its
output. A zero pair earns no credit. Only an opaque terminal uses a
signed coordinate in place of an original wire. The [credit
law](ResidualCredit.lean) bounds expansion by 64 units plus 48 per
distinct active writer. A coordinate walk draws on the remaining
component allowance without replenishing expansion.

[ResidualComparison.lean](ResidualComparison.lean) groups proportional
columns into one integer form. Two finite residual spans give an
inward-rounded interval test. With or without those spans, each row
still gives a divisibility condition. If the shared multipliers are
`k,l`, elimination gives a third condition. A root with coefficients
`u,v` in the two residuals contributes `l*u-k*v` once. Taking the gcd of
these combined coefficients can detect a contradiction even when the
separate strides are both one. For example, `X+Y+A=8` and `X+Y-A=7`
would give `2A=1`.

[ResidualWalk.lean](ResidualWalk.lean) checks a dense entry against the
original wire ID before using a cached label. A successful visit appends
nodes while preserving all earlier root addresses. The walk transports
signed links through singleton facts. The input bounds must cover each
original assignment. A failed arithmetic or credit check declines the
probe.

[ResidualCases.lean](ResidualCases.lean) keeps only a condition on the
selected residual terms, their dense label table and the unused
allowances. In `X+Y+6A=8` and `X+Y+6U+H=11`, the unbounded terms imply
`H = 3` modulo six. A current pin `D=4` with `D=6-H` refutes this case.
A later pin `H=3` passes this check. Planning sees supply counts. Each
call reads only its own validated pins, including through reflected
labels. Missing values, overflow or exhausted work leave the direct
search available. With no remaining coefficient the fixed part must
vanish exactly.

`Cases.batch_ok` starts from successful expanded builder edits, covering
bounds and a selected pair of original occurrences. It preserves every
original witness matching the current pins. Comparison and conditional
checks together spend at most 16 units per compacted column plus 32.
Including expansion and signed reads, the total stays within the
component allowance. An attempted conditional check consumes a call
even on refusal. Further calls have no conditional credit after the
declared count. These bounds concern modeled operations and debits.
Candidate selection, pin parsing and compiled runtime costs remain
outside this theorem.

[UnitEdge.lean](UnitEdge.lean) handles equality, addition or subtraction
with a known port, and multiplication by one. For `left = g(right)`,
it intersects the left cover with the transported right cover and
carries that intersection back through the inverse view. The two
results contain exactly the projections of pairs admitted by those
covers and that edge. A repeated wire requires a fixed point.
The proof checks the 64-bit rotation and reflection and clips signed
intervals to natural values. The conditional conclusions keep the
source gate and the assumptions used to establish the singleton.

[ProjectionUnion.lean](ProjectionUnion.lean) shows that any sort by
lower endpoint gives the same merged intervals, including ties.
[ProjectionMeet.lean](ProjectionMeet.lean) checks the two cursors
that intersect those images with the stored runs. `published` gives
the reduced conclusion under the original factors and live pins,
and the exact surviving candidates in their original order.
The final debit bounds each scan separately. Both scans can traverse
the same images. The sort supplies its actual comparison count.

[IntegerInput.lean](IntegerInput.lean) follows the
[language integer reader](../numbers/src/nat.rs). It updates
32-bit limbs in place in blocks of up to nine decimal digits.
The final carry extends the number only when nonzero. Nine is
the largest block whose scale fits in one limb. `token_eq`
includes the unsigned 64-bit fast path, the cached minus one,
signed zero and leading zeroes. It uses the standard parser's
contract for checked unsigned decimal strings. Every digit is
still charged independently of block size.

[BitTape.lean](BitTape.lean) reads a finite supply of 64-bit words,
most significant bit first. It accounts for cached bits and the
unread low bits of the current word. `below_iff` characterizes a
successful choice by zero or more rejected chunks followed by the
first in-range chunk, with the exact suffix left over. A singleton
consumes no bits. An incomplete draw needs more input.

[SlotBits.lean](SlotBits.lean) keeps that suffix across successive
choices. Every completed draw has a unique consumed prefix and retry
schedule. At a bound of `n`, each rejection has `2^width(n) - n`
possible codes. For fixed retry counts, every legal slot sequence has
the same number of distinct bit prefixes of the same length.
`publication_count` multiplies the checked affine completion count
by these factors, giving zero when replay fails. Equal weights use
independent fair bits. The [Rust comparison](TapeCases.lean) replays
the actual words and checks each slot, bit count and remaining word
state. Generator quality lies outside this result.

[LivePrefix.lean](LivePrefix.lean) models a different decision on
the search frontier. After a draw, which proper prefixes of its address
still intersect some live cylinder? For a prefix-free set of byte strings,
`choose_iff` gives the greatest such length from the two ordered
neighbors alone, with zero always available as a restart. It assumes
the map returns the last key at or before the path and the first key
after it.

[The decoder](../src/frontier.rs) uses this shortcut for local draws
without adaptive scores or diagnostics. `positive_decision` relates
the geometric maximum to a score test when a positive score implies
live support and the deepest candidate still has positive score.
A very small dyadic contribution can round to zero. In that case
`fallback_iff` justifies taking the deepest positive contribution
directly, provided each such contribution makes its score positive
and any other positive score comes from the next deeper level. The
last proper level includes the halved sum of the full-path contributions.
These results leave the floating-point operations and map implementation
as assumptions.

[AffineEndpoints.lean](AffineEndpoints.lean) checks a row whose argument
formulas and guard differences are affine. On any normalized collection
of legal runs, checking the first and last surviving assignments and
excluding each forbidden disequality root is equivalent to checking all
assignments. This covers natural ranges, pins and repeated fields too.
The compiler proves that its run splitter removed every such root, so
it only needs the two endpoint checks. If any residual is nonlinear,
the original [whole-span checks](SpanRows.lean) still apply to each run.

The [Rust path](../src/solver/line.rs) admits a narrower additive
fragment. It tests both surviving extrema against the original goals
and checks forbidden-root absence in the projected runs. Insufficient
arithmetic coverage leaves the ordinary walk available. A failed LF
check or typed-key mismatch during these probes aborts before a draw.

The first-answer law checks both legal endpoints, one witness per
reachable sign profile and the selected row. It assumes eligibility,
no `%inputs`, a count within the caller's limit and the same replay
decision for legal rows with the same signs. `reader_rank` derives
the last condition from the fixed-reader correspondence. This
covers decoded integer formulas. Production extraction of roots,
guards and evidence shapes still needs its own justification.

### Executable term checker

The same binary accepts `NO-TERM-1` and the corresponding instruction
stream. It reconstructs a proof body relative to the arguments and
objects in the plan. [Postfix.lean](Postfix.lean) stores a typing proof
with each intermediate entry and checks the final linear residual.
[Footprint.lean](Footprint.lean) proves that propagating resource sets
is equivalent to checking the remaining linear budget. [Stack.lean](Stack.lean)
then reconstructs the typed body from a sequence of stack transitions
carrying just types and sets. The proof requires disjoint use for
application, identical use for pairing and an empty argument set for
unrestricted application. It concerns the abstract operations. The
[field-level proof](StackSignals.lean) covers the additive per-slot
resource layout. Given a validated public opcode table, nonzero and
injective type identifiers, no wrap for small opcode counts, and the
field equations for each row, it produces a certificate accepted by the
postfix verifier. [Compact.lean](Compact.lean) proves the counter optimization
for arrow-only signatures. [Counters.lean](Counters.lean) decodes its
12-slot field equations. The mapping of Rust columns to the equations,
serialization, and Winterfell verification remain separate obligations.

[TermText.lean](TermText.lean) parses the supported signature, in reverse
argument order followed by the object declarations. Run the [shared
term tests](../tests/term_air.py) with the checker as the third argument
to compare both implementations.

```sh
python3 tests/term_air.py target/release/no proof/target/release/no-proof formal/.lake/build/bin/no-lean
```

This is independent verification of a disclosed witness. The proof of
correspondence to the Rust frontend remains open.
The theorem concerns decoded instructions and explicit signatures.
The checker treats object declarations as assumptions.

### Closing the executable term witness

[TermLink.lean](TermLink.lean) restores each discharged binder with the
declared grade. A linear binder removes a spent head slot. An erased or
unrestricted binder leaves the residual width unchanged. Both physical
trace models therefore give a closed derivation of the public implication
under the same assumptions as their stack theorems. When the signature
has external objects, that implication abstracts over the objects too.

[LinkedText.lean](LinkedText.lean) checks `--link-term GRAPH PLAN CODE`.
It requires the signature to contain only the explicit arguments, maps
the graph's named sorts to their table positions in the plan, then checks
the exact reconstructed syntax and type. See the [swap example](../PROOFS.md)
and [negative tests](../tests/core.py). An opaque proof of existence
does not disclose the instruction stream. These results do not connect
serialized Winterfell proof verification to the modeled row equations.

### Checking a candidate stream

`no-lean --candidates DIGESTS` reads up to 100,000 SHAKE outputs in
counter order, one 32-byte value per line written as 64 lowercase hex
digits in byte order. Each half is a little-endian integer. It returns
the first successful index (counting from one), the modulus and the
canonical root of order 2^128. Supply independently generated digests.
For integration, run

```sh
python3 tests/late.py target/release/no proof/target/release/no-replay formal/.lake/build/bin/no-lean
```

[Proth.lean](Proth.lean) proves the criterion for these candidates over
the naturals. [PrimeCheck.lean](PrimeCheck.lean) connects Montgomery
powering, repeated squaring and the final addition to that criterion.
It also derives the butterfly root condition for a field satisfying the
given encoding laws. Compiled Lean uses direct natural-number
remainders in the candidate test. `candidate_eq` proves agreement on
every input, including rejection and the precise root on success.
The selector tries the same pairs in order and charges the same
number of requests.

[PrimeField.lean](PrimeField.lean) constructs an
executable residue field from any proof of primality. It uses Euclidean
inversion and binary powering. A successful candidate test supplies the
modulus, nonzero two, and root certificates for half-domain widths up
to 2^127. Conversion to the four-limb Montgomery specification preserves
addition and multiplication, and decoding returns the canonical residue.
[Candidates.lean](Candidates.lean) proves that all
earlier pairs failed and that distinct accepted moduli are large and
pairwise coprime. `ring_evidence` then supplies these assumptions to the
comparison-free arithmetic link. [CandidateMask.lean](CandidateMask.lean)
proves the mask leaves exactly 124 bits and gives an explicit bijection
between 128-bit first words and pairs of candidate index and four discarded
bits. These proofs assume the right digest stream. Modeling SHAKE and
the byte encoding of the transcript and bounding actual retries are
separate obligations.

[Goldilocks.lean](Goldilocks.lean) fixes the early agreement field
at `p = 2^64 − 2^32 + 1`. It is separate from the late prime selected
for arithmetic projection. Lean checks 32 modular steps to obtain
`w = 7^(2^32 − 1) mod p`, then 31 squarings to verify
`w^(2^31) = −1 mod p`. The Proth criterion proves primality and the
exact order `2^32`. The residue encoding supplies a concrete field for
the FFT proofs. For `j ≤ 31`, `radix j` has order `2^(j+1)`.

[EarlyGeometry.lean](EarlyGeometry.lean) uses the least power of two
`n` strictly larger than `max(P,231)`. For `P < 2^30`, the fourfold
domain fits. Its shift `2^32−1` has order three and keeps the coset
disjoint from the trace roots. Multiplying by the trace generator
advances the outer domain by four positions and permutes it.
The inverse FFT gives public columns of degree below `n`, with exact
current and next values including wraparound. These results hold in
any field with the specified Goldilocks encoding. They imply no
challenge distribution or extension-field size.

### From scalar clauses to arithmetic gates

[Lowering.lean](Lowering.lean) starts with a resolved clause, after
inlining and assignment of wire indices. Its semantics makes subtraction
partial on naturals. In particular an underflow cannot pass as a
truncated zero. Repeated operands share a wire index. The theorem assumes
that the front end resolved all reads to declared slots.

[Triangle.lean](Triangle.lean) proves that an accepted completion exists
for two specified legs exactly when they satisfy the bounds, ordering and
Pythagorean equation in [the example](../examples/pythagoras.no). The only
possible pairs are (7,24) and (15,20). At width 256 a fixed record for
a different pair can satisfy the full-domain premises at at most two
distinct 254-bit primes. [The integration test](TrianglePlans.lean)
compares every slot, constant, operation and index of the actual export
to the theorem's compiled plan at all 32 widths. This is a check of one
program, with no general proof of parsing or inlining.

[Scalar.lean](Scalar.lean) adds a checked wire annotation to arithmetic
expressions. A prepared assignment passes exactly when all named
intermediates compute the given expressions and the normalized LF claim
is inhabited. `Scalar.validate` checks the address ranges, literal slots
and both directions of gate coverage. It does not require a particular
gate schedule or duplicate a shared obligation. The caller must supply
the intended annotated formula, including the input positions. Proving
the annotations agree with an arbitrary parsed source is separate.

[Judgment.lean](Judgment.lean) closes the logical end of the triangle
example. It models the normalized LF proposition for arbitrary ground
legs. In the impredicative core, the proposition is inhabited if and only
if the plan has an accepting record with those legs. Its computational
evidence is `decide`. The theorem assumes the stated normal form.
It does not prove the parser or evaluator preserves the source.

### Sampled arithmetic theorem

Start with [No.SampledTrace.invalid](SampledTrace.lean). It bounds the
number of characteristics admitting many accepting paths for a fixed
invalid assignment to a resolved program. See [the quantifiers](../SOUNDNESS.md#composing-the-counts)
before applying the theorem. For a concrete specialization,
`No.SampledTrace.triangle` rules out three such distinct characteristics
for any fixed wrong pair in the 256-bit example. Neither statement is an
acceptance theorem about an individual sampled transcript.

The proof passes through the following steps.

1. [Proximity](Proximity.lean) extracts agreement on every passing opposite
   pair when few paths fail and the folding challenges are regular.
2. [Combined](Combined.lean) includes checks of the mixed oracle at those
   same positions. [Batch](Batch.lean) removes each coefficient while
   preserving one common error set.
3. [Extraction](Extraction.lean) recovers the degree-bounded trace and
   proves it is independent of the outside challenge. Agreement at n
   distinct outside challenges implies the prescribed trace is valid.
4. [SampledTrace](SampledTrace.lean) uses the field encoding, exact side
   checks and ordered row coverage to obtain modular acceptance, then
   invokes the integer bound for a rejected record.

[EarlyAgreement](EarlyAgreement.lean) considers a separate sampled
table with arbitrary columns and equations. Each query uses the same
authenticated columns at both signs and their rotations. The verifier
computes the quotients from those readings. The initial mask column is
fixed before the weights. Soundness allows arbitrary mask values and
uses the same exceptional positions for the mask and all tests.
One batch tests each column
and its multiple by Xⁿ, fixing a unique polynomial of degree below n.
Equations using a rotated row have degree at most 2n−1 and test both
quotient terms. A local equation may have degree up to 3n−1 and use
only the unshifted quotient, provided its value is provably independent
of the rotated row. The `valid` theorem establishes every equation at
every n-th root of unity. The `fixed` theorem keeps the decoded early
columns unchanged across later extensions that agree on the committed
coset. These results assume the table was bound before mixing, regular
weights and clean folds, and acceptance on more than a 2⁻¹³⁴ fraction
of the ordered 512-query sequences. They do not authenticate a table
or establish validity from one observed proof.

[EarlyRun](EarlyRun.lean) counts exceptional weights and folds in
the same check. Each weight and fold challenge has conditional point
mass at most 1/N. N is separate from the field characteristic. The
prover fixes each layer before its challenge. The final 512 queries
are uniform ordered draws with replacement. With m weights, acceptance
above `(m*(lost n + 1) + 2*n)/N + 2⁻¹³⁴` forces the same fixed early
columns and valid equations. Here `lost n = 2*⌊2n/6⌋`. Count two
weights per column, two per rotated equation and one per local
equation. Authentication, hash sampling and retry costs are separate.

[FreshDraw.lean](FreshDraw.lean) applies the distinct-characteristic
bound to adaptive candidate queries. A list of equally likely tapes
represents one history. `Account.split` partitions that list, `fresh`
charges a local exception and `stop` requires all surviving tapes to be
safe. `candidates` assumes a conditional mass bound for the masked
index at each fresh draw. `Account.mixed` combines local bounds with
different denominators. See the [stage hypotheses](../SOUNDNESS.md#composing-the-counts)
for the remaining connection to the verifier.

[SingleRun.lean](SingleRun.lean) constructs the coverage tree for one
ideal full-layout verifier. `Run` fixes the outcome by candidate tests,
side comparisons, outside openings and the actual path equations.
`sound` derives regular weights and clean folds on surviving branches.
`uniform` gives an explicit bound using the minimum characteristic size.
It assumes the conditional laws and authenticated, prior-fixed oracles.
The executable verifier requires a separate implementation argument.

[GoldFri.readChecked](GoldFri.lean) reads the early cubic FRI prefix.
Given a public trace size and a 32-byte context, it derives each fold
challenge with a limit of 256 little-endian words, rejecting exhaustion.
The terminal constant precedes the 512 ordered query draws. The checker
authenticates the paired batches and checks every fold. It returns the
mixed rows and the unconsumed suffix. The `accepted` theorem connects
these rows to the oracles at root declaration under the recorded
[Merkle calls](GoldMerkle.lean) and safe history assumptions.
The caller still supplies the context, checks the composition at both
signs and checks the remaining batches through EOF. Given composition
agreement, `checked` recovers the sampled equations. This is a
deterministic replay result and supplies no draw law.

[GoldMix.readChecked](GoldMix.lean) checks the complete early proof
against a supplied arithmetic statement, late packet context and
table roots. It derives the 177 weights and the FRI context from
separate hash inputs. The [public polynomials](GoldPublic.lean) are
defined by interpolation. [GoldWindows](GoldWindows.lean) computes
the Lagrange basis with one batch inversion per coset. Four cached
[selector scans](GoldSelectors.lean) recover the five selectors and
eight carry corrections, including wraparound to row zero. Adjacent
digits share a carry by `adjust_eq`. The same masked equations apply
with zero reserve and no composition mask. The `checked` theorem
connects all 512 paired queries to the ordered [GoldRate](GoldRate.lean)
mixture under the recorded Merkle history assumptions. The caller
still has to derive the statement and context from the public plan
and late proof.

[GoldCompress](GoldCompress.lean) forms both weighted sums in one
traversal of a row's coefficient digits. The two inverse transforms
read the resulting pairs from a shared array. For `N` input rows and
public byte count `b`, [weight_bound](SimulationTables.lean) limits
the array to `min(b,N)` pairs and the work to `24 · min(b,N)` digit
requests. [fallback_free](SimulationTables.lean) proves that neither
transform requests any further digits, including on padding rows.
The bound excludes storage for the extended tables and the cost of
arithmetic within each digit.

[GoldWord](GoldWord.lean) represents a canonical Goldilocks residue
in one `UInt64`. Its addition, subtraction and multiplication decode
to the corresponding field operations. The base and cubic transforms
share a [strided traversal](FastExtend.lean) that computes each scaled
odd term once for both outputs. [GoldTransform.table_eq](GoldTransform.lean)
and [GoldExtend.transform_eq](GoldExtend.lean) recover the field arrays
for the same inputs and twiddles. [GoldMix.mixFast_eq](GoldMix.lean)
preserves the mixture on the same public inputs, including when the
accumulator scales by an embedded base element.

When the [prover](GoldPlainHelpers.lean) needs the whole table,
`GoldMix.tabulate_eq` justifies combining the 177 weights once per
coset. For trace size `N`, each pair `[v, x^N v]` with weights `a, b`
uses the single coefficient `a + x^N b`. This leaves 35 column and
59 rule contributions per row. The prover still draws all 177 weights
in the same order and adds the same mask.

[GoldLink.coherent](GoldLink.lean) starts from a successful
[byte verifier](GoldVerifier.lean) on a decoded public plan. It
identifies the canonical frame, recomputed pin and first passing
candidate. [GoldPaths](GoldPaths.lean) derives the two sampled checks
on the actual ordered query lists, including repeats. Plain files use
sixteen late weights. For padded files [GoldRotation](GoldRotation.lean)
derives the second coset, the nine additional weights and both point
exclusions. It uses the actual trace, mask and three rotated columns
at the recorded roots. The reduced claims determine the same early
request as the verifier. On safe histories the eight columns fixed by
the early root determine a source assignment and the exact comparison
scratch, with common answers across retries.

`GoldLink.sound` combines the semantic retry and Merkle log bounds for
all submitted files on one population. Its coverage premise connects
the concrete verifier reads to the [first-issuance history](GoldIssued.lean).
It requires a shared hash log and the conditional draw laws, including
discarded attempts. The theorem does not construct those histories from
a real hash function or prove correspondence to a Rust decoder.

[GoldFiles.sound](GoldFiles.lean) derives that coverage from one
[chronological experiment](GoldJournal.lean). The scheduler reserves
an untouched group of streams, decodes the challenges and branches on
the complete replies. Every BLAKE3 input contributes its first 32
bytes to the Merkle history, including inputs first read as longer
streams. Both projections start on the population **before** exposing
that group. A rejected sampler branch can finish without issuing a
challenge. The conditional laws apply at each successful first issue.

For every submitted file, [GoldReplay.required](GoldReplay.lean)
replays the verifier and computes the declarations, digest events
and keyed challenges to read back. Each challenge lookup uses the
engine, serialized input and scalar index. A release must also match
the original fixed semantic request and answer. This last equality
involves function-valued oracles and is an ideal hypothesis.
`GoldFiles.finite` derives the digest law in the finite product world.
The experiment still needs a supported schedule and the conditional
sampler laws for its decoders.

[GoldFirst.lean](GoldFirst.lean) records every SHAKE candidate through
the first successful counter, including earlier failed tests. The
outside-point key names all 128 possible rejection-sampler streams.
Both versions derive the point from the paired commitment. Padded
mode then rejects a hit on the rotated coset without another draw.

[GoldFirstDecode.lean](GoldFirstDecode.lean) supplies the journal
decoders for these first issues. The conditional byte laws apply
before any success test. Exhaustion and geometric refusals stay in
the population. On the successful branch, the outside denominator
is at least `2^253 − 1 − 5n` in plain mode and `2^253 − 1 − 9n` after
the extra padded-mode exclusion. The verifier verdict is never a
sampling condition.

[GoldScript.execution](GoldScript.lean) constructs both histories
and the submitted file list by running a deterministic program on
each finite ideal tape. The program chooses its next group from
previously observed streams. Its budget and decoder laws must hold
on every reached branch, including refusals. `binding` shows that
two submitted files sharing a stream and lane use exactly the same
role, request and answer. [GoldPathDecode](GoldPathDecode.lean)
supplies the first-use decoders for both ordered path batches and
the early cubic fold. A refusal reveals the stream while preserving
the unused fold budget.

[GoldReaders.sound](GoldReaders.lean) gives the file bound for
scripts using the byte readers above, including the [177 early
weights](GoldWeightDecode.lean) and [late coefficients and
folds](GoldLateDecode.lean). In this theorem all conditional
sampling laws follow from the finite product experiment. Each
stream has at least 256 random 32-byte blocks and enough blocks
for the late rejection budget. The public source must parse,
and each reached branch must respect the fixed support, reader
geometry, first-use order and budgets. All submitted files must
pass the journal lookup check, including equality of the fixed
oracle interpretations. The proof does not translate arbitrary
observers of raw bytes to such scripts or replace the ideal
streams by a cryptographic hash.

[GoldOutsideRegistry.replay](GoldOutsideRegistry.lean) reproduces
the first late draw in both profiles from the 128 outside-point
streams. The descriptor uses public geometry, the prior early root
and the two late roots. In v3 the address uses the paired commitment
before absorption of the eight claims. The sampler records success
before the extra rotated-coset test. The reader charges one successful
outside draw. Refusals still expose the raw group.

After all three roots are declared, extending the Merkle history
preserves the draw. Successful replay supplies valid geometry and
lists the three declarations. A schedule must still fix the
descriptor and declare those roots before the group is revealed.

[GoldOuterRole.injective](GoldOuterRole.lean) distinguishes eleven
public wrapper formats by their serialized bytes. Widths and coordinate
metadata are compared as encoded. [GoldOuterReplay](GoldOuterReplay.lean)
matches five wrapper digests to plain v1 and seven to padded v3.
The public source and compiled plan digests are inputs to this count.
The late context covers the full late proof in v1. In v3 it uses the
scalar prefix, replies and the digest of the final draw message.

[GoldOuterLinks.Linked.resolve](GoldOuterLinks.lean) recovers a typed
wrapper from the history preceding a monitored reference. It assumes
safe digest history and logged wrapper calls. A monitor can reserve
up to five direct references per wrapper. The partial inverse here
is a mathematical definition. All of its references are among the
contiguous 32-byte windows of the input.

[GoldLateParsed.lean](GoldLateParsed.lean) recovers each late
descriptor's stage from its message bytes in both accepted profiles.
For native weights, folds and paths, the [parser](GoldLateRoles.lean)
recovers the integer pin, modulus, shift, domain size, table digest and
claim. The fold prefix contains one complete root and challenge pair
per prior round. A final 32-byte word denotes a terminal scalar only
after the last round.

[GoldLateReferences.lean](GoldLateReferences.lean) selects at most two
32-byte digest windows per message. In the padded profile, every
outside counter references the paired binding and the integer pin.
The nine auxiliary draws reference just the paired binding. After
absorption of the eight claims the common weights, folds and paths
reference the resulting digest and the pin. The quotient draw references
only the resulting digest. [GoldLateWindows.lean](GoldLateWindows.lean)
proves these lists agree with the parsed fields. Ordering the digest
publications before the corresponding reads remains a separate condition.

[GoldTyped.sound](GoldTyped.lean) derives the journal lookup check
for a typed adversarial program. The program declares roots, opens
groups of streams and emits files. Its declarations and request
descriptors contain only finite data such as root bytes, public
geometry, claims and prior replies. The [registry](GoldRegistry.lean)
builds each semantic request at first issue from those data and the
Merkle history at that time. Later entries cannot change an oracle
fixed by a declared root.

The program must satisfy two conditions on each reached branch.
[Ready](GoldPolicy.lean) checks declared roots before reads, support,
first exposure, geometry and budgets. `Registered` requires the
submitted files' declarations, digest traffic and first-order
descriptors to be present. [GoldRelease.submit](GoldRelease.lean)
then proves agreement of all typed requests and answers, including
repeated reads. No equality test on oracle functions is required
of this interface. The separate raw observer proof below permits
stream reads without any prior registration.

[GoldZero.sound](GoldZero.lean) removes the candidate receipts for
the two released profiles. With projection cap zero, the exceptional
set of certified characteristics is empty for a false record. The
verifier still checks the actual selector and the first successful
counter. SHAKE calls can be ordinary observations. Coverage of the
other requests is needed only on safe digest histories.

[GoldWatch.sound](GoldWatch.lean) reserves roots and digest references
before exposing each stream group. The instrumented program emits
the same files. On safe histories, [GoldPublication](GoldPublication.lean)
locates any eventually logged preimage of a reserved value strictly
before that group, even through a chain of digest references.
[GoldReferences.sound](GoldReferences.lean) combines the early,
late and wrapper parsers. With D BLAKE3 inputs, R explicit declarations
and H roots referenced by the typed requests, the declaration budget
is at most `R + H + 5*D`. The proof still requires matching typed
requests once those preimages are available.

[GoldRaw.every_program](GoldRaw.lean) handles any finite adaptive
byte observer in the ideal product world. Internally it reserves
the first 32 bytes even for a short request. The observer receives
the exact requested prefix and preserves its return value. With Q
calls, except on a fraction at most

```
(5*Q² + 3*Q*(Q−1)/2) / 2^256,
```

[GoldOrigin.resolve](GoldOrigin.lean) recovers the mode, selector pin,
nonce, early root, trace root and mask root from a sampled BLAKE3
input and the journal strictly before its first exposure. This covers
both profiles and any successful verifier replay for which the public
wrapper and early FRI context inputs also occur in the raw call list.
Their order is unrestricted. [GoldPreview.first](GoldPreview.lean)
can also use the recovered pin to obtain the full SHAKE selection
before exposing the BLAKE3 input. The observer's return value is
unchanged.

[GoldOutsideRecovery.from_prefix](GoldOutsideRecovery.lean) reconstructs
the outside-point request in either profile. It uses the recovered
frame, the full selector result including its counter and witness,
and any one of the 128 serialized counter inputs. Each input names
the same ordered group of distinct streams. Listing one request in
the native manifest covers all 128 streams, even for a zero-length
read. The proof assumes the selector has already run and the
required wrapper preimages are available at the earlier log prefix.

[GoldShared.correct](GoldEndToEnd.lean) puts the executable writers,
readers and padded privacy experiment on one finite ideal XOF product
at fuel 256. Fix the decoded plan, submission program, prelude,
continuation and prior nonce list. The result gives an address set and
block count that work for every larger allocation. They are independent
of the assignment, signed width and query spelling. The
[extension lemma](GoldWriterExtension.lean) enlarges each protected
table to match the added streams. [GoldCorrect.raw_on](GoldCorrect.lean)
accounts for the completed verifier on the same larger product.

[GoldClaim.Matches](GoldClaimQuery.lean) records the semantic link
between a source and its plan. Bare linked proof verification also
requires the source to carry no public marks. [Agrees.unpublished](GoldMarks.lean)
recovers a successful parse with no marked argument positions and no
named public bindings. [GoldVerifierInput.marked](GoldVerifierInput.lean)
refuses marked linked queries before reading proof bytes. Use the
public statement reader to check the marked values. Exact replay can
still check the full assignment or a reconstructed boundary at the
original pin, as shown by [Matches.replay](GoldMarks.lean).

[GoldClaim.union](GoldClaim.lean) covers false signed and unsigned
queries in one event per mode. `Agrees.exact` identifies true claims
with the existence of checked inputs. For each supported writer the
[plain](GoldShared.lean) and [padded](GoldSharedPadded.lean) conclusions
bound failure to produce a file accepted for the query. The padded
experiment retains both programs’ logs and appends verification.
It uses [SimulationDemand.run](SimulationDemand.lean) on the writer’s
allocation. Equality of event probabilities preserves the privacy
bound, and every simulated view still admits a coherent replay.
[GoldPaddedRate.streamed](GoldPaddedReadRate.lean) counts the same
failures among these complete views. `GoldShared.simulated_rate`
then bounds the chance of no accepted simulated file by the sum of
the honest failure bound and the privacy error. The result includes
refusals. It does not estimate the runtime of sampling the ideal world.

[GoldWire.correct](GoldBytes.lean) transfers these bounds to the
[writer input steps](GoldWriterInput.lean) and [byte reader](GoldVerifierInput.lean).
For each mode the false-acceptance event includes plan-only checks
and both query formats. `GoldWire.bounded` also accepts explicit query
budgets. The proof transports each submitted packet or complete CRT
stream to a byte array. [GoldWire.replay](GoldTransport.lean) preserves
the ordered observation list, including every refusal and the verifier
decision, on the same padded product.

[ReadLimit](ReadLimit.lean) supplies the bounded read loop for LF source
files and [projection streams](BoundedRead.lean). For primitive reads
that return a prefix, advance by its length
and report zero only at EOF, `readUpTo_ok` recovers the exact prefix
and remaining cursor. `verifier` identifies the verdict with the CRT
reader and `accepted_end` proves exhaustion on acceptance. `issue_ok`
identifies the writer result and distinguishes short entropy from a
normal refusal. For a padded job, `padded_cases` identifies the exact
unread suffix returned by the semantic writer on success. A short
read exhausts the supplied tape before the byte limit. A refusal
can leave bytes unread and entails failure on the capped prefix only.
Under the XOF law, `padded_suffix` lets the semantic writer replace
the unused suffix of a successful run by any bytes and return those
bytes unchanged with the same proof. These results assume no primitive
I/O errors. The OS read implementation and entropy law remain external.

[GoldValues.encoded](GoldValues.lean) gives every checked assignment a
full UTF-8 `$values` line. The header and final LF take eight bytes.
At most 4,096 input cells use at most 155 decimal digits each, plus
one space. The resulting 638,984-byte upper bound fits the 1 MiB
limit. Any other accepted spelling of those cells gives the same
[writer job](GoldProducer.lean). Signed assignments use the natural
cells of the signed plan.

Decoding the plan establishes its 256 KiB input bound. A linked source
file has its own 256 KiB limit. `GoldWire.signed` derives that limit
from an accepted signed declaration. The natural source case retains
the explicit size check. `GoldWire.too_long` proves that an oversized
source fails at the reader boundary.

For [linear applications](#linear-applications-from-the-source-alone),
[GoldSpine.plan_text](GoldSpine.lean) recovers exactly `--spine-plan`
from the UTF-8 source. [GoldSpine.read_eq](GoldSpineSound.lean)
identifies the source-only verdict with `GoldWire.read` on those
plan bytes. Fix the source, mode and observer before sampling.
`GoldSpine.sound` bounds acceptance without `Established`, which
requires a checked assignment to the compiled tape and
[Program.Valid](Applications.lean) for the evidence it reconstructs.

`Established.inhabited` states the judgment using just the parsed
header. Core treats globals as unrestricted and checks
`Quantitative.verify` with empty initial and final linear contexts.
`Core.Has` types the erasure. The mixed branch normalizes the selected
declarations and goal, including any chosen projections. It gives
`Index.verify`, `Index.holds` under every `Index.Valid` interpretation
and an empty final usage state. Neither judgment establishes
consistency of the signature or identifies a prover’s graph.

[GoldSpine.projected](GoldSpineProducer.lean) links a successful
graph projection to the exact writer assignment. With coherent XOF
replies, `issued` proves that every proof the writer returns for
these inputs passes the source-only reader. `Projection.plain` and
`Projection.padded` give sufficient draw conditions for issuance on
admitted plans. The
[availability bounds](../SOUNDNESS.md#lf-inhabitation-from-the-source-alone)
include refusals and apply separately to each successful projection
on a common ideal pool. They leave planner completeness open.

[PublicGold.correct](PublicGold.lean) starts from the original plan,
a natural or signed source and an explicit case file. The case can
contain displayed arguments and, for a natural query, named local
values. The [statement reader](PublicStatement.lean) derives the specialized
plan before any oracle draw. The verifier derives it independently
of the proof. For an exported plan, `PublicGold.source` equates
satisfaction of the original query with those public arguments to
existence of a successful assignment conversion for that plan.

[Propagation](PublicPropagate.lean) follows equalities in both directions
and computes sums and products with known operands. The driver replaces
each derived public wire with a literal. The [reduction](PublicReduce.lean)
checks gates whose wires are all public and keeps every other gate in
order. `PublicStatement.projected` proves that projecting the assignment
preserves the original physical wires as a prefix, including when
publication adds arithmetic. `PublicStatement.restored` recovers a
checked original assignment matching the supplied public values.

When no equation remains, the driver checks the case exactly and refuses
any proof submission. Any unconstrained variables can take zero.
Otherwise the reduced plan and its comparison expansion must fit
their respective readers. For one fixed derived plan,
`Fixed.receivers` bounds false acceptance in either mode. `Fixed.plain`
and `Fixed.padded` transfer availability to the enabled writers.
The padded result includes the same observation and simulation
bounds for the remaining private inputs.
Choosing new claims after oracle calls falls outside this theorem.

[PublicDisclosure.correct](PublicDisclosure.lean) follows the case file
from [publication](PublicPublish.lean) through specialization to the
padded byte writer and the public-case verifier. The record may
determine the case. For example, marking the square of a private sum
can disclose `score=49` for both `1 6` and `2 5`. The experiment fixes
that canonical UTF-8 line, including its final LF, before drawing a
suite or proof tape and before running either observer. It compares
all records publishing those exact bytes on the same original plan
and query. The two private records and their projected assignments
are excluded from the observation.

For an admitted residual plan, `PublicDisclosure.common` uses one
sufficiently large ideal suite allocation and one simulator for all
those inputs. The visible output includes the case and plan bytes,
both chronological call logs and results, the optional proof, and
the verifier decision. Every attempt counts, including refusal.
With `Q` prelude calls, `N` later probe calls and `h` prior nonces,
write `ε = 3·2^254/2^512 + (Q + N + 23,212,055 + h + 3)/2^256`.
The reader and audit get an allowance of 23,212,055 calls.
The probability of any event differs by at most `2ε` between
two such records.
The bound against the finite byte simulator is `ε + 2/2^256` for
each record. The tighter pairwise bound uses the common ideal
conditional draws directly. The writer retains the [padded
availability bound](GoldPaddedRate.lean). The probability of no
accepted simulated file is at most that bound plus `ε + 2/2^256`.

The statement assumes the same observer programs and nonce history,
an ideal suite distribution, independent uniform random bytes and
faithful byte transport. The proof covers one attempt. It makes no
claim about timing, OS randomness or concrete hash security.

[GoldCorrect.raw](GoldCorrect.lean) bounds acceptance by the actual
Lean byte verifier [GoldCRTReader.verify](GoldCRTReader.lean) for
**any finite adaptive byte observer**. Its input is the plan selected by
[arithmetic admission](#lowering-wide-arithmetic). Fix such a plan for
which `Record.check` rejects every assignment. One tape counts
once if any offered file passes. The fraction of such tapes is at most

```
Q / 2^134 + (Q*G + 3*Q*(Q−1)/2) / 2^256.
```

Q bounds all calls in the completed program, including repeats,
failed attempts, verification and audit. G bounds the sum over
BLAKE3 calls of `max(input_length − 31, 0)`, the number of contiguous
32-byte input windows. The bounds must hold across the experiment.
`GoldCorrect.every_observer` supplies conservative budgets from the
program's finite manifest. The product world gives every supported
stream at least 256 random 32-byte blocks, enough for the rejection
budget and every observable prefix. No typed schedule or replay
certificate is required from the observer.

The [single-file](GoldFinish.lean) and [batch](GoldCRTFinish.lean)
programs append verifier and audit calls to every submission. This
supplies the wrapper inputs, declarations and sampled reads used
by the proof. For each call position [GoldCell.count](GoldCell.lean)
fixes the streams outside the first-use group. An outside sampler
owns all 128 counter streams. The early vector owns all 177 weights.
On each resulting population, [role coherence](GoldRoleCoherence.lean)
and [root stability](GoldFreeze.lean) fix a common interpretation for
every successful completion using that group. [GoldPosition](GoldPosition.lean)
charges the entire population, including refusals, before summing
over positions. [GoldRawRate](GoldRawRate.lean) proves that one ordered
path batch dominates every group cost in the supported dimensions.

[GoldRawSound.sound](GoldRawSound.lean) and
[GoldCRTRaw.verified](GoldCRTRaw.lean) also apply to satisfiable sources.
They bound the stronger failure event where an accepted file lacks
the required interpretation at its committed root. Zero-cap plans
use the single-packet verifier. A positive cap requires distinct
certified primes with a shared early root in plain mode. The padded
packet verifier requires cap zero on the selected plan. The
[admission step](#lowering-wide-arithmetic) can derive that plan from
a positive-cap input. There is no prime-selection error term.
These are ideal-stream theorems. Correspondence with Rust and
security of concrete hash functions remain separate questions.

[CheckedPaths.lean](CheckedPaths.lean) checks finite maps of opened rows.
For a fixed transcript and certified coset, `check_iff` equates the
coalesced fold and composition checks with every original path, including
both signs and the terminal scalar. `Matches.recovered` uses local digest
binding to justify each lookup. Given 512 jointly uniform 32-bit words,
`queries` derives `SingleRun.Queries` after masking. `dominated` permits
additional rejections, including malformed packets. The argument assumes
prior fixation and authenticated rows. It uses direct field powers and
division and does not verify the Rust code or the hash-derived draws.

[HonestFri.lean](HonestFri.lean) proves completeness for the byte verifier.
When all five trace polynomials have degree below n and satisfy the
gate constraint at the n trace roots, factoring out those roots gives
the degree bound for the quotient. The fifteen weighted terms preserve
the bound below 2n. For any matching fold challenges, one transcript
works for every sequence of 512 draws, including repeats. Its encoder
emits the five claims, later roots, terminal, scalar batches and table
in order. The proof requires the certified domain, an outside point,
canonical field conversion and 32-byte digests. Sampling those challenges
and implementing the prover in Rust remain separate obligations.

[BatchBytes.lean](BatchBytes.lean) reads the five opening claims, later
roots, terminal scalar, scalar batches and final five-column batch.
It checks canonical 32-byte little-endian cells and rejects trailing
bytes. For a prior transcript and table, `observed` turns an accepting
byte stream into the premise of `CheckedPaths.dominated`. It assumes
the supplied challenges and indices, field conversion, claims and local
binding for the observed Merkle calls and table commitment. It does
not verify the Rust implementation or derive the transcript from hashes.

[NativeFri.lean](NativeFri.lean) fills in the transcript for canonical
`NO-FRI-4` and `NO-FRI-5` statements. Given the integer root, certified
field selection and a standard BLAKE3 XOF, `sources` ties the parameters
to the proof prefix and the tagged oracle requests. `challenge_first`
accounts for skipped noncanonical draws. `status` reports `exhausted` if
the local limit on 32-byte blocks per challenge runs out. Rust continues
drawing in that case. Both try up to 128 outside points. `observed`
still requires prior fixation and local binding. The caller must verify
the selected candidate, plan, layout and expected five openings.

[NativeRefusal.lean](NativeRefusal.lean) bounds the chance that these
loops return an error after field selection. Assume that each reached
XOF prefix has the requested length and its new 32-byte block is
uniform on the tapes that reach it. With a certified modulus, the
inner draw exhausts a budget of `b` words with probability at most
`2⁻ᵇ`. For a parsed header at most a quarter of the remaining tapes
advance to the next outside counter. Across 128 counters, inner
exhaustion therefore costs at most `2 · 2⁻ᵇ` and exhausting all counters
costs at most `4⁻¹²⁸`. At the [runtime limit](../proof/lean/CheckProjection.lean)
of 256 words, `runtime` bounds any error from one `outsidePoint` call
by `3 · 2⁻²⁵⁶`. This estimate excludes field selection and the other
challenge calls. The conditional word laws remain assumptions.

[HonestRate.lean](HonestRate.lean) counts failures to produce an honest
accepted file for a fixed satisfying opening, in either layout. Fix one
strategy per possible selection before sampling. Within each selection
group, assume fresh blocks at the outside counters for each actual pin
and table. For the remaining calls, condition on reaching the request
position and address. The log includes the failing request and stops
there. With 256 words per challenge, the outside loop costs three units
of 2⁻²⁵⁶, mixing costs at most fifteen and folding costs at most fifteen.
Thus at most a 33 · 2⁻²⁵⁶ fraction of the selected tapes fail. `total`
adds the count with no selection separately. Given 32-byte SHAKE replies,
that event means all 100,000 candidate tests failed. Its mass is left
unbounded. The result assumes the declared source digest and XOF widths
and does not derive the conditional block laws from a concrete hash.

[NativeCharge.lean](NativeCharge.lean) uses those raw block laws to
charge exceptional replies at a fixed request in the global history.
`fold` prices one fold challenge. `mix_charge` prices all 15 coefficients
at the first exposure of any index, revealing each successful answer
before the next draw. `outside` accounts for all 128 counters, with
only eligible points able to yield a reply. Each charge keeps refusals
in the original population and counts only successful bad replies.
The field, request arguments and relevant earlier replies must be fixed
at issue. Reusing the same request across files supplies no new draw.

[NativeEntryCharge.lean](NativeEntryCharge.lean) applies the three
charges to optional cache entries. The mixing step assumes the earlier
outside reply is fixed, including a possible refusal. It proves that a
decoded row re-encodes to the exact bytes in the key. The fold step
derives its degree and domain conditions from the validated prefix and
the initial domain. Missing entries contribute no exceptional answer.

[CausalFri.lean](CausalFri.lean) fixes one honest folding strategy
before sampling any fold challenge. Every step commits its evaluation
vector, asks for the native challenge on the extended transcript, then
selects the next polynomial. `replay` proves that the native verifier
derives the same challenges. `complete` proves `NativeFri.readChecked`
accepts the resulting bytes using the 512 words decoded from the final
XOF response. This requires a valid degree-bounded trace, the domain
certificate, matching public inputs, successful sampling and the
requested output lengths. The strategy exists by polynomial division
and choice. Rust prover equivalence remains separate.

[EarlyComplete](EarlyComplete.lean) applies the same folding argument
to the early table. Assume valid degree-below-n columns on the trace
subgroup and their evaluations on the fourfold coset. For every choice
of batching coefficients, dividing each numerator by Xⁿ−1 gives the
required quotient degree on that coset. An initial mask polynomial
of degree below 2n keeps the resulting mixture at degree at most 2n−1. It admits an ordered folding strategy and a
transcript passing both signs of every query for every fold challenge
sequence of the prescribed length. `gold` uses the Goldilocks coset and
its row rotation from [EarlyGeometry](EarlyGeometry.lean). This proves
algebraic completeness, with no serialization or commitment claim.

[LinkedComplete.lean](LinkedComplete.lean) starts from a bounded record
that satisfies the integer plan. The full opening and the compact
payload reconstructed by `Boundary.roundtrip` both pin the same bytes.
In either layout the padded rows interpolate to a valid trace whose
five outside values agree with the resident verifier. A residual table
may have no active rows. `unsupported` covers the separate guard on
an empty expanded layout. `complete` commits the table before the outside
and mixing queries and fills in the scalar root afterward. With matching
text encodings, the stated capacity and digest lengths, successful field
selection, shift and sampling, `NativeProjection.verify` accepts the proof.

[FriSize.lean](FriSize.lean) counts the bytes emitted by `HonestFri.write`
for the current unmasked native format. Each distinct parent accounts
for at most two children including the absent siblings. With 512 draws,
each level therefore adds at most 1,024 blocks or the level width,
whichever is smaller. At extension size 2^17 the scalar batches cost
at most 37,884 blocks, the five-column batch 12,288 and the prefix 21.
That totals 1,606,176 bytes. A parsed `NO-NAT-1` plan has at most 16,384
gates, so either layout fits in 15 folds and 1,311,232 bytes. Both
bounds fit the 2 MiB limit in the [Rust](../proof/src/opening.rs) and
[Lean](../proof/lean/CheckProjection.lean) drivers.

[NativeHeader.lean](NativeHeader.lean) constructs the missing text
and shift. The canonical statement uses decimal counts, lowercase
hexadecimal roots and literal colons. Both statement formats roundtrip
through the native parser. The shift search examines more distinct
field elements than the degree of its exclusion polynomial, so one
candidate succeeds. `complete` supplies the shift and statement, derives
the trace capacity from plan parsing and proves that the accepted proof
fits the file limit. Field selection and challenge sampling remain
explicit conditions.

The default [residual trace](../PROOFS.md#standalone-fri-openings)
applies this argument on the rows left after removing the first-use
affine definitions. The exact omitted equations and the original bounds
remain obligations. [Residual](Residual.lean) relates the reduced table
and side checks to the full gate list. The reduced domain has its own
interpolation and degree hypotheses. An omitted definition still
propagates weights from later uses in the [reverse sweep](ResidualSweep.lean).

[AffinePartition.lean](AffinePartition.lean) lets a public predicate on
destination addresses choose which eligible definitions to omit. A
declined equation stays in its original position and its result becomes
a boundary input. Later occurrences stay in the trace. For a bounded
reconstruction, checking the residual gates is equivalent to checking
the original plan. The reverse request reads only retained variables.
Slot bounds and payload authentication are separate obligations.

[ResidualCore.lean](ResidualCore.lean) transfers the one-run bound using
the exact omitted equations and the original slot bounds. `prepared`
recovers the matching record from accepted residual preparation.
`table` constructs its prescribed rows and proves that the resident
evaluation gives all five expected openings.
[`compiled`](ResidualRun.lean) handles the comparison plan of a decoded
and certified scalar query. `triangle`
handles the normalized LF judgment for the two input legs. All use
the same prior fixation, authentication and conditional sampling
assumptions as the full-layout game.

[Retry.lean](Retry.lean) permits interleaving, aborting and reusing
attempts across commitments. `coverage` proves that any accepting
chain for a false record contains an exceptional cached reply. `sound`
and `residual` use separate prior limits on candidate pairs, outside
draws, mixing prefixes, folds and query vectors. The first request
for a mixing index pays for all fifteen coordinates. See the
[conditional laws and address assumptions](../SOUNDNESS.md#adaptive-retries-across-commitments).

[NativeAddress.lean](NativeAddress.lean) identifies the serialized
requests made by candidate selection and successful transcript reads.
`injective` recovers their fields from the request bytes. Fold and path
requests share a tag. The encoded domain size determines how many
root and challenge pairs precede the terminal cell. `key_eq` gives a
natural-number key for each retry group, combining the outside counters
and grouping the fifteen weights separately. These equalities do not
identify hidden rows, establish prior fixation or imply a sampling law.

[NativeOwnership.lean](NativeOwnership.lean) classifies an input by
engine and canonical bytes, before any reply. It recognizes every u32
candidate frame and applies the native domain size limits to field
requests. Distinct groups have disjoint input lists without repetitions.
At completed steps, `Complete` ties each recognized input's reservation
to its group. When reserving a new group, `fresh_at` proves the next
input remains unread after the earlier reservations. Including the
outside and weight prerequisites, a terminal request can require up to
144 BLAKE3 inputs. Candidate scans and declarations cost separately.
These are deterministic facts about the inputs to the normalizer.

[NativeDraw.lean](NativeDraw.lean) derives the candidate and path laws
for a fresh request from conditional uniformity of the raw XOF response.
It uses 32 SHAKE256 bytes at a candidate address and 2,048 BLAKE3 bytes
at a path address. `same_reply` shows that checked files using the same
path key and field select the same ordered starts on that tape.
`path_charge` retains all tapes in the denominator, including refusals.
This leaves the raw conditional law and the other retry stages as premises.

[NativeExposure.lean](NativeExposure.lean) derives the typed reply
cache from serialized address groups, the preceding opening history
and earlier Merkle declarations. `later` recovers all four field stages
from logged fold and terminal requests and their prerequisites. See
the [order and coverage assumptions](../SOUNDNESS.md#deriving-cache-entries-from-grouped-requests).

[NativeSearch.lean](NativeSearch.lean) applies the raw byte and word
laws at each adaptive exposure. The five prior budgets count every
first request, even when sampling fails. `witness` connects a false
file to an exceptional issued reply on safe commitment histories.
`sound` combines these counts with both fixation terms for the
[executable verifier](../SOUNDNESS.md#adaptive-search-with-raw-replies-and-refusals).

[NativeHistory.lean](NativeHistory.lean) derives constancy of earlier
selection, outside and mixing results from the grouped request order
and earlier replies. The raw law for each new group omits those
constancy hypotheses. Inconsistent field scopes cannot produce a typed
entry, and identical streams preserve sampler refusals.

[NativeJournal.lean](NativeJournal.lean) records root declarations,
fresh digest and candidate inputs, group exposures and observer reads.
[NativeJoint.lean](NativeJoint.lean) projects that one execution into
the three histories used by the verifier bound. `repeat_read` preserves
shared XOF prefixes. `budget` counts the BLAKE3 inputs of entire groups
even on refusal. See the [normalization and raw sampling assumptions](../SOUNDNESS.md#one-chronological-oracle-history).

[NativeCalls.lean](NativeCalls.lean) collects the selector and FRI
transcript requests in execution order, with engine, exact input, output
width and reply. Erasing the trace preserves success and failure.
`Program.play` rejects missing, extra or out-of-order requests. Any
suite agreeing on every recorded reply reproduces the trace and result.
`counters` and `groups` connect actual requests to file coverage.
Root declarations must already precede exposure in the joint journal.
The trace cannot establish the timing of earlier observer requests.

[NativeBatchCalls.lean](NativeBatchCalls.lean) lifts Merkle operations
into the same byte-call interpreter. Each request checks the 32-byte
reply width. `simulation` preserves both the chronological log and
the batch result. The arithmetic verdict uses the existing path checker.

[NativeFile.lean](NativeFile.lean) runs one instrumented check from plan
bytes through the opening link. Under the 32-byte digest interface,
`erase` preserves the Boolean verdict even on early failures. On
acceptance, `coverage` recovers the two file-read premises from a
consistent, group-complete journal serving the requests. Declarations
come from the prefix preceding the terminal exposure.

[NativeNormalize.run](NativeNormalize.lean) expands any adaptive
`NativeCalls.Program` on one prefix-consistent suite. It inserts the
candidate scan, root declarations, missing prerequisite groups and
digest reservations before returning each requested prefix. Erasure
gives the original chronological replies and result. `served` supplies
the read and answer conditions for each original entry. The deterministic
history alone cannot establish the conditional sampling laws required
for a `NativeJoint.Execution` across tapes.

[NativeRaw.lean](NativeRaw.lean) conditions on filters determined by
other streams and the earlier blocks of the current stream. `Laws.field`
derives the retry and refusal laws, partitioning by the actual replies.
[NativeLift.execution](NativeLift.lean) applies these laws to the
normalized program across all tapes. The input list covers every possible
reply of the requested length, including branches that stop early.
The request bound holds on every tape. See the
[conditional experiment](../SOUNDNESS.md#from-byte-requests-to-a-joint-execution).

[NativeWorld.laws](NativeWorld.lean) constructs a nonempty finite model
of [NativeRaw.Laws](NativeRaw.lean) for any fixed finite input list and
fuel. Choose a block horizon covering both verifier fuel and the longest
observer request rounded up to 32-byte blocks. Each supported engine and
message gets `max horizon 64` independent blocks, followed by zeros.
Unsupported streams are zero. Repeated reads share prefixes. A filter
may see every other stream and all earlier blocks of this one.
`laws_of_le` permits a smaller verifier budget. Before any part of a
stream is revealed, `uniform` applies to every prefix up to the horizon,
including partial blocks. This symbolic product makes no claim about
concrete hash implementations.

[NativeReplay.lean](NativeReplay.lean) runs the instrumented file
program using only replies in a joint journal. Missing calls or an
absent FRI group return `none`. Completed checks return `some false` or
`some true` in agreement with the ordinary verifier. `sound` and
`relation` derive file and source bounds for those completed checks
without separate per-file read assumptions. See the [execution scope](../SOUNDNESS.md#completed-native-file-checks).

[NativeDriver.lean](NativeDriver.lean) interleaves observer requests
and actual file submissions. It can branch on every answer or verdict.
`erase` preserves the ordinary sequence of submissions and Boolean
results. `execute` and `replay` preserve the results when a complete
journal is extended. `completed` proves that every reached submission
remains available for the [adaptive bound](../SOUNDNESS.md#adaptive-file-submissions).

[NativeManifest.finite](NativeManifest.lean) bounds the addresses,
request count and reply widths of every fixed observer before sampling.
[NativeIdeal.driver](NativeIdeal.lean) proves both false-file and
false-answer bounds in the resulting nonempty finite ideal experiment.
`sound` and `relation` allow a tighter prior call budget. The
[ideal-world theorem](../SOUNDNESS.md#finite-ideal-experiment-for-every-driver)
uses no external log or sampling hypotheses.

[NativeCost.file_count](NativeCost.lean) bounds the number of actual
hash requests made by the Lean file program, including on rejected
inputs. `Certified` bounds observer requests and submissions on every
branch. `budget` converts these limits into the byte-call cap used by
`NativeIdeal`. See the [explicit ideal rates](../SOUNDNESS.md#explicit-call-budget-at-fuel-256).

[NativeRelation.lean](NativeRelation.lean) links the public opening to
one transparent natural-number family and one query accepted by
[SourceText](SourceText.lean). It checks the public wire annotations
and gate coverage against the supplied plan. The answer comes from
the opened declarations in query order. Equivalent family names or
binder spellings can share a plan and proof. The commitment covers
the plan bytes, so this check does not authenticate the source text.

For [pythagoras.no](../examples/pythagoras.no), the answer for legs
7 and 24 is `%check decide : (triple 7 24 25)`. The corresponding
judgment is `Core.Has [] .decide (Judgment.triple 7 24 25)`.
`Public.iff_ground` fixes the actual opened values and parsed query.
`compact` derives the judgment directly after exact reconstruction.
For a full record the displayed claim still depends on sampling.
`rejected` shows a wrong claim requires an accepted false assignment.
`sound` therefore uses the same bound as `NativeSearch.sound`, including
its ideal raw sampling, global history and coverage assumptions. The
bound covers all supported sources for the fixed public plan and
layout. It gives no unconditional proof from a sampled transcript.

The integer and field passes use different input vectors. Compact replay
reconstructs every fresh destination, including a product of private
wires. The affine tape takes the supplied words followed by those
reconstructed products in declaration order. [ExactSweep.affine_opening](ExactSweep.lean)
proves that a checked integer replay and this buffer suffice to open each
column of the original residual trace under a checked field coloring.
The product rows keep their original order and multiplicity.

In a two-record opening the prover stops reconstructing previous
affine values after the last product with a changed integer result.
[ChangeCount.lean](ChangeCount.lean) relates that count to the compact
suffix under the permutation from declaration to gate order.
[SparseSweep.lean](SparseSweep.lean) checks the stopping point and
scratch writes using the same slot certificate as the reverse sweep.
A changed integer consumes the counter even when its field projection
agrees. Only a changed projection emits a note. The reverse cursor
matches notes by original gate index, including gaps left by comparisons.

[CorrectionCheck.lean](CorrectionCheck.lean) replaces the prior record
premise with a check on retained product lines. Each entry must match
one fresh nonlinear gate and predict its output from the current operand
slots. The gate IDs must increase. Any ordered subset of an accepted log
is sufficient, including the empty log. The ordinary contraction handles
the omitted products. `reuse` proves the weighted result and exhaustion
of both scratch and notes for a checked current assignment, in one field.

[CorrectionRepair.lean](CorrectionRepair.lean) first rejects duplicate,
conflicting, decreasing and foreign keys. On a well-formed list it
retains each line that still predicts its product and reports every
stale one. The retained list contains every usable subsequence in its
original order. Its reverse consumption has the same result as a fresh
sweep, even if every line had to be dropped.

[CurrentSweep.lean](CurrentSweep.lean) exposes the current row from
physical slots after filling fresh compact inputs and computing any
affine destination. A consumer sees the same values as a gather from
the accepted assignment whenever it depends only on that row's reads.
Both the sparse update and column extraction use this fold. The full
current pass and the shorter previous pass share the same ownership
proof. The previous buffer tracks only omitted affine destinations.

[FreeList.lean](FreeList.lean) implements one allocator for the field
and integer passes. It assigns every wire starting at an event before
retiring any wire at its final observation. The order of first occurrences
within a row fixes the order of allocation and release. Live and free
addresses partition the allocated range. Each increase in the peak
therefore witnesses a simultaneous demand for that many slots.

[FieldAllocation.lean](FieldAllocation.lean) starts each wire on its
first arithmetic row. A single row can introduce three wires, and a
repeated operand starts once. A comparison that emits no row advances
the gate index without changing ownership. For every decoded plan the
generated slots pass the reverse ownership check and use the minimum
storage for this row order. The bridge checks the first-use indices,
unused sentinels and slot vector against Rust.

[SlotPeak.lean](SlotPeak.lean) checks a lower bound separately from the
safety of a coloring. Each wire in a witness has a ring read on each
side of the same gate, with both sides inclusive. Every checked coloring
assigns distinct slots to these wires. A matching peak therefore proves
minimum physical adjoint storage among checked colorings of this schedule.
The Rust test constructs witnesses without changing the tape format.

[RecordLimbs.lean](RecordLimbs.lean) instantiates the exact traversal
with the [bounded record arithmetic](../proof/src/record.rs). A decoded
plan has 1 to 32 little-endian digits per wire. Each digit occupies the
low 16 bits of a `UInt64`. Multiplication accumulates full rows before
propagating carries. At most 32 products of 16-bit digits and one carry
of at most `32 × 65535` fit each cell without wrapping. After the low
digits have been normalized, any nonzero cell in the remaining suffix
means overflow, including an unpropagated high product. The proof covers
both writing new destinations and checking existing ones. Equal-width
digit vectors agree exactly when their values do. [LimbOrder.lean](LimbOrder.lean)
proves the common high-digit-first comparison law for these fixed
widths and for variable-width answer keys free of high zero digits.

Replay stores generated words in a flat array of `peak × n` cells.
For a physical slot `s`, both reading and copying use the interval
`[s × n, (s + 1) × n)`. The plan decoder checks at most 4,096 wires,
so checked scratch never needs more than 131,072 cells. A copy replaces
every digit of that slot and preserves every other slot. The proof
compares this memory with the natural-valued scratch of
[ExactSweep.lean](ExactSweep.lean) after every event. Reusing an address
cannot pick up high digits from its previous owner.

[RecordInputs.lean](RecordInputs.lean) assigns permanent addresses from
the original declarations and the two sets of generated destinations.
Literal words occupy a separate array, with one address per declaration
even when values repeat. The private array starts with the transmitted
words. The affine pass appends the reconstructed nonlinear results in
declaration order. The opening pass obtains these results from scratch.
For either pass, `Inputs.from_full` proves that each retained read gives
the digits at its original position in the full record. The bound on
each slice follows from its exact length and the packed array size.
The raw array check in `Pending::new` requires exactly `n` limbs per
transmitted word, each less than 65,536. For a decoded width these
conditions characterize a unique vector of bounded natural numbers.

[RecordBytes.lean](RecordBytes.lean) starts with statement text and an
input byte array. `compactBytes_iff` runs the decoder and exact allocator
before replay. It needs no slot assignment or certificate from the
caller. `framed_payload_iff` characterizes acceptance
after Lean's UTF-8 decoder. The decoded text consists of `$boundary`,
one literal space before each accepted token, and at most one final LF.
[BoundaryText.lean](BoundaryText.lean) proves both directions for the
field splitter shared with the graph reader.

[DecimalDigits.lean](DecimalDigits.lean) supplies the common byte
and carry laws for record cells and language integers. The UTF-8
bytes are all ASCII digits exactly when each character is a decimal
digit accepted by Lean. For a nonempty token of at most 160 bytes,
[DecimalBlocks.lean](DecimalBlocks.lean) takes blocks of 14 digits
from the left.
Each block of length `k`, including a short last block, multiplies the
current word by `10^k` and adds the block value. The initial and propagated
carries are below `10^k`. Every 16-bit cell update fits in a `UInt64`.
A final carry rejects the word, and later digits cannot repair overflow.
`parse_eq` identifies the result with reading the unbounded integer one
digit at a time and checking its width.

A compact token may start with zero only when it has one byte. `shortest_iff` proves this
guard equivalent to canonical decimal spelling on accepted digit
strings. The parser sends its limbs directly to the packed input array.
`payload_iff` composes this path with all six gate checks and
little-endian byte emission. `framed_iff` identifies the result with
the bytes of an accepted full assignment in declaration order.
`framed_spelling` recovers the canonical line from its retained words.
The [file tests](../tests/judgment.py) compare Rust and Lean on the same
raw bytes, including malformed UTF-8.

[BoundaryWriter.lean](BoundaryWriter.lean) goes from an accepted full
record to the exact compact file with final LF, then replays that file
through `compactBytes`. Each 16-bit limb fits five decimal digits. At
most 32 limbs suffice, so every retained word fits the 160-digit reader.
`printed` proves that parsing the emitted decimal recovers the word.
[Ascii.lean](Ascii.lean) proves that Lean's UTF-8 definitions round-trip
every ASCII string, including this file. The proofs concern the Lean
definitions. Native library implementations and Rust compilation remain
outside their scope.

[PlanSchedule.lean](PlanSchedule.lean) proves that the opening scan
defines each generated wire before any gate or publication needs its
value. [ExactAllocation.lean](ExactAllocation.lean) reserves each new
destination before returning any slot to the free list. A square
returns an operand's slot once. A word whose last gate has passed
still occupies its slot until publication, and a later comparison
can extend its lifetime beyond publication.

The same free-list proof gives exact scratch its minimum size, with
zero slots exactly when the plan has no generated destinations.
[ExactCursor.publication](ExactCursor.lean) equates the number of gates
preceding each emission with the visitor's cursor. The cursor crosses
the first gate if one exists and advances through every definition
needed by the declaration prefix. With zero scratch slots it never
needs a second gate to publish a word. Validation still checks every
remaining gate. [SlotCases.lean](SlotCases.lean) compares both walks
with Rust and checks the order and gate of each retirement, including
releases after the last allocation.

[RevisionArena.lean](RevisionArena.lean) follows a staged edit by
its original declaration. The reader takes a literal from the plan,
a changed word from its proposal slot, and an unchanged word from its
prior slot. A supplied spelling can change even when no limbs move.
If recomputation produces unchanged digits, the previous spelling
survives. The same reader supplies the declaration-order bytes and
the forward and reverse sweeps in either layout.

[RevisionInput.lean](RevisionInput.lean) constructs the word batch from a
decoded plan and an ordered token list. A compact record supplies only
the private IDs outside the omission mask. Each omitted destination
enters its own slot in gate order, after both inputs are available.
A repeated operand uses that same address twice. Arithmetic must fit
the declared width. Later writes preserve every previous gate read
and its reuse decision.

[RevisionState.lean](RevisionState.lean) tracks checked words and a valid
prior across successful and failed proposals. `Session.conditions`
derives the `Prepared` and `Ready` hypotheses of the arena bridge.
[RevisionSkip.lean](RevisionSkip.lean) accounts for the omitted
calculation when both operands still agree with the prior.
[RevisionSparse.lean](RevisionSparse.lean) performs those skips, reuses
unchanged input spellings and stores only changed digits.
[RevisionFused.lean](RevisionFused.lean) reconstructs compact outputs
and checks supplied values in the original gate order. The resulting
updates, slot reads and publication agree with constructing every
definition afresh and then checking the complete assignment.
A cold success adopts the staged slots. A warm success preserves the
original addresses. A failed read, check or final verification retains
the entire snapshot.

[RevisionArenaCases.lean](RevisionArenaCases.lean) compares gate
occurrences with the [Rust observer](../proof/src/tape/revision_tests.rs).
An ordinary check can fail before a later product overflows. If the
order is reversed, the overflow can occur first. In either case the
trace ends at the first failing gate. Successful steps distinguish
reused checks, observed values and reconstructed words whose digits
changed or stayed equal. [RevisionReuse.lean](RevisionReuse.lean)
identifies each reuse flag with equality of every word read at that
gate, including a supplied destination. Reuse needs a previous private
table. The total counts repeated gate occurrences separately.

[RevisionWrites.lean](RevisionWrites.lean) separates changed words in
declaration order from delayed spelling edits in supplied order.
A changed word appends to the numeric index as it arrives. An
equivalent word with a different spelling queues only the original ID
and text. An identical input adds nothing. The two collections share
a single bound given by the number of declared wires. No destination
occurs twice. [RevisionStorage.lean](RevisionStorage.lean)
models spellings and flat limb storage separately. Every retained slot
has exactly one original declaration, even when two words have equal
digits. [RevisionPublish.lean](RevisionPublish.lean) proves that applying
the successful overlay to these arrays yields the complete published
state. A first success adopts the proposal. A warm update copies each
changed word to its original slot, then owns the new spellings.
`write_intervals` identifies the maximal ranges of limb writes with
the runs of changed words in retained slot order. The Rust observer
compares both endpoints of each actual copy and checks the write
footprint independently against the before and after arrays.

[RevisionText.lean](RevisionText.lean) starts from one record string.
A full record accepts Unicode whitespace between fields. LF may occur
only at the end, including as part of CRLF. A compact record uses one
ASCII space between fields, shortest decimal tokens and at most one
final LF. `wire_tokens` binds each supplied spelling to its original
wire and records every omitted output in gate order. The comparison
transmits record bytes unchanged and checks the whitespace set against
the running Rust toolchain over all Unicode scalars.

[RevisionParsed.lean](RevisionParsed.lean) recovers the exact sequence
of fresh decimal parses after a success. Keep only supplied IDs whose
spelling differs from the prior. A cold input decodes every supplied
token. An omitted compact destination can change digits without
consuming a token. The comparison records the IDs during Rust parsing,
checks the order even on failed trials and checks the public counter
after publication. A failed trial leaves the last count intact.

[RevisionHistory.lean](RevisionHistory.lean) carries the retained slot
map, spellings and flat limb array across arbitrary trials. The next
record consumes only these arrays and the new text.
`Memory.attempt` uses the previous slot map and a lookup by original
declaration to choose the cache hits and run the gates. An omitted
destination becomes available as soon as it is computed. Each gate
indexes the growing proposal directly. `Retained.attempt_eq` includes
the entire trace on rejection. `Retained.history` compares the final
physical state with independently rebuilding each input in sequence.
Both banks have [checked offsets](RevisionOffsets.lean). A live slot and
its whole word fit their buffers. The exclusive byte endpoint fits
a signed 32-bit pointer difference.

[RevisionPrefix.lean](RevisionPrefix.lean) bounds every supplied-token
prefix and each prefix of the gate walk. A later malformed token, a
failed gate or an overflowing output can discard that proposal.
The proof uses the complete omission mask even for a stopped walk.
It bounds the slot map, sparse proposal and pending spellings before
the first failing gate, separately from the retained words.

[RevisionIntake.lean](RevisionIntake.lean) follows the supplied fields
in declaration order. A missing, extra or malformed field can follow
earlier successful reads. A compact field with a leading zero stops
before the token cache is consulted, even if a full record cached that
exact spelling. The comparison preserves the IDs decoded so far and
identifies a failed decimal conversion separately. `Memory.intake_eq`
relates the single-pass proposal to an independent list of consumed
words, including prefixes that end in rejection. In the prefix proof
`Retained.intake` locates the first unconsumed input and recovers
the bounded proposal just before it. Only a complete record can
enter the gate walk. The comparison observes each numeric append and
deferred spelling, including slots assigned at generated gates.

[RevisionStaging.lean](RevisionStaging.lean) records supplied changes
inside the same input fold. Each append carries its original wire and
numeric slot. A spelling-only edit carries the retained slot instead.
[RevisionGenerated.lean](RevisionGenerated.lean) proves that changed
generated outputs extend the occupied slots in gate order. Reuse and
equal recomputation leave the layout unchanged.

[`Retained.chronology`](RevisionChronology.lean) joins these observations
at the last available proposal. Numeric slots run consecutively from
zero. Each emitted address still resolves from its original wire.
The delayed edits have the supplied order and no wire occurs twice
across the two sequences. On a gate failure the comparison recovers
the proposal immediately before that gate. On a token failure it uses
the partial intake. Publication is a separate operation.

For `c ≤ 4096` declared wires and `n ≤ 32` limbs per word, one arena
holds at most `c*n` limbs. Each retained or staged private digit takes
two bytes. `Storage.limbs` models the widened arithmetic view.
[`Retained.narrow`](RevisionPrefix.lean) proves that comparing a checked
candidate with the retained word in 16-bit storage gives the same
change decision. Its used slice fits a 64-byte conversion buffer.
Parsing, literals and carry arithmetic retain their wider digits.
An empty destination leaves room for the next slot and its requested
growth. Allocator capacity can be larger.

`Valid.private_count` counts every private declaration, including a
generated destination with no supplied token. All declarations still
have addresses. Only private ones can receive a change. Both cold and
warm proposals allocate their numeric vectors on the first numeric
append. `BoundedPrefix.growth` proves that capping a positive growth
request at the remaining private count always leaves space for that
append, even in the prefix of a rejected record. Gradual growth can
cost extra reallocations on dense inputs and late failures.

For every record that passes the exact checks, `Retained.reconstructed`
agrees with decoding the complete assignment afresh. `Retained.tape`
recovers its declaration bytes, forward rows and reverse observations
for any cast and weights. The comparison uses the same word emitter
as Rust's declaration stream and checks every byte before publication.

[RevisionPressure.lean](RevisionPressure.lean) relates the row count
emitted by each forward lane to the exact weight count accepted by the
reverse lane. With `P` live slots and `U` active rows, the forward vector
holds `P` field elements. The iterator releases it before extension.
The reverse sweep holds `U` interpolation prefixes and `3*P` adjoints
together. The prefix iterator keeps its original buffer until release,
even as it consumes weights. An all-affine residual plan still uses
slots when `U = 0`.

Until publication the old bank stays resident alongside the proposal.
An integer rejection leaves only the last proposal to discard. A failed
extension has already paid for the forward vector. The checked maximum
for the initialized proposal and sweep vectors is at most 1,224 KiB
for 16-byte borrowed strings, 24-byte deferred edits and 32-byte
elements. This includes up to 8 KiB for slot indices, 320 KiB for
staged words and deferred edits together, and 896 KiB for the sweeps.
The Rust comparison observes vector scopes and checks used bytes against
capacity. It accounts separately for old entries and owned token text.
The bound excludes spare capacity, the retained session, proof tables,
stack storage and allocator overhead. The stack exclusion covers both
the conversion scratch and the 8 KiB buffer used to emit complete
words in declaration order before the field sweeps.

`staged_slot` checks warm proposals split at a whole-word boundary.
The selected slice agrees with the same slot in the concatenation,
and the two initialized byte counts add to the original count.
`read_banks` follows each original declaration through the split
proposal and contiguous fallback bank. Widening those digits recovers
the logical reader even for a proposal stopped before rejection.
`shrinking_last_growth` shows that once a request covers half the
eligible words, any later growth covers the rest. Each side can
exclude the other’s completed edits. `capped_request` checks that the
next slot still fits, `combined_requests` bounds the two targets
together and `request_count` bounds the number of growth requests
for either sequence by eleven. These bounds apply to requested
slots, excluding any additional allocator capacity. The [arena
test](../proof/src/tape/revision_tests.rs) propagates a changed
compact input across the split, fails after the forward sweep,
then checks the original assignment and retries the edit.

Publication accounts for the owned spelling bytes separately. A
replacement of equal byte length overwrites its retained slice. A
length change acquires the new spelling and releases the old one.
This includes transitions to and from the empty marker on a generated
word. A rejected proposal does neither. `changes_payload` divides the
incoming bytes at valid updates into newly acquired and reused storage.
`stream_balance` equates the initial spelling bytes plus all acquisitions
with the final spelling bytes plus all releases. The arena comparison
checks these totals against consecutive retained banks, including the
addresses of equal-length nonempty spellings.

```sh
(cd formal && lake --wfail build RevisionPressure)
cargo test --locked --release --manifest-path proof/Cargo.toml --features bench --lib \
  tape::revisions::tests::compare_arenas -- --exact --ignored --nocapture
```

[ExactPeak.lean](ExactPeak.lean) uses the same overlap check for integer
scratch. Only a definition starts a lifetime. Exact comparisons and
declaration-order emissions count as uses. `ExactSweep.resident` recovers
one ownership state holding every word that spans the selected event.
The certificate names a gate in the original plan and Lean locates it
among the interleaved emissions. The bound fixes both orders.

[DestinationPeak.lean](DestinationPeak.lean) proves that increasing
destination IDs in definition order remove all publication waits across
gates. [DestinationOrder.lean](DestinationOrder.lean) transports any
competing slot assignment through the inverse renaming and then through
the competitor's map. Each resulting closed lifetime fits, so this
order realizes the smallest peak over all destination permutations at
fixed gate order. Restoring the original wire vector after exact replay
also preserves rejection. The [experiment](../PROOFS.md#ordering-destinations-by-definition)
checks this transformation and the recovered source answer. A
serialized candidate must itself decode successfully, since widening
decimal addresses can exceed the statement byte limit.

The field schedule behaves differently under a checked renaming.
[FreeList.transport](FreeList.lean) preserves the sequence of available
addresses. [FieldAllocation.transport](FieldAllocation.lean) shows that
each corresponding wire retains its first arithmetic use and physical
field slot, including the unused sentinel. [SweepRelabel.lean](SweepRelabel.lean)
then compares both expanded and residual observations in one field.
After each statement passes its own pin check, the forward fold has the
same result and the same ordered cache misses with wire IDs remapped.
The fused reverse pass agrees on the final bias and cleared slots,
including rejection when the number of weights is wrong.

[SparseRelabel.lean](SparseRelabel.lean) takes the same two accepted
endpoints in one field. The old-value prefix stops at the same event
and writes the same physical slots in the same order. Although the
packed product order can change, the corrections use gate indices.
The renamed reverse sweep consumes the entire original correction
stack and returns the fresh weighted result. A new edit can invalidate
that stack even if the slot assignment stays unchanged.

For a single compact verification, [ExactSweep.monitor_eq](ExactSweep.lean)
allows a gate observer to read operands and the newly written result
before scratch reuse. The gate fold agrees with reading the entire final
assignment. A second fold consumes the words in declaration order.
[ForwardSweep.lean](ForwardSweep.lean) starts an empty tagged cache for
the pinned field and updates five sums over the selected rows. Its proof
uses the same slot certificate as the reverse sweep. Each distinct wire
in an active row needs one projection, even if a square reads it twice.
The production verifier counts those projections. The test harness
also compares their order, every cache hit and the physical slot
accessed by each operand in both layouts.

With the prescribed number of weights, `opens_iff` releases an opening
exactly when the compact replay and the supplied pin comparison both
succeed. This includes all comparisons after the final active row.
`streamed_opening` identifies the five sums with the padded column
interpolants under the stated domain and field assumptions.

[PreparedProjection.lean](PreparedProjection.lean) retains field
values in declaration order for subsequent queries. An active wire
gets one address even if many rows reference it. Zero and one have
reserved slots. The model reads each retained word at its original
offset in the same integer message used for the pin comparison.
`active_address` gives the bounds, bytes, decoded value and projection
at the corresponding packed offset. For either layout, `storage`
identifies the packed bytes with the digit emitter's output and proves
the fourfold payload ratio. It excludes allocator and replay costs.
`prepare_iff` distinguishes the exact checks on a compact input from
those on a full assignment in each layout. `in_bounds` covers all five
addresses in every selected row.

[NativeExact.lean](NativeExact.lean) checks a disclosed assignment
against a pinned root with no field selection. It accepts a single
full record or reconstructs a canonical compact boundary. `verify_iff`
characterizes acceptance by `Record.check` and the hash of the original
plan digest, nonce and all declaration-order words in the
[integer message](Encoding.lean). Comparison-only plans need no active row.
The [Lean driver](../proof/lean/README.md#pinned-exact-replay) supplies
BLAKE3. The theorem treats the hash as a parameter.

[NativeProjection.lean](NativeProjection.lean) checks a single full or
compact opening against a public plan, layout, nonce and pinned root.
It uses the existing Lean text readers and hashes the original plan
bytes. The verifier compares the expanded message digest before asking
for SHAKE256 candidates with little-endian counters 0 through 99,999.
The first successful test supplies the field for [NativeFri](NativeFri.lean).
The public layout determines the ordered rows and padding. All five proof
claims must agree with the resident projection at the derived outside point.

`accepted` recovers these checks and `table` constructs a `SingleRun.Table`
for the selected field and transcript domain. The hash functions are
parameters. `prior` requires a global history covering the relevant reads
and satisfying [prior fixation](PriorFixation.lean). Local call order
alone cannot exclude earlier requests from another party. `bound` still
assumes the ideal one-run experiment on that same record. These results
do not establish that actual hash outputs obey its sampling assumptions.

[NativeRetry.lean](NativeRetry.lean) bounds false acceptance by
`NativeProjection.verify` for full records in either layout. It
derives `Retry.Accepted` from the parsed files and the Merkle and
challenge logs. No ideal `SingleRun.Run` is required. The files may be
selected after retries. See the [logging assumptions and bound](../SOUNDNESS.md#false-acceptance-by-the-native-lean-verifier).

[NativePrior.lean](NativePrior.lean) derives the candidate part of
that logging premise from the record recovered before the pin's first
candidate request. `scan` checks the serialized counter keys and masked
tests. `full_iff` uses exact compact replay to reduce the event for
both opening formats to full openings. `sound` adds the [integer
fixation term](../SOUNDNESS.md#recovering-the-integer-record-before-candidate-sampling)
on the same tapes as the Merkle and retry bounds.

`compact_fold` identifies the ordered input to any subsequent fold
with the fresh compact sweep. `bytes_fold` starts from the compact file,
uses both computed allocations and checks the pin against the header
and the emitted body. For either input form, `openings` fixes one
padded table for all outside points on a given domain. The
[comparison](WireCases.lean) uses Rust's resident arrays and the row
visitor used by verification. The theorems assume a pin test on the
given plan digest, nonce and bounded words. A different plan needs its
own preparation.

[WireSumcheck.lean](WireSumcheck.lean) gives a conditional reduction
for the three residual byte requests in the selected field. The trusted
commitment must already bind the canonical integer message. This includes
the header, plan digest, nonce and little-endian words in declaration
order. The public coefficient lists assign zero weight to the header.
Both sides extend by zeros to `2^d` bytes and fold the low address bit
first. The bounded record, omitted affine equations and exact comparisons
remain premises of `WireOpening.Fixed`.

Fix the reply triple before drawing two fresh batching scalars. The
verifier combines the three requests as `X + aY + bZ`. In each of `d`
rounds the prover fixes a polynomial of degree at most two before the
next challenge. The verifier checks its endpoint sum and finally needs
one authenticated multilinear evaluation of the same bytes, multiplied
by the evaluation of the public coefficients. `complete` covers every
challenge sequence given honest openings. Under conditional fresh draws
and binding at the final point, `sound` bounds acceptance of a wrong
triple by `(1 + 2d) / q`. The term `1/q` pays for batching, and each
round adds at most `2/q`. Correct replies with matching public offsets
imply the five comparisons in `NativeProjection.link` by `native`.

The full-slot variant `word_batch` decodes each word at its original
offset in those same committed bytes before casting it into the selected
field. Literal and omitted affine slots have zero request coefficients
but retain their original indices. A parsed plan has at most 4096 slots,
so depth 12 suffices and `word_sound` gives the bound `25/q` at that
depth. Its terminal check must authenticate the multilinear evaluation
of the decoded words against the prior message. A single opening of the
byte table does not by itself authenticate that different evaluation.

[CombinedCheck.lean](CombinedCheck.lean) checks a linear claim and
pointwise constraints on the same field matrix `M` using one sumcheck.
Fix the matrix, public support `S`, request and claimed answer first.
For three replies, draw fresh `a,b` to combine them into one target and
request `W`. A single fixed dot product skips these two draws. Next draw
`d` fresh equality coordinates `r`, then an independent scalar `λ`.
The checked sum over the Boolean cube has summand
`M(x) W(x) + λ eq(r,x) G(M(x),S(x))`. Each round polynomial is fixed
before drawing that round's coordinate. The final equation uses one
authenticated evaluation of `M` at all `d` fresh sumcheck coordinates.

Under the conditional draw and terminal binding premises, acceptance
of an invalid matrix or wrong reply has probability at most
`((D+1)d+1)/q`. A nonzero constraint table can disappear at one value
of each equality coordinate. One scalar can then cancel the remaining
discrepancy. On a valid table the only initial charge is for batching
a false reply. Each sumcheck round adds at most `D/q`. The active-byte
and zero-padding rule uses `D = 257`. The prefix rule uses `D = 258` and
leaves the suffix unconstrained by byte membership.

This bound excludes terminal authentication error and transcript
retries. It gives no Fiat–Shamir reduction. The conditional simulation
for the earlier interleaved linear protocol omits these nonlinear
rounds and their terminal value. Privacy of the combined check is open.

[CombinedPacket.lean](CombinedPacket.lean) checks the corresponding
stream of field elements. For degree bound `D ≥ 2`, each round sends
`c₀,c₂,…,c_D`. The running target determines `c₁` by subtracting the
constant twice and each higher coefficient once. The prefix-bit rule
uses four coefficients per round and one terminal value for a total
of `4d+1` field elements. The verifier requires a separate opening token
accepted under its own key at the final `d` coordinates.

`decoded_iff` relates a single packet to the polynomial check.
`ordered` uses a common issuer across tapes, with each chunk fixed
before its challenge. Honest coefficients exist for every legal round.
`quadratic` proves agreement with the earlier two-coefficient replay.
[CombinedPacketBytes.lean](CombinedPacketBytes.lean) proves that the
scalar reader accepts exactly this sequence in canonical 32-byte
little-endian cells, with no trailer and a separate token. The internal
[quartic fixture](../proof/lean/CombinedPacketCases.lean) checks the
disclosed Rust triangle against Lean's weights, round evaluations and
terminal value. It recomputes the retained pin and selects the first
passing prime candidate. Given the public table digest it replays the
outside point and every batching, equality, scale and round draw from
the transcript bytes. This tests the unmasked packet. It neither
verifies the table commitment nor authenticates a hidden matrix.

[RoundMask.lean](RoundMask.lean) adds a separate mask to these nonlinear
rounds. Each coordinate gets an independent degree-at-most-`D` polynomial
`tᵢ` with `tᵢ(0) + tᵢ(1) = 0`. Their sum `G` has total zero on the cube.
For fixed challenges in odd characteristic, `combined` proves exact
simulation of the masked chunks and `G(z)`, given the public inputs
and opened matrix value. The simulator samples `Dd` uniform coefficients
and subtracts the original terminal computation from the replay result.

[RoundTransfer.lean](RoundTransfer.lean) checks both terminal openings.
The bit case sends `4d+2` field elements plus two tokens. Under the same
fresh draws and matrix binding, `sound` retains the bound
`((D+1)d+1)/q` if one prior mask tape explains every accepted mask
evaluation. Subtracting its round polynomials uses only earlier draws.
A binding and hiding commitment fixed before the challenges, consistent
opening proofs and privacy of the underlying matrix opening require
separate arguments.

[TerminalWeights.lean](TerminalWeights.lean) gives a linear request
on two separately fixed inputs. The data block uses the matrix weights
or their [physical layout](WordWeights.lean). For mask coordinate `zᵢ`,
the block is `[1−2zᵢ, zᵢ²−zᵢ, …, zᵢ^D−zᵢ]` scaled by `γ`. The answer
is `M(z) + γ G(z)` on the original data and `Dd` free mask coefficients.

[TerminalBatch.lean](TerminalBatch.lean) keeps both terminal claims
`y,g` in the transcript. Fix the data key before selecting the field.
The mask key may depend on the field and must precede the sumcheck
draws. Draw a fresh `γ` after fixing the path, coefficients and both
claims. Under binding for the one scalar `y + γg` against those two
keys, a false pair can agree at most once. The conditional bound becomes
`((D+1)d+2)/q`, or `(5d+2)/q` for bits. The algebra assumes these timing
and binding conditions. Batching the verification relation alone gives
no construction of a single physical proof, reduction to a commitment
scheme or privacy guarantee for the evidence.

[JointRounds.lean](JointRounds.lean) combines these masked rounds
with the [word terminal](WordTerminal.lean) on a fixed path where the
last supported lane has nonzero weight. The prior view may depend on
every earlier reduced coin. It determines the request and target.
Given an accepted original packet for each input, `exact_view` replaces
the matrix evaluation and masked coefficients by independent uniform
field elements alongside that view. The simulator computes the mask
evaluation from their replay. Under the one-input selection hypothesis,
`selected` preserves the joint event error `K*q/2^512` for `K` integer
coins on that branch. Neither result simulates commitments, opening
evidence or the prior view itself.

[TraceRounds.joined](TraceRounds.lean) simulates the earlier
[masked trace view](MaskedView.lean) and one masked quartic packet
together for an honest retained input. The view includes the mixed
vector, ordered query points, rows, masked replies and sampled mask
values. The first reply sets the packet target. The packet reveals the
masked coefficients, the logical table evaluation and the mask scalar.
The reference uses no private record. The independent polynomial and
round masks add no loss to the single `K*q/2^512` error for the shared
selector input on a nonempty branch.

This fixes the script, including all sixteen weights and a path with
nonzero weight on the last supported lane. Query locations may still
depend on the mixed vector and preceding rows. Commitments, opening
proofs, authentication paths, selector replies and repeated packets
are excluded. The result assumes the one-input selector law.

[WireMatrix.lean](WireMatrix.lean) gives a sufficient opening interface
for the full-slot variant. Exclude the header from the matrix, keeping
the binding to the entire prior message. Use one row per declaration,
padding each little-endian word separately to the least power of two
covering its bytes. All additional lanes and unused slots are zero.
For each low address bit `i`, set `zᵢ = 256^(2^i)` in the selected field.
The opening point starts with `zᵢ / (1 + zᵢ)` in increasing bit order,
then the sumcheck point. The public multiplier is the product of
`1 + zᵢ`. All six possible denominators are nonzero for every field
accepted by `PrimeCheck`.

`compatibility` identifies this scaled matrix evaluation with the
decoded-word evaluation. `sound` keeps the same error bound and adds no
random challenges or sumcheck rounds. This requires one authenticated
opening of the padded matrix derived from the prior bytes. It does not
follow from the current digest or an arbitrary flat byte-table opening.

This reduction supplies neither an opening scheme nor a proof that the
public coefficient calculation is sublinear. Authentication errors and
transcript retries need separate accounting. Replies, partial sums and
the final evaluation can reveal private data.

[InterleavedView.lean](InterleavedView.lean) studies a separate
honest-verifier view. Put data `M` in even slots and fresh independent
uniform cells `R` in odd slots, including at padded positions. Give
the data public weights `W` and the random lane zero weights. The
disclosed total `T = dot(M,W)` stays unchanged. Fix all challenges
independently of the private cells. For a nonzero first sumcheck
challenge `r`, the folded vector `U = (1-r)M + rR` is uniform. From
`T`, `W`, `r` and a fresh `U`, the simulator recovers the entire first
polynomial using `dot(R,W) = (dot(U,W) - (1-r)T) / r`. It runs the
honest strategy on `U` for the remaining rounds. `uniform` proves equal
joint counts for all round functions and the combined terminal value.

At `r = 0` the terminal value is unmasked. Under the existing conditional
draw laws `zero_challenge` bounds this event by `1/q` on the original
tapes. Refusing that challenge would avoid releasing the remaining
messages. The separate `sound` bound is `(1 + 2(d+1)) / q` with no
conditioning on refusal. It assumes binding to the same two lanes
fixed before the first round. An opening protocol must reveal only
the combined evaluation. The simulator excludes commitments and
opening proofs. The public total must already be safe to disclose.

[OpeningRows.lean](OpeningRows.lean) supplies one public descriptor
for the masked trace and opening. `Rows.full` uses all eligible affine
definitions and stores every word. `Rows.retained` uses the specified
profile for both the ordered residual gates and the transposed queries.
`direct_full` and `direct_retained` identify the three word sums with
the respective byte requests. This needs no truth assumption on residual
equations. `Witness.active` separately derives trace validity for honest
records.

[PublicMatrix.lean](PublicMatrix.lean) reduces terminal authentication
to one evaluation of a byte matrix fixed before field selection.
The plan and reserve count `h` determine the least power of two
`K = 2^d` covering both the slot count and `h`. The matrix has `512 K`
bytes. Even slots hold four blocks of length `K` in declaration, X, Y
and Z order. A declaration uses its assigned bytes extended with zeros
to 64 bytes. Unused positions are zero. Every odd slot holds a 512-bit
coin, including opposite padding. `unique` proves that equal frames
determine the same witness.

The full message keeps the original header and rectangular body.
For a retained profile `compactBody` stores only the retained bytes
followed by `3h + 4K` little-endian 64-byte coins in X, Y, Z and odd
lane order. `decodeCompact` takes the header separately. For a valid
plan, `exact_length` and `compact_iff` prove that every body of the
prescribed length decodes and re-encodes exactly.
The derived matrix scatters retained variables to original indices,
leaving literals, omitted destinations and zero-width slots empty.

The header stays outside the multilinear evaluation. Six fixed low
coordinates evaluate the bytes within each slot. The next coordinate
mixes the lanes. After field selection, reserve positions map to the
ordered roots and all coins reduce in that field. `compatibility` identifies
the scaled matrix evaluation with the combined terminal. `complete` and
`sound` transfer the honest result and wrong-reply bound with this one
opening, under the same public layout and challenge assumptions.

The key must bind the public plan, profile, reserve count, header
and private message before selection. The authenticator must bind
the matrix derived from that same message. These are assumptions.
The running verifier still receives the integer opening.

[PublicOpening.lean](PublicOpening.lean) combines the masked tape
replies with one interleaved sumcheck in the selected field. The public
block length `2^d` covers both the declaration count and the reserve
count. Four zero-padded blocks hold the reduced words in declaration
order and then the three reserve columns in root order. The first block
uses the batched tape coefficients. The remaining blocks use the reserve
Lagrange weights scaled by `1`, `a` and `b`. Their single dot product is
the public combination of the three masked replies. Neither partial sum
is a message.

`Accept` checks the public layout, five claims, round polynomials on
the actual challenge path and one authenticated terminal value. It
takes no integer record or private cells. `complete` covers the honest
messages for a nonzero lane challenge. `verified` identifies the five
values with the masked trace for a correct reply. Under conditional
fresh draws, `sound` bounds acceptance of a wrong triple by
`(1 + 2(d+3)) / q`, including both block bits and the lane bit. It
allows refusal at zero without conditioning on success.

Terminal authentication must bind the integer blocks fixed before
field selection together with the reserve and lane. The general theorem
allows fixing those cells later in the selected field. The matrix
specialization fixes their bytes before selection. The opening
must disclose only the combined evaluation. `joint` simulates the
masked triple, five claims, round functions and terminal value for a
scheduled point under fixed public challenges, a nonzero lane challenge
and independent uniform reserve and lane cells. Commitments, opening
proofs and the remaining STARK transcript are outside that simulation.
No such opening primitive is implemented by this theorem.

[PublicCheck.lean](PublicCheck.lean) implements the arithmetic check
on typed field elements. For each sumcheck round the packet gives a
constant `A` and quadratic coefficient `C`. The endpoint equation
determines the linear coefficient as `target − 2A − C`. The checker
evaluates this quadratic at the next challenge to update the target.
It checks the public roots, schedule, reserve capacity, selector order
and all five claims. `required` rules out missing or extra coefficients,
a zero lane challenge and absent or rejected terminal evidence.

`verify_iff` relates the Boolean result to `PublicOpening.Accept`.
`honest` uses odd characteristic to encode the honest polynomials.
`ordered` proves that each reconstructed polynomial depends only on
the two batching draws and earlier round challenges when the pairs
are issued in that order. This lets `sound` carry over the same bound
for a wrong triple under the existing conditional sampling and binding
premises. The verifier must supply a trusted terminal authenticator and
public key. The packet carries evidence only. This module defines no
authenticator, byte format, challenge generator or verification command.

[MatrixCheck.verify](MatrixCheck.lean) uses that packet unchanged.
It checks the public reserve count and computes the depth from the
plan and that count. The verifier divides the terminal scalar by the
nonzero public gain, obtaining the unique proposed matrix value. It
checks the token at the six byte coordinates followed by the lane
and slot challenges. It receives no integer assignment or private
coins. `complete` accepts an honest packet with an authentic token.
`sound` gives the same wrong-reply bound under the conditional draw
and message-order premises.

`matched` identifies the five claims with the selected partition's
public offsets and masked replies. Reconstruction enforces bounds and
omitted equations. Checking the terminal alone leaves residual equations
unverified. On a comparison-compiled plan these include the constraints
on the comparison scratch.

[HonestWidths](HonestWidths.lean) bounds each wire in a satisfying
natural assignment. A bound of `b` bits means the value is below
`2^b`. Zero bits forces zero. A separate flag records known positivity.
A literal comparison such as `x < 256` seeds the exact eight-bit bound.
The [transfer rules](WidthFacts.lean) move widths through equalities,
orders, sums and products. For `xy = z`, knowing `y > 0` gives `x ≤ z`.
A positive product implies both factors are positive. A zero product
alone leaves either distinct factor unrestricted. For a square below
`2^b`, the operand needs at most `⌈b/2⌉` bits. A disequality with zero
can supply the missing positivity fact.

The [worklist](WidthFlow.lean) starts with every gate in order.
Each strict update wakes just the [incidences](GateIndex.lean) of the
changed wire, including the current gate. The executable traversal
suspends list tails and shares the index. `HonestWidths.fixed` proves
that the final table is the least strengthening of the seed closed
under all the rules. `canonical` proves gate permutations give the
same facts. `visits` bounds the number of gate visits after seeding
by `G·(1 + 3·(w+1))` for `G` gates at width `w`. Each variable admits
at most `w` strict width decreases and one transition to positive.
The bound counts repeated operands and idle visits.

`HonestWidths.honest` proves that rounding the resulting bounds up to
whole bytes accommodates every checked record. A candidate may use
any value fitting those bytes. Affine replay and the first-failure
proof keep their own bounds. In particular, a one-bit estimate still
permits a received byte of 255. A zero-width variable does not turn
a nonlinear product into an affine definition.

[RetainedOpening.lean](RetainedOpening.lean) pulls the five residual
columns back to a payload of retained variables in declaration order.
Each slot has a public byte count. Literals and omitted destinations
take no space. A zero-width variable contributes only its forced value
of zero. Three linear evaluations on these bytes, the public offsets
and the two selector sums give the same outside values as interpolation
of the ordered, zero-padded rows. This holds even for a false retained
equation. Authentication and checking those equations remain separate.

[RetainedSound.lean](RetainedSound.lean) fixes one byte string of the
public length for a comparison-compiled plan. Reconstruction supplies
the slot bounds and omitted equations. The retained rows enforce the
remaining arithmetic, including equations for the comparison slacks.
For each qualifying characteristic, a single oracle must meet
`SampledTrace.Heavy` at enough distinct outside points with the three
linear answers on those bytes.

[RetainedBound.lean](RetainedBound.lean) starts from the byte capacities
actually enforced on retained variables. It propagates bounds through
omitted definitions, even when their results exceed the widths estimated
for honest witnesses. The largest residual exponent among the remaining
equations gives a cap on qualifying characteristics for a false record.
`cap` takes the smaller of this cap and the expanded first-failure cap.
The latter can use equations known to hold before the first failure.

For the 256-bit triangle the ten-byte payload allows nine bits per
replayed leg and sixteen per supplied square. Every retained integer
residual is below `2^18` in absolute value. This lowers the projection
cap from two under the 512-bit fallback to zero. By `exact_iff`, one
full modular pass on the prescribed retained rows is then equivalent
to exact integer acceptance. By `RetainedSound.accepted_one`, one
qualifying certified characteristic suffices to recover the original
assignment and its exact comparison slacks. A single observed transcript
does not establish the frequency premise. Authentication, subproof
and FRI errors, and retries still require separate accounting.

[MaskedSound.lean](MaskedSound.lean) applies the same projection cap
to a compact message including its reserve and lane coins. Within a
certified field fix the roots, selector order, authentication key,
mask and trace oracle. At each of at least `n` distinct outside points
a single set of five claims must meet both conditions below.

* With the claims and masked reply fixed before the batching draws,
  the [matrix verifier](MatrixCheck.lean) accepts on more than a
  `(1 + 2(d+3)) / q` fraction of fresh, causally ordered paths.
* The sixteen-weight batch satisfies [MaskedMix.Heavy](MaskedMix.lean)
  for that point and those claims.

Each point describes an alternative execution with its own allowed
observation list. The reserve budget applies within each execution.
Under terminal binding to the same prior matrix, `claims` forces the
actual masked evaluations. Then `active` establishes the residual
constraints and `pass` covers the whole compiled ring. When the cap
is zero, `accepted_one` needs one characteristic satisfying these
frequency conditions. One accepting packet gives no such guarantee.

[MaskedAD.lean](MaskedAD.lean) expresses each masked reply as a
linear request on the physical [compact body](SupportBody.lean).
The retained-byte request comes first. Each reserve column uses
64-byte little-endian weights in root order. The other two columns,
odd lane and final padding have zero weight for this request. The
header has no coordinates. The identity holds even for false records.

[MaskedCheck.lean](MaskedCheck.lean) applies the [joint sumcheck](CombinedCheck.lean)
to this request and the [byte constraints](CompactBytes.lean).
An acceptance frequency above the bound forces both valid coordinates
under the chosen rule and the three correct sums on the binding field
vector. The full rule checks every body byte and requires zero padding.
The prefix rule checks only the retained arithmetic bytes.
[MaskedSuffix.realize](MaskedSuffix.lean) interprets the remaining
reserve blocks by their radix-256 field sums. One representative in
that field works across all legal schedules and outside points.

`prior` additionally assumes that each arithmetic coordinate comes
from a fixed integer at most `2^253`. It identifies those integers
with the recovered bytes. No earlier choice of suffix is recovered.
The terminal evaluation must bind the original field vector at the
actual path, including any unconstrained coordinates. These results
establish neither validity of the remaining equations nor privacy
of the joint sumcheck.

[PayloadBits.lean](PayloadBits.lean) expands a prefix of `P` arithmetic
bytes and leaves `S` field entries in their original order. Bit `k`
of byte `j` occupies position `8j+k`, low bit first. The suffix starts
at `8P`. The least power of two covering `8P+S` positions determines
the padded domain. A request gives that bit weight `2^k` times the byte
weight, keeps each suffix weight and assigns zero to the padding.
`transpose` proves the dot identity for arbitrary field entries.
The degree-four weighted prefix rule with two roots checks the bits.
`recover` and `unique` identify the byte string when the field separates
zero and one. Replacing a suffix for a particular family of requests
still requires a separate proof for that family.

[BitOpening.lean](BitOpening.lean) specializes the masked requests
to this layout and the [four-coefficient packets](CombinedPacket.lean).
The degree-four rule checks the bit prefix and leaves all later
coordinates unrestricted. `complete` constructs honest packets for
every decoded body given a terminal opening. This includes records
with false residual equations.

Fix one selected field, a vector bound to the path authenticator
and a claimed reply. Under the fresh-draw and message-order premises,
acceptance above `(5d+1)/q` forces every arithmetic bit and the correct
three masked sums. If the bit coordinates are linked to bounded prior
[rational slots](RationalDigits.lean), `prior` reconstructs the same
arithmetic bytes independently of the selected field. The suffix
representative may depend on that field. `five` connects the recomputed
claims at all qualifying outside points to one masked trace with the
prescribed selector order. The argument assumes terminal binding and
does not cover transcript generation, retries or privacy.

[BoundedCarry.bytes](BoundedCarry.lean) gives an integer test for
agreement on one [ordered request](DigitAgreement.lean). For up to
`2^20` bytes and canonical coefficients modulo `0 < q < 2^254`, split
the coefficients, `y` and `q` into eight low-first digits of base
`B = 2^32`. Let `Sⱼ` be the sum of byte times digit `j`. The canonical
response is `y` exactly when there are a quotient `k < C = 2^28` and
carries `dⱼ < 2C` with `d₀ = d₈ = C` satisfying

```text
Sⱼ + dⱼ + C(B−1) = yⱼ + k qⱼ + B dⱼ₊₁   modulo 2^64 − 2^32 + 1.
```

Both sides are below `3CB`. Each carry stores a difference biased by
`C`, allowing large equal final carries on the two sides. The relation
needs seven internal 29-bit carries. It does not require disclosure of
them, the quotient or the partial sums. Binding the input and proving
the range checks and sums in a hidden trace are separate obligations.

[GoldTrace.early_iff](GoldTrace.lean) recovers an ordered byte string
from eight Boolean field cells per byte. Every request reads that same
table. Its eight running sums start at zero and add the current byte
times the public coefficient digits at each step.
[EarlyTrace.batch_iff](EarlyTrace.lean) uses the final sums directly
in the carry equations. Boolean field constraints enforce the 28-bit
quotient and the 29-bit biased carries, with both endpoints fixed to
`C`. For `255n < 2^28` and a late prime `q < 2^254`, these rows exist
exactly when all claimed responses equal the corresponding late-field
linear requests on those `n` bytes. Only the table, running sums and
auxiliary bits serve as witnesses. The equivalence checks all rows.
Sampled acceptance, prior binding and hiding require separate proofs.

[CarryBits.check_iff](CarryBits.lean) places those auxiliary bits in
231 slots per answer. The first 28 hold the quotient. Seven consecutive
29-bit blocks hold the internal carries. Every block starts with its
low bit. The eight public linear corrections reuse the same slots and
put the two fixed endpoints into their constants. Packing preserves the
original running sums in both directions.

[EarlyRows.extract](EarlyRows.lean) shares eight byte-bit columns and
adds one packed bit column and eight cyclic accumulators per answer.
The public digit and correction weights vanish past their respective
lengths. The first row contributes the bias once. Wrapping back to
zero checks the eight final equations. All residuals have degree below
`2n`. Under [the sampled extraction conditions](EarlyAgreement.lean),
the eight fixed prior oracles determine one byte string for every
answer. The converse `honest` interpolates a valid low-degree trace
from true answers with the same early columns.

[EarlyMasked.honest](EarlyMasked.lean) frees the suffix of each
column independently. For a payload of `P` bytes, byte bits stop at
`P`, auxiliary bits at 231 and sums at `max(P,231)`. With reserve
`r`, the table uses the least power of two strictly above
`max(P,231) + r`. Local Boolean tests have degree below `3n` and
ignore the successor. Rotated steps have degree below `2n` and
mask both accumulator reads. `extract` recovers the same byte and
answer conditions. Arbitrary suffix values alone give no hiding
guarantee.

[EarlyView.honest512](EarlyView.lean) samples every free cell
independently and uniformly in the column field. A reserve of at least
2048 rows suffices for 512 queries, each returning all columns at
`x, −x, gx, −gx` in order, including repetitions. A simulator fills
active cells with zero and samples fresh free cells. The two joint
lists of queries and replies have identical multiplicities. An observer
can use the earlier replies and fixed public inputs to choose the next
query. This covers no additional FRI disclosure, commitment or opening
evidence, and gives no guarantee for requests derived from such data.
The proof requires uniform masks in the field of those evaluations.
It supplies no sampler or extension-field implementation.

[EarlyMixedView.lean](EarlyMixedView.lean) adds an independent uniform
mask `M` of degree below `2n` to the weighted composition. The rows
can stay in Goldilocks. An inclusion lifts their tests to the field
of the weights and mask. The full mixed vector `V` on the embedded
coset determines its polynomial uniquely. For fixed weights the
simulator samples `V` directly. At each query it subtracts the local
composition computed from the simulated rows to recover just `M(x)`
and `M(−x)`. Queries may depend on `V` and earlier row replies.

`Plan.honest512` proves equality of joint multiplicities with the
same row budget. This includes deterministic functions of the mixed
polynomial and fixed public coins. It does not simulate commitments,
authentication proofs or any further disclosure of `M`. The argument
assumes independent draws over the two specified spaces. It gives no
privacy guarantee for weights chosen from a mask-dependent transcript.

[GoldOpening.lean](GoldOpening.lean) takes the retained bytes followed
by the X, Y and Z reserve columns, in order. Each of the `3h` reserve
entries occupies 64 little-endian bytes. The proof discards exactly the
zero-weight tail of the older request. No odd-lane coins or sumcheck
path enter this opening. Even a false record has a unique interpretation
at the prescribed length for a valid plan.

[GoldSound.answers_iff](GoldSound.lean) identifies the three agreement
checks with the actual masked replies at each outside point. `honest`
constructs one early table from a checked source record and arbitrary
reserve bytes. The same table serves every selected field. `accepted`
recovers the original `Record.check` and exact comparison scratch above
the retained projection cap. Within each qualifying field the recomputed
claims must satisfy [MaskedMix.Heavy](MaskedMix.lean) at enough distinct
points with the same mask and oracle. `authenticated` separately requires
that the early proof verifier bind a key, plan, header, nonce and reserve
count to one table and enforce the Goldilocks rows on that table.

[GoldSample.accepted](GoldSample.lean) works with [plain](EarlyRows.lean)
or [masked](EarlyMasked.lean) rows for bodies of at most `2^20` bytes.
Fix the early field of Goldilocks characteristic, the mode, its public
domain and the eight input oracles before varying the late field or
outside point. The three carry columns and 24 running sums may depend
on the request. `coherent` recovers one common byte string. Above the
projection cap the assignment passes the original source check with
exact comparison scratch. `base_one` specializes the zero-cap result
to plain rows over Goldilocks itself.

[ScalarReserve.lean](ScalarReserve.lean) uses one early 64-byte word
per wire, for 192 reserve bytes in all. Fix one reserve root `b`.
Each wire has the form `X = A + K L_b + D`, with active interpolant
`A`, reduced word `K`, Lagrange basis polynomial `L_b` and independent
late noise `D = Z R`. The polynomial `Z` vanishes on every active and
alignment root. Subtracting `Z(u) R(u)` at one outside point recovers
the [three masked AD answers](ReserveView.lean) after removing the public
affine offsets.

[SplitReserve.lean](SplitReserve.lean) proves an exact joint simulation
for independent uniform field seeds and late free cells at fixed sample
points. A query at `x` reveals `X(x)` and `R(λx)`. The two sample sets
must be disjoint and avoid both the trace roots and `u`. At `u` the
verifier sees both `X(u)` and `R(u)`. For 512 signed pairs, 2049 free
cells per wire suffice. Under the one-input selection hypothesis,
`ReserveView.selected` bounds the joint event error from reducing the
three raw words by `3q/2^512`. This statement excludes extra openings,
commitment evidence, adaptive hashing and reuse across outside points.

[ScaledView.lean](ScaledView.lean) includes an independent uniform
degree-below-`2n` polynomial mask in that same experiment. The simulator
draws the entire mixed evaluation vector directly. The outside row,
the three values `R(u)`, and each sampled row with its three shifted
values suffice to recompute all 25 weighted terms at the sample.
Subtracting their sum recovers the mask only at the disclosed points.

[ScalarView.lean](ScalarView.lean) joins this late view to the early
proof of the same three scalar requests. `Script.observed` recovers
the AD reply and all five reduced claims from the late view. The early
simulator uses that reply and independent free cells and polynomial
mask. For a checked record and one fixed public schedule and weights,
`Script.selected` keeps the joint event error at `3q/2^512` on a
nonempty selection branch under the one-input hypothesis. The early
observer may use the late view to choose its queries. No part of this
argument hides Merkle openings or justifies adaptive transcript hashing,
conditioning on retries or multiple outside openings.

[ProtectedRandom.draws](ProtectedRandom.lean) constructs the two
finite populations required by `ScalarView` over Goldilocks and its
cubic extension. Each free cell in the 35 columns gets one independent
base-field draw. For a trace of length `n`, each mask uses `2n`
independent cubic coefficients. Their evaluations on the `4n` embedded
coset points, extended by zero elsewhere, enumerate every allowed mask
exactly once. These populations are symbolic. The verifier never
materializes them.

[ProtectedTape.uniform](ProtectedTape.lean) connects these populations
to the order of the [early prover's field draws](../proof/src/field/gold/agreement.rs).
For a body of `b` bytes, the three row-major regions consume
`8(n − b)`, `3(n − 231)` and `24(n − max(b, 231))` base-field elements.
The last `6n` elements form adjacent triples for the cubic coefficients.
The [index map](ProtectedIndices.lean) covers every free cell exactly
once. Decoding the resulting tape gives a permutation of the joint
coin and mask population. Extra elements after this prefix do not
affect the result.

[GoldLateCoins.perm](GoldLateCoins.lean) starts with the late prover’s
`2n` composition-mask coefficients, then `h` coefficients each for
`R_X`, `R_Y` and `R_Z`. Evaluating `Z·R` on the reserve rows is a
bijection onto the free values used by the simulation. The same
polynomials give the auxiliary coset evaluations and outside claims.

[ProverBytes.Draw.two_stops](ProverBytes.lean) counts finite independent
byte tapes by the exact numbers of words consumed. Goldilocks accepts
one eight-byte encoding per value. Clearing two high bits gives four
32-byte encodings per canonical late value. At each successful pair
of stopping times, every ordered field tuple occurs equally often and
the unread suffix stays independent.

[ProtectedCounts.lean](ProtectedCounts.lean) transfers event bounds
when a decoder produces the same positive number of copies of every
outcome. This remains true after each outcome expands into a list.
If every real branch has the same size, concatenation gives equal
weight to each branch. The [dependent mixture](DependentMixture.lean)
keeps those weights on the simulator side even when its branch sizes
differ. Both sides require nonempty populations on the chosen branches.

[ProtectedBytes.prior](ProtectedBytes.lean) gives the salt and bit
population before field selection. The padded prover reads a single
stream. `keys_nonce` accounts for three 64-byte keys and the nonce.
After the salts and first bit padding, `native_draws` describes the
native mask and reserve coefficients for the selected field. `full`
counts both Goldilocks segments together, omitting the intervening
native segment. The second segment supplies the helpers and cubic
mask. A native stopping time can depend on the selected modulus, so
its law applies within that branch. These ideal byte laws give no
guarantee about the OS source or I/O success.

[AdaptiveScaled.lean](AdaptiveScaled.lean) allows the 25 late weights to
depend on the outside openings `X(u), R(u)`. A query rule may then use
these openings and the entire mixed vector `V`. For each reserve tape,
translation makes `V` uniform. At fixed `V`, each possible output fixes
its own query list through the outside openings. The fixed-list
interpolation argument therefore gives equal output counts even when
the lists differ across tapes. The ideal equality and the
`3q/2^512` bound for three reduced words use independent uniform late
reserve cells and a uniform polynomial mask of degree below `2n`.

[FoldedScaled.lean](FoldedScaled.lean) includes all honest folds in
the published view. Their challenges may depend on the outside
openings and `V`. The rule may inspect every folded layer before
choosing indices. For `m` indices, including repetitions, the schedule
requires `1 + 4m` reserve roots. The [two-coset construction](TwoCoset.lean)
separates every signed sample from its scaled domain. These theorems
fix one outside point. Public parameters may enter both rules.
Any dependence of public roots on secret draws requires a separate
argument.

[AdaptiveMerkle.joint](AdaptiveMerkle.lean) gives that argument in the
[ideal salted-tree experiment](AdaptiveBatch.lean). The public roots
may select the late policy. The resulting late view may select the
early weights and observer. The joint arithmetic view and roots may
then select Merkle openings. `indices_iff` characterizes the allowed
addresses in each tree. Every chosen address must occur in the view,
and `all` opens exactly those addresses in range.

The field branch, one outside point, cosets, reserve schedule, early
column layout, tree identities and heights stay fixed. Early and late
polynomial masks and free cells use independent uniform draws. The
ideal leaf labels and both salt tapes are independent of the arithmetic
draws and field selection. Opening choices precede external leaf
queries. For at most `a` such queries, the event error is bounded by
`3q/2^512 + a/2^256`. The selected variant also requires the one-input
selection law and a nonempty branch for a probability interpretation.
The proof makes no claim for a concrete hash or reuse of these tapes.

[ProtectedSelection.Protocol.joint](ProtectedSelection.lean) also allows the field
and outside point to depend on the commitment roots. The field selector
receives the bits root. The point selector receives the selected field
and the bits, trace and auxiliary roots. [ProtectedLabels.lean](ProtectedLabels.lean)
proves that changing later occupied labels cannot affect these choices.
[ProtectedStages.lean](ProtectedStages.lean) expresses the bit rows in terms of the
original words and early free cells. Native row bytes need the selected
field and fresh late cells and mask, but no outside point.

[SaltedBranch.lean](SaltedBranch.lean) fixes all salts before the first
commitment and conditions on one independent ideal label tape.
[ProtectedBranch.lean](ProtectedBranch.lean) proves both conditional populations
nonempty and bounds their event error. The [mixture](DependentMixture.lean)
weights label tapes equally even when the fields have different sizes.
For one checked record and at most `a` external leaf queries the
unconditional error is at most `3·2^254/2^512 + a/2^256`. The public
challenge tables may be fixed or sampled independently. No uniformity
of the resulting field or point is needed. Failures remain visible.

[ProtectedPrefix.checked](ProtectedPrefix.lean) replays both choices from the three
root words of every successful padded [reader](GoldProtocol.lean) frame.
It uses the v3 preimage, paired binding and all four rotation guards.
`privacy` requires a public script satisfying the arithmetic and
disclosure conditions at every successful field and point. It concerns
the ideal occupied-label experiment. The prefix correspondence does
not certify the remaining wire transcript or identify a concrete hash
with independent ideal labels.

[ProtectedDraws.lean](ProtectedDraws.lean) pairs each field's fold
challenges with its 512 draw words. [ProtectedSamples.lean](ProtectedSamples.lean)
derives the observer's point lists in draw order, including repeated
draws. Native words select opposite pairs. Each Gold word also adds
the two next-row points. [ProtectedPolicy.lean](ProtectedPolicy.lean)
turns these lists into legal addresses for all five trees and proves
that both generated views pass the address check.

[ProtectedStreams.lean](ProtectedStreams.lean) takes the native
challenges and indices from [GoldLateHonest.draw](GoldLateHonest.lean).
Only the first three protected roots enter this draw. The Gold list
comes from [GoldFriBuild.build](GoldFriBuild.lean) at a supplied public
context. Dummy paths keep the arithmetic simulation total on sampler
failure. Only successful draws identify the wire indices, so a
renderer must preserve the failure outcome.

[FriVector](FriVector.lean) computes both sets of FRI layers directly
from arrays of evaluations in coset order. It pairs opposite entries,
commits the current array before the draw and squares the generator
and shift for the next round. The compiled fold builds a geometric
sequence of weights once per round. `next_fast` proves equality with
the pointwise pair formula for the same challenge and input vector.
On fitted mixed vectors, `late_eq` and `native_eq` recover the late
tape, transcript and scalar batches.
`early_eq` compares all early layers on their domains and `early_stream`
covers their serialized bytes. These equalities preserve sampler
failures and all 512 ordered queries. With N input cells the retained
nonterminal arrays contain 2N−4 cells. This count excludes the terminal,
Merkle data and temporary storage. The results concern the typed ideal
model and assume the supplied vectors satisfy the stated degree bounds.

[FriEnvelope.render_eq](FriEnvelope.lean) specializes this calculation
to the ideal padded frame. The direct inputs are public roots, an
outside opening, both mixed arrays and the five protected batches.
For the stated geometry and degree hypotheses the array computation
returns the same optional frame bytes. It also yields the same query
tapes used to select the protected rows. This result assumes those
typed inputs are available and does not bound the cost of sampling
them or justify a concrete implementation of the ideal hash.

[ProtectedPrivacy.joint](ProtectedPrivacy.lean) specializes the ideal
experiment to one padded frame or an explicit failure. The
[setup](ProtectedSetup.lean) builds the schedules from the public plan,
field and point. It requires at most `2^15` late rows and
`scalarBytes + 2048 < 2^18`. [ProtectedWeights.lean](ProtectedWeights.lean)
uses the 25 native and 177 early weights and rejects either sampler's
failure before invoking the [envelope renderer](GoldEnvelope.lean).
Both generated views use exactly the five trees' draw-derived openings.

For a valid checked record, every event on this byte output differs
from the public simulation by at most `3·2^254/2^512`. This comparison
retains aborts and uses zero additional leaf queries. Its occupied
labels, salts, free cells and masks are independent draws in the ideal
model. The public suite, parent oracle and background replies are fixed.
The result does not assert equality in law with the native RNG or
privacy of a concrete hash implementation.

[SimulationStep.prepare](SimulationStep.lean) describes the witness-free
sampler for the serialized frame or failure. It reads ideal leaf labels,
computes five roots and runs the public field and point selection. A
rejection returns no frame. Otherwise the selected field determines
the alphabet for a [second tape](SimulationTape.lean). The sampler
computes the arithmetic view with zero private inputs, reads only
the requested rows and salts, and reconstructs missing subtrees from
the ideal labels.

`SimulationStep.model_perm` proves equality in distribution with
`ProtectedPrivacy.model`, including refusals. The list of all tapes
and the common denominator for different field sizes are used only to
state the law. One draw does not enumerate either population.

[SimulationCost.lean](SimulationCost.lean) counts the random inputs and
protected-tree operations. For native trace length `L`, early length
`N` and `h` spare native rows, the five trees have `S = 8L + 12N`
leaves. The initial reduction uses `S` independent 256-bit labels and
`S−5` parent calls. A selected branch takes `S` independent salts,
`2L + 3 + 3h` uniform native elements, one Goldilocks element per free
cell and `6N` more for the cubic mask. At most 7,168 distinct row
payloads are requested. Ordered addresses plus the leaves covered by
missing siblings total at most `S`. These are counts in the ideal field
and label model. The arithmetic and FRI functions retain their formal
specifications. No concrete RNG or end-to-end runtime bound is assumed.

[SimulationBranch.one](SimulationBranch.lean) implements a selected
branch on one finite tape. [SimulationMasks.prepare](SimulationMasks.lean)
transforms the independent native and cubic coefficient blocks into
two arrays. The vector folds use these arrays directly. Adaptive reads
share a [field-point index](FastMask.lean) for each array. Repeated
points give the same entry and off-domain points give zero. The
[reserve index](FastReserve.lean) addresses the column-major native
tape by its first occurrence of each spare root.
`prepare_eq` identifies both arrays and both lookup functions with the
original tape decoder and [SimulationDrive](SimulationDrive.lean) inputs.
[SimulationVector](SimulationVector.lean) runs the native and early
vector folds and retains the challenges, row indices and frame data.
The same indices select both the serialized rows and the ideal leaf
oracle used by the continuation. A sampler refusal still runs the
observer with no frame.

The pointwise equalities cover both masked functions, the opening
addresses, the optional serialized bytes and the typed observer's
result. `SimulationBranch.branch_perm` identifies the resulting
symbolic population with `OrdinaryPrivacy.branchModel`. One branch
does not enumerate that population or select an off-domain polynomial
extension. These results assume the ideal inputs and public setup.
They give no concrete entropy, privacy or running-time guarantee.

[SimulationLate](SimulationLate.lean) evaluates the outside claims
and reconstructs both late cosets using shared polynomial transforms.
[SimulationRows](SimulationRows.lean) extends each of the 35 early
columns once, uses the verifier's cached public tables, and recovers
the two mask values for each draw. The pointwise proofs preserve the
four-row order, including duplicates and cyclic rotations, even when
the script uses fallback draws on refusal.

[ProtectedPrivacy.jointWith](ProtectedPrivacy.lean) lets the observer
choose up to `n` protected-leaf queries after receiving the frame or
failure. Each query may depend on all previous replies. Equal serialized
outputs give the same query program. The event bound becomes
`3·2^254/2^512 + n/2^256`. Field and outside-point failures use the
same background oracle in both populations. A failed renderer inside
an established branch uses that branch's ideal experiment.

[ProtectedPrivacy.jointInterrupted](ProtectedAbort.lean) also allows the
real oracle to retain the bits tree on field failure, or that tree and
the two native trees on outside-point failure. No openings are released
in those cases. At fixed labels the interrupted row population may
depend on the witness but must be independent of the salt tape. The
same event bound applies. These results concern queries after the
release or failure. They do not model direct access to the prover's
internal calls, arbitrary interruptions during a script or repeated runs.

[ProtectedCongruence.lean](ProtectedCongruence.lean) proves that
changing replies only in the salted leaf domain preserves the native
weights and late commitment inputs. For the same parsed plan, public
roots, arithmetic view and opened packets,
[Agrees.bytes](ProtectedViewSuite.lean) gives identical serialized
output or failure in both suites. This equality requires agreement on
all other inputs and output lengths, including the public node calls.
[Agrees.output](GoldOutputSuite.lean) carries the equality through the
honest script. At fixed arithmetic draws, data, salt and label tapes,
the observations, requested indices and protected packets agree.

[PublicSupport.of_width](PublicSupport.lean) reduces agreement on
bounded stream prefixes to one sufficiently long reply per address.
The finite list includes every byte string up to the bound for both
engines. [PublicPrefix.prefix_bound](PublicPrefix.lean) gives a
single bound for the field selection and the outside-point draw,
uniform over all 32-byte nonces and prior roots. It includes source
and compiled plan digests, the paired commitment and up to
`32 * fuel` output bytes per rejection stream. Failed selections
and exhausted draws are preserved. The enumeration serves as a
finiteness proof and grows exponentially in the byte bound.

[ProtectedInputs.lean](ProtectedInputs.lean) proves that the parsed
source and compiled plan fall outside the salted leaf domain. The pin,
field selection and outside-point draw also agree, including refusals.
[ProtectedOracle.lean](ProtectedOracle.lean) derives all five roots
from ordinary leaf queries in stage order. The native field header is
part of each native leaf key. Parent calls stay on the public suite.

For a supported zero-cap plan, [Instance.experiment](ProtectedOrdinary.lean)
fixes a checked assignment, the prover's draws and a 32-byte nonce
absent from the supplied history. The finite support covers every
possible occupied leaf and any listed extra queries. Sampling independent
labels at occupied sites gives exactly the same joint distribution of
the frame or refusal and the entire finite leaf oracle as ordinary
queries. Every emitted frame verifies under the corresponding suite.
This uses coherent public XOF replies of the requested lengths. Nonce
freshness is a premise, and the equality concerns the ideal oracle.

[ProtectedXof.ordinary](ProtectedPool.lean) compares the installed
suite with an ordinary [finite XOF](NativePool.lean) on a fixed
manifest. For any finite set of nonces, [manifest closure](ProtectedManifest.lean)
includes every possible occupied leaf and any requested extra inputs.
Sample the public XOF and the typed leaf table independently. The
[coordinate swap](ProtectedXof.lean) exchanges only the first 32 bytes
of each recognized BLAKE3 stream with its leaf word. It preserves
all later blocks and every SHAKE input. The resulting population of
whole suites is a permutation of equally many copies of each ordinary
suite. Short reads, repeated reads and adaptive choices therefore share
one table. The comparison includes the zero extension beyond the finite
manifest and block horizon. It does not model a concrete hash.

[ProtectedOverlay.lookup](ProtectedOverlay.lean) decodes the actual
tag, nonce, tree header, index, salt and payload. Native headers keep
all 32 bytes of the modulus. Decoding does not test primality. The
[raw observer compiler](RawPrivacy.lean) therefore works on arbitrary
byte requests, including headers for uncertified moduli. On a closed
manifest, [routing](ProtectedRouting.lean) can exchange only a subset
of the framed streams. [ProtectedResponses.observations](ProtectedResponses.lean)
proves that using all syntactic addresses or just the certified ones
gives the same joint distribution of the honest output or refusal
and any observation of the entire suite. The comparison fixes the
public nonce, checked input and producer coins.

[ProtectedNonce.replay_bound](ProtectedNonce.lean) fixes an adaptive
byte program and its earlier oracle history before drawing a fresh
uniform 32-byte nonce. For `h` prior nonces and `q` earlier BLAKE3
calls carrying a protected row or node tag and a full nonce,
the probability of reuse or overlap is at most `(h+q)/2^256`.
The count includes malformed requests with those prefixes. Outside
this event, the installed leaf oracle preserves every previous reply
at every width and replays the program with the same result. The
`keys_nonce` lemma allows the history to depend on the preceding
three 64-byte words. The bound includes refused attempts.

[OrdinaryPrivacy.experiment](OrdinaryPrivacy.lean) samples a common
prover tape, independent salts and an ordinary finite leaf oracle.
The same populations work for every assignment passing `Record.check`
on the compiled plan. Each reachable field receives its prescribed
coin distribution, even when the number of tapes depends on the
field. The witness-free model receives only the public setup, observer
and oracle support. For any event after up to `n` adaptive typed leaf
queries, the probability difference is at most
`3·2^254/2^512 + n/2^256`, including refusals at every stage.
`OrdinaryPrivacy.observed` chooses support for a fixed observer before
the witness, covering every continuation after a refusal or any frame
within the 8 MiB limit. The lists establish finite probability laws
for one fresh nonce. This theorem makes no claim about concrete hash
functions or the implementation of the random tapes.

[OrdinaryPrivacy.source](OrdinarySource.lean) starts with any assignment
accepted by the decoded plan. The compiled input preserves those values
in order and appends the canonical comparison witnesses. The same public
model covers refusal and bounded adaptive leaf queries. Every emitted
padded frame passes [GoldCRTReader.verify](GoldCRTReader.lean) with the
same installed oracle.

[SingleRelease.single](SingleRelease.lean) compares one ordinary padded
issuance with a witness-free model. Both observations include the
pre-release log and result, the optional frame, and the continuation’s
log and result. The continuation may use the entire earlier transcript.
For `Q` earlier requests, `N` later requests and `h` prior nonces, the
event probability difference is at most
`3·2^254/2^512 + (Q+N+h)/2^256`. The nonce is an independent 32-byte
draw. Reuse, early overlap and every refusal remain in the experiment.

The proof fixes a finite XOF product and prover tapes before the
checked assignment. It covers all observer reads and the five protected
leaf families, plus any supplied public addresses and block horizon.
Unallocated coordinates are zero. Each nonce gives the same ordinary
suite law. Every emitted frame verifies on the suite used for both
observer logs. The bound concerns one ideal release and makes no
claim about concrete hashes, prover randomness or repeated releases.

[SingleRelease.finite](ReleaseSupport.lean) also derives a finite
public support and output width for honest issuance from the source,
plan and retry fuel. It combines those coordinates with the observer
manifests before sampling. At fixed prover coins and protected leaf
table, any coherent completion of the public streams beyond those
coordinates gives the same two logs, results and optional frame.
This includes field, outside-point and later sampler failures. The
argument establishes dependence of the observation on a finite set
of bytes. It does not enumerate an internal call trace.

[BatchRelease.batch](BatchRelease.lean) handles a fixed number `r` of
padded attempts on one supported zero-cap plan. Each attempt may use
a different checked assignment, fixed before any draws. One adaptive
program runs first. A second receives its full trace and result and
the ordered list of optional frames, including every refusal. Both
programs and all writers share one ideal oracle. The observation
includes both traces, both results and the frame list.

For at most `Q` earlier calls, `N` later calls and `h` prior nonces,
the event probability difference from the [witness-free
model](BatchModel.lean) is at most
`3r·2^254/2^512 + (r(Q+N+h) + r(r−1)/2)/2^256`.
[BatchManifest.plan](BatchManifest.lean) derives the call bounds from
the programs. [BatchNonce.budget](BatchNonce.lean) charges each
independent 32-byte nonce draw against earlier calls, the prior list
and earlier draws in this batch. [BatchRows.conditional](BatchStep.lean)
replaces one attempt at a time with the other tables fixed. This
charges the full later call budget for each replacement.

The real writers use independent private tapes and salts. Even if a
nonce repeats, all uses of it see the same table, the oracle keeps
its uniform law and [every emitted frame verifies](BatchRows.lean).
The prior list only enters the nonce bound. The theorem does not
condition on successful attempts or cover adaptively chosen witnesses.

[BatchAdaptive.adaptive](BatchAdaptive.lean) lets the observer request
the next attempt, read the oracle or stop after any reply or release.
A refusal consumes a position and the observer may continue. The
transcript records each call and each requested outcome in order.
Trying to exceed the cap ends the interaction without a final result.
The bound uses the cap `r` and counts every oracle read after the
prelude against `N`, including reads between attempts. Both the
actual interaction and its witness-free model are projections of the
corresponding batch experiments with fixed assignments.

[BatchPolicy.adaptive](BatchPolicyBound.lean) allows a private
[policy](BatchPolicy.lean) to choose the next checked assignment
from the first program’s log and result and the public events so far.
The observer sees the same chronological transcript as before. The
choice itself stays private. The policy has no separate oracle access.
`BatchPolicy.checked` lifts original assignments passing `Record.check`
at every history to the compiled plan.

For the same cap and call bounds, the event difference from one
policy-independent model is at most
`3r·2^254/2^512 + r·(Q+2N+h+(r−1))/2^256`.
[BatchPolicy.focus](BatchPolicyReplay.lean) determines the earlier
history with the current table omitted. A fresh nonce can overlap
one of the `Q+N` earlier reads, the prior list or any of the other
`r−1` positions. Outside this event, installing the table preserves
all earlier choices and fixes the current input before its draws.
The proof charges another `N` reads for the continuation. Refusals
and overlap events retain their original probabilities.

[SimulationRelease.run](SimulationRelease.lean) takes the public
prefix, both programs, a query budget, ideal leaf labels and a
background oracle. It passes the first log and result to the second
program. A field or point failure still runs that program on a refusal.
Otherwise the selected continuation takes one salt tape and one typed
arithmetic tape. Neither step enumerates observer histories or tapes.

`SimulationRelease.finite` transfers the same event bound to this
sampler on the same finite space. Its proof preserves the conditional
mass of each branch even when selected fields have different sizes.
`SimulationRelease.complete` also accepts a separately justified
budget. The finite populations and the inferred worst-case budget
are symbolic. The sampler assumes access to the stated ideal draws.

[SimulationDemand.run](SimulationDemand.lean) replaces that background
table with an independent stream of uniform 256-bit words. The
[interpreter](SimulationBackground.lean) reads the next word only on
the first background query for a site, salt and full framed row.
It reuses that answer for repeated queries. The number of words read
and entries stored is at most the number of background queries reached,
including those after refusal. These bounds count words and lookups.
They do not bound the cost of hashing or comparing each row.

[SimulationCoverage.covered](SimulationCoverage.lean) proves that
the finite manifest covers every compiled continuation. Neither the
manifest nor its list of keys enters the sampler. With the same public
suite and ideal randomness assumptions, `SimulationDemand.ideal_eq`
gives identical event probabilities for the two simulators and
`SimulationDemand.complete` transfers the single-release bound.

[SimulationBytes.run](SimulationBytes.lean) takes a checked public
source, a supplied XOF suite, both programs, a protected-read budget
and five independent byte blocks. In order these hold the 32-byte
nonce, leaf labels, deferred background replies, salts and field
draws. The [selector](SimulationIndexed.lean) computes the five roots
from labels. Only a successful selection and outside draw trigger
the [field sampler](SimulationFields.lean). One native rejection scan
fills the mixed mask, three seeds and reserve values. A second scan
takes Goldilocks elements from the unread suffix. Exhaustion runs
the continuation on refusal and retains the prelude log and result.

The equivalent contiguous layout in `SimulationBytes.replay` uses
`32·(1 + 2S + N) + 96·(u + L) + 24·(v + L)` bytes, where
`S` is the number of sites, `N` the later query allowance,
`u = nativeCount P` and `v = earlyCount P` from
[SimulationCost](SimulationCost.lean). For `L = 256` the allowance
is at most `491,813,184 + 32N` bytes. Resident memory also includes
intermediate arrays, logs and proof bytes. The [indexed block
reader](SimulationWords.lean) decodes 32 bytes per lookup.
[SimulationBytes.access](SimulationByteRun.lean) proves that at most
7,168 salt positions can matter on a run. These positions are fixed
before any salt or background answer. The background needs only the
prefix used by the distinct keys reached, at most `N` words.

[SimulationSetup.run](SimulationSetup.lean) counts the simulator’s
public setup calls and returns exactly the observation of
`SimulationBytes.run`, including on refusal. For `S` sites and fuel
`f`, the five trees need `S−5` parent calls. Selection and outside
sampling use at most 11 fixed digests, 100,000 SHAKE requests and
`128f` further BLAKE3 requests. The [counter](SimulationTraffic.lean)
charges every longer prefix in full, up to `16f(f+1)` requested bytes
per outside counter. At fuel 256, setup therefore uses at most
3,540,646 calls and 246,994,112 requested output bytes across all
supported sizes. This excludes message construction, the observers
and the later arithmetic and FRI stages. The counters are internal
measurements and do not enter the observer’s transcript.

[SimulationContinuation.run](SimulationContinuation.lean) feeds that
setup into a [measured arithmetic pass](SimulationChallenges.lean).
Its second counter covers adaptive challenges and path blocks. Both
counters are private. Discarding them gives exactly the observation
of `SimulationBytes.run` for any supplied suite and tapes. A setup
refusal or field-tape shortage consumes no continuation draws. A
failed weight scan still pays for the independent folds that run.

The [native weights](SimulationWeights.lean) include the second read
of 15 ordinary weights. Together with the [FRI folds](SimulationFolds.lean)
this allows at most 56 native rejection scans, 22 requests of 2,048
bytes including the second native path block, and one 8,192-byte
request for all 177 Goldilocks weights. At fuel 256 the continuation
therefore makes at most 14,359 such calls requesting at most
59,002,880 output bytes. This excludes deterministic framing,
context and Merkle digests, observer traffic and the cost of
constructing messages or computing hashes.

[SimulationWork.branch](SimulationWork.lean) counts a selected
execution with the existing vector folds. The two mixed mask
transforms produce at most 1,179,648 table entries and 23,199,744
butterfly output cells. Both transforms use the same
[strided traversal](FastExtend.lean). For a transform of length
`N = 2^k`, [SimulationWork.masks](SimulationWork.lean) counts
`N - 1` twiddle factors across all levels and `k * N / 2` scaled odd
terms, each reused in two outputs. The two FRI plays use at most 35
challenge invocations and 2,359,288 commitment leaf calls. Including native
replay gives at most 1,310,714 fold pair evaluations. The initial
five root reductions and missing sibling subtrees have the separate
`SimulationStep.parents` and `batch_work` bounds. Scalar opening paths
are covered by `SimulationWork.open_bound`. These counts exclude
arithmetic inside a cell, retries inside a challenge, dictionary
collision costs, XOF internals and observer computation. Request
and reply sizes also matter. Execution uses a supplied numeric
budget and does not construct the symbolic manifest or suite product.

[SimulationRun.run_bound](SimulationRun.lean) combines the setup and
challenge bounds with counts for one run on supplied byte blocks.
A setup refusal skips both [field scans](SimulationResources.lean).
If a scan runs out of bytes, the meter retains its partial count.
After both scans succeed, it counts row computations even if a later
check prevents packet emission.

The counters separate [mask transforms](SimulationTransform.lean),
the [late claim and sampled rows](SimulationLateWork.lean), weighted
columns, reserve visits, [early extensions](SimulationEarly.lean) and
[selector tables](SimulationTables.lean). They include FRI attempts,
replay and openings. The observer still runs on refusal. Under the
XOF law and the observer profile, [observed](SimulationRun.lean)
also bounds [requests and reply bytes](SimulationObserver.lean) in
both logs, including repeated protected lookups.

Erasing the counters gives exactly [SimulationBytes.run](SimulationBytes.lean)
on the same inputs. [distribution](SimulationRun.lean) gives a bounded
run for every observation in the [byte distribution](SimulationByteLaw.lean),
including refusals. [verdict](SimulationRun.lean) ties the reader's
answer to the same suite as the continuation. The counters are private
proof instrumentation. They count selected operations and leave out
other work, including some digests and arithmetic within a cell.

[SimulationBytes.approximates](SimulationByteLaw.lean) bounds the
difference in event probabilities from the ideal conditional draws
by `2/2^L` for `L ≤ 512`. [SimulationBytes.production](SimulationBytePrivacy.lean)
compares the streaming v3 writer and the finite simulator on every
sufficiently large common ideal XOF allocation. With `L = 256`, `Q`
earlier calls, `N` later calls and `h` prior nonces the total bound is
`3·2^254/2^512 + (Q + N + h + 5)/2^256`. The five units cover three
writer scans and two simulator scans. The audit adds the reader's
`GoldFinish.perFile` allowance to the later probe budget.
`SimulationBytes.verdict` identifies the reader's result on the
continuation's coherent suite. [GoldShared.Padded.bytes](GoldSharedBytes.lean)
transfers the shared experiment's acceptance estimate on the same
support and horizon, including signed and unsigned claims and all
refusals. These laws assume independent uniform bytes and ideal
streams. They imply no privacy guarantee for a concrete hash or RNG.

[GoldAdmissionBytes.release](GoldAdmissionBytes.lean) lifts that
one-attempt comparison to the actual writer and reader in a
[linked case](LinkedBatch.lean). Apply it to `c.source.link` for
[arithmetic files](GoldAdmissionBatch.lean) or `c.link` for
[marked disclosures](GoldAdmissionAdaptive.lean) and
[LF graphs](GoldLFAdaptive.lean). Each link relates a checked original
input to its effective assignment before sampling. Tape lengths and
the refusal bound use the effective plan even after lowering.

The theorem fixes one allocation for every eligible input. It compares
the [outer observations](GoldProjection.lean) with the finite byte
distribution on that allocation, retaining the public data and plan,
both logs, the probe result, the optional proof and the verdict.
A refusal still invokes the probe and reports false. Every simulator
view has a bounded run and a replay of the continuation and outer
reader on a common suite. The bound on emitting a rejected proof is
separate from the bound on all false verdicts, which includes refusals.

[GoldAdmissionStream.observations_eq](GoldAdmissionStream.lean)
identifies the entire ordered list of observations from the two
handle loops with this population, including multiplicities. An outer
`none` would mean a preparation or read failure. Every entry is
`some`, even when the inner proof is absent. The audit still comes
from the existing verifier program. The last bit comes from running
the prepared reader on the delivered bytes, or is false on refusal.
`release` uses the same simulator and error for all eligible calls.

[BoundedRead.Reliable](BoundedRead.lean) requires a successful result
for each legal primitive read as well as the cursor law. Under that
assumption, `padded_full` rules out a short read given the full
allowance, with any further suffix. Under the XOF law, `streamed`
also gives acceptance and EOF for any handle opened on the exact
returned bytes. [arithmetic](GoldAdmissionStream.lean) discharges
preparation for plan-only and unmarked queries. [marked and spine](GoldSourceStream.lean)
preserve the disclosed case bytes and LF claim respectively. Supplied
graphs and source-only search use the same LF record link after
successful preparation. OS entropy, hash implementations and storage
remain external.

[GoldWriterReads.prefix_draws](GoldWriterReads.lean) gives every
checked assignment on the effective plan the same initial draws for
keys, nonce, salts and the first Gold block. Fix the plan text, fuel,
hash suite, tape and initial state of a reliable entropy handle.
`same_requests` equates the list of primitive request sizes when the
optional native field selection and the decision to scan the remaining
Gold block agree. The log includes retries, fragmented reads and any
request that encounters premature EOF. `same` also preserves final handle
state and short-input status while forgetting the optional proof.
Neither conclusion requires emission.

For an emitted proof under the XOF law, `issued_schedule` identifies
both decisions. The writer entered the final scan, and
[GoldProtocol.readChecked](GoldProtocol.lean) recovers the same native
selection from the effective plan text and proof. With the same tape
and reliable handle, `issued_requests` therefore replays the entire
request list without the assignment. A refusal supplies no such file.

[GoldPaddedWriter.prove](GoldPaddedWriter.lean) consumes one finite
random byte tape and returns a v3 frame with the unused suffix. The
[source and first commitment](GoldPaddedStart.lean) fix the retained
bytes and the padded bit tree before field selection. Native trace
and auxiliary roots precede the outside draw. The native fold must
succeed before the writer reads helper pads and cubic coefficients.

[GoldPaddedWriter.sound](GoldPaddedReceipt.lean) proves that every
successful call starts from a checked assignment and its output passes
the public padded reader on that source. Replacing the unused suffix
preserves the proof and returns the new suffix. The
[read relation](GoldPaddedCursor.lean) accounts for rejected words.
`complete` assumes enough bytes and successful public draws on the
actual branch. The [table identities](GoldPaddedBindings.lean) and
[frame equality](GoldPaddedProof.lean) connect the executable arrays
to the honest arithmetic and all five protected openings. These claims
require coherent XOF outputs and make no assumption of prior verifier
acceptance. They do not establish freshness of a supplied tape.

[GoldPaddedRate.complete](GoldPaddedRate.lean) counts successful runs
of the streaming program whose output passes `GoldCRTReader.verify`.
It uses a supported zero-cap plan with at most 2^15 native rows,
`scalarBytes + 2048 < 2^18`, and a valid `Record.check` assignment.
The native sampler has fuel 256. The independent byte tape has exactly
`GoldPaddedStream.limit P` bytes. One finite ideal XOF table supplies
all public calls, with independent 8,192-byte prefixes for each
supported engine and input pair.

The probability of failing to issue a verifiable file is at most
`(M / 2^256)^100000 + (2^20 + 68) / 2^256`. Here
[`M`](GoldSelection.lean) counts 32-byte candidate blocks rejected by
the masked Proth test. The selector term remains symbolic. The second
term is below 2⁻²³⁵. In units of 2⁻²⁵⁶ it includes 3 for the ordinary
outside loop, `2^20 + 1` for [testing the rotated coset once](GoldPaddedOutside.lean),
41 for [native weights and folds](GoldPaddedNativeCost.lean), 20 for
[cubic weights and folds](GoldPaddedCubicCost.lean), and 3 for exhaustion
of the private byte tape. The proof includes refusals. It makes no
estimate for operating-system read errors or concrete hashes.

[GoldWriterRelease.finite](GoldWriterPrivacy.lean) compares one call
of the [streaming v3 writer](GoldPaddedStream.lean) to
`SimulationRelease.ideal`. The real experiment uses one finite ideal
suite and one independent, uniformly random byte tape of length
`GoldPaddedStream.limit P`. The observer sees its earlier log and
result, the optional file and the continuation’s log and result.
For `Q` earlier calls, `N` later calls and `h` prior nonces, the event
probability difference is at most
`3·2^254/2^512 + (Q+N+h+3)/2^256`. The observation excludes the
cursor, unused suffix and elapsed time. No branch retries issuance.

[GoldWriterScan.through](GoldWriterScan.lean) bounds an unfinished
scan needing `k` samples after `m` words by `2^k·(3/4)^m`. Every
continuation must satisfy its bound at all sufficient remaining
lengths. [GoldWriterScan.issued](GoldWriterLaw.lean) applies this
argument to the bit, native and final Goldilocks segments in order.
The length calculation allows `3(k+L)` words per segment, adding
at most `3/2^L` overall for `L ≤ 512`. The writer uses one cursor
across all three scans. Its public stream allowance uses `L = 256`.

[GoldWriterSpace.prepare](GoldWriterSpace.lean) fixes a joint draw
population before field selection. [GoldWriterOrdinary.align](GoldWriterOrdinary.lean)
identifies each branch with typed issuance, including refusals.
[GoldWriterPool.pooled](GoldWriterPool.lean) preserves the law of the
shared suite even when table sizes vary by nonce.
[GoldWriterRelease.compare](GoldWriterRelease.lean) then transfers
the entire observation. `GoldWriterRelease.audit` includes verifier
and audit traffic in the later call budget.

[GoldWriterBatch.adaptive](GoldWriterBatch.lean) extends the
history-dependent policy theorem to the streaming v3 writer.
Each of at most `r` attempts uses an independent uniform tape of
length `GoldPaddedStream.limit P`. One finite ideal suite serves
all attempts and observer calls. With the same `Q`, `N` and `h` as in
`BatchPolicy.adaptive`, the event difference from the policy-independent
model is at most `3r·2^254/2^512 + r·(Q+2N+h+(r−1)+3)/2^256`.

[The one-attempt bound](GoldBatchAction.lean) applies at each public
history before the [next tape](GoldBatchRun.lean) is read. The
[projection](GoldBatchProjection.lean) preserves the ordered seeds
jointly with the oracle, including repeated nonces. This lets the
[alignment proof](GoldBatchAlign.lean) use that same oracle for each
writer. `GoldWriterBatch.same_caller` runs the observer unchanged with
simulated outcomes. Refusals remain visible and consume a position.
`GoldWriterBatch.verified` proves every actual receipt verifies on
the suite that answered all the observer’s reads.

[LinkedBatch.adaptive](LinkedBatch.lean) lifts the same result to a
byte writer and its public reader. Each interface proves two equalities.
Every eligible private file computes a checked physical assignment
whose canonical encoding gives the same writer output on every suite
and tape. On every proof the public verifier returns the physical
reader’s decision. Both applications fix the statement, padded plan,
attempt cap `r`, observer programs and prior nonce history before
drawing a suite or running the prelude. Each needs one eligible input.
One simulator and suite allocation then cover all allowed private
policies for those public parameters.

* [PublicBatch.adaptive](PublicBatch.lean) covers repeated publication
  and padded issuance for one canonical case. `Case.fromFiles` checks
  that specialization of the original plan and relation at those case
  bytes produces a plan the padded writer admits. Every selected full
  original record must publish that exact case. `PublicBatch.linked`
  proves that byte specialization yields checked values and restores
  the original assignment. The public output includes the case and
  residual plan bytes.
* [GoldSpineBatch.adaptive](GoldSpineBatch.lean) covers
  `--prove-gold-spine padded` and `--verify-gold-spine padded`.
  `Case.fromFile` checks the exact source bytes, the source compiler
  at the given path and padded admission. The public output includes
  the path, original source bytes including literate prose, and plan
  bytes. Each selected raw graph must pass `GoldSpineWriter.project`
  on this source. [The graph projection](GoldSpineProducer.lean)
  supplies the checked reading and assignment for that target.
  The reader receives no graph. Ordinary LF replay alone can accept
  graphs outside the compiler’s supported projection.

At a request the policy sees the prelude log and result, followed by
earlier reads, proof bytes or refusals, and reader traffic in order.
It has no additional oracle access. `LinkedBatch.Allowed` imposes
eligibility only at actual requests, including requests whose writer
tape will fail. The proof uses a checked fallback to extend the
policy to unused histories. `LinkedBatch.adapt` proves that this
extension leaves every real transcript unchanged.

Both outputs include the prelude, chronological events, ordered reader
decisions and optional caller result. A caller may branch on the file
and decision. `audit_eq` connects each executed check to the public
verifier. A refusal consumes one attempt, reports false and makes no
verifier reads. A request exceeding the cap stops without a caller
result and preserves earlier verdicts. It selects no private input
and makes no reader calls. `honest` and `simulated` recover one
coherent suite for each run. Every actual emission verifies.

Use the `GoldWriterBatch` event bound above, counting reader and audit
traffic in `N`. With at most `M` other calls after the prelude,
`PublicBatch.audited` and `GoldSpineBatch.audited` permit
`N = M + r·23,212,055`. The same bound covers any simulated rejection
of an emitted file. Twice the bound compares two allowed policies.
These statements include unsuccessful attempts. They assume independent
uniform writer tapes and ideal XOFs.

[GoldBatchStream.run_eq](GoldBatchStream.lean) replays these clients
through the [prepared handle loops](GoldAdmissionStream.lean).
The client branches on the reader's actual verdict. The log uses
the same modeled verifier traffic as `LinkedBatch.online`. For
example, [stop_refusal](GoldBatchStream.lean) lets a caller make a
query, request a proof and stop on refusal. Only that first job needs
preparation. The result retains the query, the absent proof, one
false verdict and the caller's return value, even with slots left.

`observations_eq` preserves the entire ordered population. The
`arithmetic`, `marked` and `spine` instances use the original
eligibility conditions, including [mixed LF requests](GoldLFSearchPrivacy.lean).
The outer `none` for a read or preparation failure never arises under
those conditions, reliable reads and full independent tapes. Use
`transport` to carry an existing simulator comparison to the handle
observations with unchanged error. The replay assumes unchanged
proof delivery and excludes internal traces and timing.

[SimulationBatchBytes.replay](SimulationBatchBytes.lean) runs the
adaptive byte simulator with a supplied public suite. For effective
plan `P`, fix the attempt cap `r`, scan allowance `L`, prelude budget
`Q` and later budget `N` including verification. The tape uses

```
r * SimulationSlotBytes.size P L + 32 * (Q + N) bytes
```

It prepares all `r` [slots](SimulationSlotBytes.lean) before the
prelude, even if the caller stops early. Each has its own nonce,
optional frame and local answers. Refusal consumes one slot without
shifting later nonce offsets. The background draws a word only on
the first request for a key. When nonces repeat, the
[first matching slot](SimulationBatchProduct.lean) supplies the
answer even on a local miss. [stamp_inj](SimulationBatchRun.lean)
separates background keys by slot. [work](SimulationBatchRun.lean)
bounds fresh words by background requests and those requests by
`Q + N`.

[SimulationBatchStream.replay](SimulationBatchStream.lean) accepts two
indexed callbacks of type `Nat → Option ByteArray`. Supply all `r`
[packed slots](SimulationSlotArray.lean), each exactly
`SimulationSlotBytes.size P L` bytes. The second callback supplies
[32-byte blocks](SimulationBackgroundStream.lean) starting at index zero,
one per fresh background key. With no misses it receives no requests.
The result counts background requests and fresh draws separately.

The combined limit `Q + N` counts all oracle requests across the prelude,
caller and verifier, including public queries and cache hits. Replay
returns outer `none` if the limit is exceeded or a required block is
missing or has the wrong size. A simulated refusal appears as an absent
file inside a successful replay and the caller may continue. Slot
lookup closures can retain whole arrays. The cache, frames and logs
also occupy memory.

[distribution_close](SimulationBatchBytes.lean) preserves the law
of independent slot blocks and the shared background. [exact](SimulationBatchCoverage.lean)
justifies lazy replies across the prelude, caller and verifier.
For `L ≤ 512`, [close](SimulationBatchPrivacy.lean) charges at most
`2r/2^L` additional event error for the two field scans per slot.
[simulated](SimulationBatchBytes.lean) recovers a coherent replay of
each view, including early stops and refusals. See the
[adaptive bound](../SOUNDNESS.md#repeated-attempts-on-one-plan)
for the comparison with real policies. This covers public observations
on one fixed statement. It excludes caller computation, total runtime,
peak memory, operating-system failures and concrete hash security.

[Series.audited](SeriesAudit.lean) fixes an ordered list of `r`
[links](LinkedBatch.lean) on one finite ideal suite. A caller can
request an LF proof, read the oracle and request an arithmetic proof
only after the first reader accepts. [Series.Issued](SeriesCaller.lean)
requires one eligible private input per link before the prelude, even
for an unused suffix. The caller can adapt and stop. The private
inputs and statement order stay fixed.

[Series.pairwise](SeriesPrivacy.lean) compares two such lists.
[Series.bytes](SeriesBytes.lean) exposes the nonce vector from
independent writer tapes of possibly different lengths. For distinct
nonces, [projection](SeriesProjection.lean) preserves the joint law
of the suite and all files, up to uniform repetition. The proof
retains repeated draws and charges them in the collision bound.
[Series.point](SeriesConditional.lean) replaces one position at a time
with every other plan’s tables still installed.

[Privacy.disclosed](SeriesAudit.lean) includes each link’s public
data and effective plan bytes. The [event bound](../SOUNDNESS.md#different-statements-on-one-suite)
has numerator `2·(BatchRelease.error r Q N h + 3r·2^256)` over `2^512`.
Here `Q` bounds prelude calls, `h` counts prior nonces and `N` includes
[reader calls](GoldFinishCost.lean). The comparison is pairwise and
does not require a byte simulator.

[SeriesSimulator.Release.audited](SeriesRelease.lean) gives a common
byte simulator for that schedule and caller. For effective plans
`Pᵢ` its [tape](SeriesSimulatorBytes.lean) contains one
`SimulationSlotBytes.size Pᵢ 256` block per position, followed by
`32·(Q+N)` bytes for the shared background. All slots are prepared,
even if the caller stops early. [Lookup](SeriesSimulatorRun.lean)
uses the first slot that recognizes the protected query at its own
table heights. A local miss consults that position’s background.

[The model proof](SeriesSimulatorModel.lean) fixes the suite and nonce
vector and recovers the joint law of the independent tables, including
repeated nonces. [SeriesSimulator.close](SeriesSimulatorPrivacy.lean)
charges the two field scans per position. For scan allowance `L ≤ 512`
the comparison costs half the pairwise bound plus `2r/2^L` with
blocks sized at `L`.
This covers the visible transcript and public statements. It gives no
time or memory bound for the caller or the simulator.

[Series.Adaptive.audited](SeriesAdaptiveRelease.lean) keeps the
public schedule and lets the writer select private bytes at each
attempt. The [policy](SeriesPolicy.lean) sees the prelude and the
prior public events. For example, [following_allowed](SeriesAssignment.lean)
lets the first file or refusal determine the second input on another
link. The caller still decides whether to request that second proof.

[recorded](SeriesOnline.lean) ties every requested frame to the
physical writer on that link’s tape. For a prefix of `m` attempts,
including refusals, [tape_bytes](SeriesOnline.lean) counts the sum of
`GoldPaddedStream.limit Pᵢ` over those positions. A stop leaves the
remaining inputs unqueried. The comparison requires an eligible
input to exist for each link. The actual policy needs to supply one
only at reached requests. [adapt](SeriesAssignment.lean) proves the
values used to complete other histories have no effect on real outputs.

The [adaptive comparison](SeriesAdaptivePrivacy.lean) charges the
postlude allowance twice, once for the preceding history and once for
the full observation. The public byte simulator and its tape length
stay unchanged. [fixed_eq](SeriesAssignment.lean) recovers the exact
original publication distribution for fixed inputs, preserving its
sharper [bound](../SOUNDNESS.md#different-statements-on-one-suite).

[SeriesCommands](SeriesCommands.lean) prepares each position using
the arithmetic, marked, LF graph or LF search interface. The
[handle runner](SeriesStream.lean) distinguishes a preparation or
read error from a sampler refusal. A refusal records no file and a
false verdict. A request beyond the schedule keeps earlier verdicts
and returns no client result. A request with a scheduled position
but no tape has no transcript result.

[`SeriesDispatch`](SeriesDispatch.lean) covers the ordinary padded
`GoldSpineDispatch` reader and writer. `Case.jobs_iff` characterizes
successful preparation across earlier file and module plans, sequences,
open equations, correlated comparisons and supported permutations.
`Case.unique` fixes the case from its public source. `Case.report`
retains the selected claim and exact reader even when no request works.

[`SpineAcquire.dispatch`](SpineAcquireSound.lean) connects the
[CLI inputs](SpineAcquire.lean) to those same padded jobs. Given a
successful open and reliable finite reads, `selected` recovers the
entry's original UTF-8 bytes and classifies them using the supplied
path. An imported source uses the sibling list returned by the loader.
A terminal public route stops before opening a graph. Otherwise a
supplied graph needs its own successful open and reliable cursor.
The writer prepares a job exactly for an eligible request, and the
reader reports the selected claim. These statements leave file lookup,
sibling discovery, storage and native execution outside the model.

[`SeriesSequence`](SeriesSequence.lean) indexes requests by a private,
reversible tag so even an empty graph stays distinct from search.
`Dispatch.command_ready_iff` uses the actual writer on the observed
history. `issued` and `verified` relate its bytes and the reader's
verdict to reliable handles. `Dispatch.release` specializes the
[adaptive comparison](../SOUNDNESS.md#choosing-each-private-input-from-the-public-history)
with the same budgets and charges as `Stream.audited`.
`Dispatch.release_of_job` takes a successful preparation as evidence
that this public source admits an eligible request.

For commands whose successful jobs certify input readiness,
[`Stream.allowed_iff`](SeriesStream.lean) equates eligibility at
reached histories with the absence of outer errors in the actual
stream population. `Dispatch.disclosed_iff` proves this for LF
including public data and plan bytes. Under that condition
`observations_by` preserves every outcome and its multiplicity.
The [transfer](SeriesStreamRelease.lean) adds no error.
Each writer may read less than its tape allowance. The public log
records verifier traffic, excluding entropy reads and file read sizes.

[GoldEnvelope.emits_iff](GoldEmission.lean) characterizes emission
after the selector and outside-point checks. With the public row
limits, correct XOF lengths, a nonzero shift, a 32-byte nonce, the
[degree and claim conditions](GoldAvailable.lean) and five matching
bounded openings, the writer emits exactly when the
[weight and fold samplers](GoldRefusals.lean) avoid refusal on that
branch. Successful emission alone rules out those refusals.
[Scalar layer bounds](GoldSizes.lean) and [protected opening
bounds](GoldParts.lean) give [limits](GoldReady.lean) of 2,392,000
late bytes and 4,923,096 early bytes. The 281 framing bytes bring
the maximum to 7,315,377 bytes, within the 8 MiB cap.

[GoldView.lean](GoldView.lean) couples the two masked views on one
fixed late schedule beginning at the outside point. Draw `3h`
independent 512-bit reserve words before selection and append their
little-endian bytes to the retained payload. `Script.observed` proves
that the three linear answers on those exact bytes are the first reply
of the late trace. This same reply determines the five verifier claims
and the early agreement statement.

The simulator samples the [late view](MaskedView.lean), recovers its
first reply, then runs the [early simulator](EarlyMixedView.lean) for
that reply. Early queries may use the visible late view. The public
weights and schedule are fixed. Free cells are independent uniform
draws in the early row field. Both polynomial masks are independent
uniform draws in their respective fields, separate from the reserves.
`Script.fixed` bounds the joint event error by `3h·q/2^512` from
reducing the reserve words. `Script.selected` gives the same bound on
one nonempty selector branch under [the one-input hypothesis](LateMask.lean)
for the header and body. This covers no Merkle roots, blinding or
authentication evidence. Reuse across branches, adaptive hashing and
further conditioning require separate arguments.

[GoldSample.accepted_ideal](GoldRun.lean) obtains the early frequency
premise from [ordered ideal draws](EarlyRun.lean). At each qualifying
point the early game uses the actual three requests and the same reply
as the late masked batch. For early domain size `n` and `m` actual
weights, the required acceptance rate is strictly greater than
`(m*(lost n + 1) + 2*n)/N + 2⁻¹³⁴`. The conditional challenge point
mass must be at most `1/N`. Using an extension field permits larger
`N` when justified by the sampling law. The late frequency, commitment
binding and transcript assumptions remain separate.
`GoldSample.ready` gives the honest folding strategy for the actual
three requests. The plain game starts from zero. The masked game fixes
one initial column before drawing the weights. The weight count is
unchanged, and the degree condition applies only to honest completeness.

[GoldComplete.complete](GoldComplete.lean) joins the two honest
constructions for an accepted source assignment. It allows any reserve
bytes, at most `2^20` body bytes, early domain width below `2^30` and
at most `2^15` active plus reserved late rows. The eight input columns,
including their padding, are fixed before prime selection. For every
certified selection it derives the native roots, ordered active rows,
reserve positions and a successful coset shift. The late table and mask
precede the outside draw. Each eligible point gives the actual five
claims and the same masked replies used by the early equations.

The late mixture uses sixteen weights. The early helpers and their
padding may be chosen after the late statement. Both layers allow
honest masks of degree below twice their respective row counts. Each
folding strategy works for every challenge list of the prescribed
length. Following that strategy gives a transcript checking both signs
of every query. This is conditional arithmetic completeness. It makes
no claim that prime or point sampling succeeds or that a concrete
packet is authenticated or hidden.

[ScalarOpening.reply](ScalarOpening.lean) uses only the retained
payload and three 64-byte reserve words. Their weights are the Lagrange
weight of the first reserve root expanded in radix 256. The late table
can still have `h` reserve roots. [ReserveFactor](ReserveFactor.lean)
factors each honest late correction as `Z R`, where `Z` vanishes on
active and alignment roots and `R` has degree below `h`.

[ScaledMix.recover](ScaledMix.lean) adds three tests per wire to the
sixteen late columns. For `U(x) = R(λx)` and claimed `r = R(u)` these
are `(U(x)−r)/(x−u/λ)`, `x^n U(x)` and `x^(2n−h) U(x)`. There are
strictly more than `3n` jointly agreeing points. The first quotient
gives a candidate of degree at most `2n`. The shifts force degree
below `n` and then below `h`. The decoded polynomial is unique across
outside points. Only the outside calculation needs `Z(u)`.

[ScalarSound.accepted](ScalarSound.lean) uses the early checks on
the replies after subtracting `Z(u)r` and the public biases. At least
`n` distinct qualifying points pin the trace to the decoded record on
every active row. The same projection cap then gives source acceptance
and exact comparison scratch. The triangle uses 202 prior bytes in this
layout. Authentication of the oracles and the probability of obtaining
the required frequencies remain separate obligations.

[GoldTrial.sound](GoldTrial.lean) bounds false acceptance in one
[linked trial](LinkedTrial.lean). The eight early columns stay fixed
through at most A candidate draws. The first passing candidate ends
selection. Exhaustion rejects. The late table and mask precede the
outside point. The claims and replies precede both batches. Each
completed late FRI history may choose different early helpers and
masks. All these branches reuse the same committed early columns.

Let n and k be the late and early row counts, C the retained projection
cap, m the early weight count, and N the early challenge denominator.
Write `L(x) = 2*⌊2x/6⌋`. The false acceptance fraction is at most

```
A*C/2^124 + (n−1)/(2^253−1−5*n)
+ max((16*(L(n)+1)+2*n)/2^253, (m*(L(k)+1)+2*k)/N) + 2^-134.
```

Both proof checks bound the same final acceptance event. When a
point lacks joint evidence, the proof charges either the late check on
that branch or the early check on its disjoint refinements. The
maximum needs no independence between the two checks. The theorem
assumes authenticated prior oracles and the stated conditional
sampling laws. It excludes binding failures, retries of the entire
trial and any replacement of ideal draws by transcript hashes.

[GoldRate.cubic](GoldRate.lean) specializes to zero projection cap
and N equal to the cube of the Goldilocks characteristic. The 35
columns and 59 rules cost 177 weights in masked mode and 188 in
plain mode. For n ≤ 2¹⁵ and k ≤ 2³⁰ the bound is 2⁻¹³⁴ + 2⁻¹⁵⁵.
For k ≤ 2¹⁸ the second term falls to 2⁻¹⁶⁷. These rates require
the conditional challenge law, including for extension-field draws.

[ReserveTrial.sound](ReserveTrial.lean) uses the same proof for
the scalar reserve. Use 25 late weights and replace the outside
denominator with `2^253−1−9*n`. Here k depends on the early body
with one scalar per wire, even when the late reserve has h rows.
The outside draw fixes one u. The three additional openings use
`u/λ` on the auxiliary oracles that were fixed with λ before the
draw. The same reduced claims feed the early check. `outside`
derives the conditional law from a uniform canonical field draw
filtered by the [two-coset tests](TwoCoset.lean). `cubic` gives
the same two numerical bounds above for this layout.

[GoldRetry.sound](GoldRetry.lean) covers adaptive retries in a
[single cache](LinkedRetry.lean). A pin denotes one fixed tuple of
eight early columns. Multiple pins and interleaved attempts may occur.
For any pin with a complete linked acceptance, one decoded record must
pass the source check with exact comparison scratch and answer **every**
passing early check for that pin, including abandoned attempts.
`false_accept` gives the source-only consequence.

Count first issues across all attempts. Let A and B bound candidate
draws and outside draws. For each side let W, F and T bound scalar
weights, scalar folds and ordered 512-path batches. The fraction of
tapes violating the guarantee is at most

```
A*C/2^124 + B*(n−1)/(2^253−1−5*n)
+ sum over both sides of
    (W*(L(r)+1) + F*(⌊2*r/6⌋+1))/Q + T/2^134
```

The late side uses `(r,Q) = (n,2^253)` and the early side uses
`(k,N)`. `counts` proves the stage limits and unique addresses.
`total_eq` sums the eight charges on a common denominator. An exact
cached response is free to reuse. A weight request must fix the
current mixed column and the remaining columns before its answer.
Each fold fixes its layer and each path batch fixes its full test.
The conditional laws in `Query.law` apply at first issue after all
prior observations. No independence across attempts is needed.
Binding roots to oracles, matching concrete transcript addresses to
these requests and realizing the conditional laws remain separate.

[GoldCRT.sound](GoldCRT.lean) lets the verifier require several
distinct certified primes for one early pin and a fixed profile. The arithmetic
threshold is more than the public cap, or a nonempty list with
product at least `2^B`. Here B is the smaller of the retained
residual and expanded first-failure bit bounds. The count test
implies the product test. For a lone multiplication with three
free slots, the count test needs three primes at width 256 and
nine at width 1024.

The primes may be chosen deterministically or adaptively. Each must
pass the two linked checks for the same eight prior columns. The
cache budget has no candidate requests, so set A to zero in the
retry formula. Count all other first issues across every prime and
attempt. The result concerns ideal soundness only.

[GoldPlainEarly.complete](GoldPlainEarly.lean) constructs the early
opening for one ordinary or CRT member from a checked retained payload.
The first root commits to the eight bit columns with zero padding and
is independent of the selected field and outside point. The helpers
depend on the late reply. [GoldPlainEarly.fits](GoldPlainFits.lean)
uses the local bit equations and a zero cubic mask to bound the mixed
polynomial's degree by `2n − 1`. Given a legal outside point, a 32-byte
late context and coherent XOF replies, successful sampling of the 177
weights and the reached fold challenges suffices. The reader accepts
the resulting nonempty opening, whose length is divisible by eight
and at most `5·2^20 − 249` bytes.

[GoldCRTPlain.sound](GoldCRTPlain.lean) specializes this argument to
the unblinded v1 bytes. The early equations are `.masked 0` with
177 weights and zero reserve. A batch concatenates LE32 lengths
and raw packets, with the same source and unsalted early root.
The per-packet nonce may vary. A repeated selector pin forces the
same characteristic. The field list comes from the verified packets.
Its entries must be distinct and its nonempty product must reach
the threshold. Exactly `cap + 1` packets suffice if distinct.

[GoldCRTReader.exact_count](GoldCRTReader.lean) recovers this batch
from an accepted positive-cap file. `bounded` limits it to five packets
of at most 8 MiB each, plus four bytes per length. The single-packet
verifier requires cap zero on its input, as proved in `legacy`.
[Plan selection](#lowering-wide-arithmetic) runs before packet decoding.

[GoldPlain.complete](GoldPlainComplete.lean) starts with a checked
assignment of a supported source, at most 16,384 active rows and
a retained payload below 2^18 bytes. The [retained record](GoldPlain.lean)
and the first eight columns are fixed before field selection. Given
`cap + 1` successful draws with distinct characteristics for positive
cap, it produces an accepted [plain v1 file](GoldPlainFrame.lean).
At cap zero the file contains one raw packet. Otherwise it preserves
the ordered nonce and field choices in a length-prefixed batch.

The proof identifies the [native packet](GoldPlainLate.lean) with the
honest trace, authenticated zero mask and FRI openings. Its context
determines the [helper and cubic openings](GoldPlainEarly.lean).
The hypotheses require a coherent XOF and successful public samplers
on the reached inputs. `GoldPlain.success_of` gives a sufficient
condition directly in terms of the field, outside-point, weight and
fold samplers. No acceptance or hash binding premise is needed.
This is conditional completeness for the Lean reader. It gives no
termination or privacy guarantee for plain issuance.

[GoldPlainTrace](GoldPlainTrace.lean) builds the native trace array from
the expanded record words. Its five columns use radix-two transforms
on the active rows and idle padding. `tabulated` identifies all fourfold
coset rows with evaluations of the honest trace. `initial_eq` gives the
trace and zero-mask roots, and `claim_eq` verifies Horner evaluation at
any outside point from the normalized inverse transform.

**Honest plain and CRT issuance**

[GoldPlainRate.complete](GoldPlainRate.lean) counts files returned by
[the byte writer](GoldPlainReceipt.lean) and accepted by
[the plain verifier](GoldCRTReader.lean) on the same oracle. The plan and
assignment must decode as UTF-8 and fit in 2^18 and 2^20 bytes respectively.
The plan must pass `Compare.supported`, use at most 16,384 active rows and
retain fewer than 2^18 bytes. The assignment must pass `Record.check`.

Let `r = cap + 1 ≤ 5`. The [finite ideal experiment](NativeWorld.lean)
draws `r` independent 32-byte nonces. Every member shares one XOF table.
Each supported engine and input pair has an independent uniform 8,192-byte
prefix. Shorter reads and repeated calls use the same bytes. The table
covers the [selector manifest](GoldPlainPins.lean) and all inputs up to
8 MiB. The native field sampler has fuel 256.

Let `M` be [the number of 32-byte blocks](GoldSelection.lean) for which
`PrimeCheck.test` returns `none` after masking the first little-endian
128-bit word to form `k` and using the second as the test base. The
probability of failing to issue a verifiable file is at most

`r · (M / 2^256)^100000 + (55r + 2·C(r,2) + 100000·C(r,2)·2^132) / 2^256`.

The second term is below 2⁻¹⁰⁴ by `remainder`. It covers repeated nonces,
colliding pins, repeated certified moduli and [native](GoldNativeCost.lean)
and [cubic](GoldCubicCost.lean) sampler refusals. All refusals stay in the
population. The selector term remains symbolic. This theorem gives no
prime-density estimate or success guarantee for concrete hash functions.

[GoldCRTFiles.false_iff](GoldCRTFiles.lean) identifies the failure
event at positive cap. The plain verifier accepts a stream and the
table fixed by its early root fails to yield a source assignment
passing `Record.check` with the required comparison witnesses.
[GoldCRTTyped.sound](GoldCRTTyped.lean) bounds that event for any
offered stream in the finite ideal experiment. It requires a legal
typed schedule with zero candidate budget and checks the Merkle events
and request descriptors for each accepted batch against one journal.
All attempts share the digest and first-issue budgets. Only the ideal
replay keeps the decoded member views. The result gives no privacy
guarantee.

[GoldCorrect.sound](GoldCorrect.lean) gives a typed-budget statement for
[GoldCRTReader.verify](GoldCRTReader.lean). Fix a decoded plan for which
`Record.check` rejects every assignment. In the finite ideal experiment
the event is acceptance of any file offered by a legal typed program.
The bound adds the Merkle charge to the outside-point, weight, fold and
path charges across both layers. With zero cap, registration is needed
only on safe digest histories. At positive cap, plain batches require
registration across all attempts with no candidate budget, and padded
verification always rejects. The result assumes the stated stream
support, horizon and budgets.

[ReserveRetry.sound](ReserveRetry.lean) uses the same eight budgets
for the scalar reserve. Replace the outside denominator by
`2^253−1−9*n` and count all 25 late weights when first issued.
The decoded record for an accepted pin explains every passing early
reply with its three stored scalar coins. This consistency result
provides no hiding guarantee for repeated openings.

[LinkedDraw.Block.early and Block.late](LinkedDraw.lean) derive the
path laws for the two evaluation cosets from a conditionally uniform
2048-byte block at first issue. The decoder reads 512 little-endian
32-bit words and masks each to the required width, at most 32 bits.
`Series.joint` also handles individual draws that are conditionally
fresh after each prefix. [FreshDraw.supported](FreshExact.lean)
recovers exact counts for arbitrary events on the ordered lists.
In particular, if a fixed path test passes on a fraction f of the
pair starts, all 512 pass with probability `f^512`, including repeated
indices. This statement precedes any sorting or deduplication.

[WordOpening.lean](WordOpening.lean) uses the same degree-four
checker with one field coordinate per coin. For `P` payload bytes and
`K` coins the depth now covers `8P+K` positions. The three reserve
columns have interpolation weights scaled by `1`, `a` and `b`.
Odd lanes and padding have zero AD weight. `lift` recovers the
byte-addressed requests, including all 64 radix factors per coin.

At this depth, acceptance above `(5d+1)/q` under fresh draws and
causal issuance again forces the arithmetic bits and masked replies.
`Binding` requires the terminal token to authenticate the
[word-weighted query](WordWeights.lean) on the fixed physical vector
at every logical path. For [masked packets](RoundTransfer.lean) the
second token must also bind the correction on that path to one fixed
mask tape. With bounded prior rational slots, `prior` recovers the
same arithmetic payload. `five` identifies all recomputed claims for
the common masked trace. Neither proof supplies an authenticator.

[WireSplit.lean](WireSplit.lean) specializes the reverse tape at
known integers indexed by their original declaration numbers.
A slot can be known through disclosure or a public computation whose
result agrees with that slot in the same fixed record. The supplied
input adapter alone leaves all private product cuts in the request.
Repeated reads accumulate before substitution and literals keep their
original bias. The private reader handles only unknown slots with
nonzero coefficients. The reserve terms stay in the masked reply.

Adding back the public contributions recovers the original masked
reply and preserves both checker verdicts on the same packet and path.
A protocol must separately bind every disclosed value, including
repeated entries, and check any derived results against that record.
The identity leaves all constraints, frame dimensions and mask
requirements unchanged and makes no privacy claim.

[PublicClosure.lean](PublicClosure.lean) propagates literals and distinct
disclosed inputs through first-use definitions. Visibility depends only
on the plan and original wire IDs. The evaluator rejects overflow and
checks all fully public gates. `split` retains the original preparation,
exact affine omissions and every nonpublic residual obligation, including
comparisons and disequalities. A publicly computed product still needs
a comparison with its stored word before reuse. With those bindings,
`response` requires agreement only at the remaining callback addresses.
The row order and count stay unchanged. `projected` and `rejected_count`
separate a modular pass from acceptance over the integers.

[JointOpening.uniform](JointOpening.lean) covers the same sumcheck path
together with the complete [masked FRI view](MaskedView.lean).
The first scheduled point is `u`. The trace and the sumcheck data
use the same reserve cells. For each reserve assignment and polynomial
mask, the interleaved lane must still be uniform. The simulator uses
the first masked reply from the simulated trace to produce all five
claims, every round polynomial and the single combined terminal scalar.

Fix the field, `u`, the sixteen mixing weights and the sumcheck draws
in order, first `a,b`, then the nonzero lane challenge `x`, then `d+2`
coordinates. Trace requests may depend on the mixed vector and earlier
rows within the reserve limit. They cannot depend on private coins or
intermediate sumcheck messages. `coefficients` samples the real mask
and simulated mixed vector with `2n` independent field coefficients.
`encoded` preserves the joint counts with the two coefficients per
round from `PublicCheck.encode` and the combined terminal value.
Deterministic public folds preserve the distribution equality. It
excludes lane reuse across paths, separate partial sums, integer
disclosures, commitments, authentication paths and any proof of
the terminal evaluation.

[SupportOpening.joint](SupportOpening.lean) uses the same observations
and fixed challenges. It samples the independent lane at each original
word position with positive public byte width and at every X, Y and Z
reserve position. All other lane entries are zero. A word encoded as
zero still needs a draw if its width is positive. For each reserve
assignment and mask, [LaneSupport.inverse](LaneSupport.lean) gives a
bijection on this smaller product. With `m` positive widths and `h`
reserve rows, the lane takes `m + 3h` independent field elements. The
three original reserve columns still take `3h` more. This count excludes
the separate polynomial mask.

[WireBlocks.lean](WireBlocks.lean) packs the private words requested by
the residual reverse tape in declaration order. Slot zero is reserved
for absent words. `placement` identifies each retained slot by its
original wire, even for equal values. `agrees` recovers every requested
byte at its original displacement. Given one successful residual
preparation, `prepared` shows that reading the same sparse store gives
the forward verifier's five values at every later eligible query.
The [Rust control](../proof/src/opening/replies.rs) supplies these
values to the existing verifier and compares the three replies with a
disclosed byte evaluation. This assumes the local check against the
supplied pin. [PriorFixation.lean](PriorFixation.lean) separately bounds
[prior fixation failures](../SOUNDNESS.md#prior-fixation-for-a-disclosed-opening)
for disclosed records in a classical ideal oracle log. Authentication
of the three replies without disclosure remains open.

[ProductCut.streamed](ProductCut.lean) constructs those interpolants
from a successful compact opening in either layout, including a trace
of all idle rows. The theorem uses distinct trace roots, a disjoint
extension of size `4n` with `n ≥ 2`, and an opening point outside both.
Integer replay implies that the chosen rows satisfy their constraints.
The quotient fits degree `2n−3` and the column mixed with the released
claims fits degree `2n−1` for any fifteen weights. The digest function,
field selection, generation of roots and batched inverses, and the
subsequent proof checks remain separate.

The verifier and prover must instantiate these premises. Remaining work
includes the concrete hash and Fiat–Shamir model, authentication of
parsed bytes, implementation refinement, and a succinct replacement
for opening the integer vector.

### Full-domain arithmetic theorem

[FirstFailure.lean](FirstFailure.lean) computes a public exponent from
the plan and layout. It uses literal bit lengths, declared widths and
earlier exact comparisons with literals. It prices each retained
equation using the previous bound on its destination. Only subsequent
equations may use a tighter bound obtained from that equation. An
omitted affine definition still updates later bounds and must hold
exactly. This rule covers repeated destinations and self-references.

For one fixed, bounded, rejected assignment, every passing modulus
divides the same nonzero residual at the first failed gate. Thus
`accepted_count` and `frequent_count` use the maximum public exponent
without a gate-count factor. `cap_le` compares the result to the
uniform-width cap for the same layout. `trial_rate` gives the
conditional charge for one candidate draw. The estimate assumes ranges
and public constants on the fixed assignment. It supplies no verification
of hidden ranges and does not change verifier acceptance.

[MultiProjection.lean](MultiProjection.lean) considers a prospective
extension with k fixed slots per pin. Each uses the existing first-success
candidate selector. `single` multiplies conditional projection bounds
across slots. `attempts` counts all first-use pins, including abandoned
ones. See [repeated projection](../SOUNDNESS.md#prospective-repeated-projection)
for the assumptions and the effect of rejecting duplicate moduli.

[Bridge.lean](Bridge.lean) connects each exact gate to modular checks on
a single linked column. [Air.lean](Air.lean) lowers those gates to five
columns and applies [the polynomial root bound](Polynomial.lean).
`No.Air.false_trace_count` is the composed theorem. It permits a different
field, trace and quotient for each accepted characteristic while requiring
one fixed bounded integer assignment. The premises include an encoding
that implements reduction, the column link, exact comparisons, public
selectors, row coverage and degree bounds. The theorem checks an entire
extension domain. The sampled theorem above replaces that premise with a separate
counting argument under explicit oracle and challenge assumptions.

| Theorem | Statement | Implementation to compare |
| --- | --- | --- |
| [No.Kernel.target_sort](Kernel.lean) | A result is an object type or comes from application of a kinded product. | [Checker](../src/core/lf.rs) and [generated products](../src/core/data.rs) |
| [No.Kernel.no_large_elimination](Kernel.lean) | In either phase, no modeled rule other than application can return `type` itself. | [Replay tests](../tests/replay.py) |
| [No.Eliminators.direct_only, child_indices and branch_target](Eliminators.lean) | Recursive fields are direct. Each hypothesis retains its child's grade and shifted indices, while the branch concludes at the parent indices. | [Constructor telescopes](../src/core/data.rs) |
| [No.Eliminators.generated_closed and checked_closed](EliminatorScope.lean) | All three generated types are closed for a closed kind and accepted constructors. | [Graph comparison](../tests/eliminators.py) |
| [No.Eliminators.serial_parallel and calls_match](EliminatorStep.lean) | Open child indices agree under the two substitution strategies. Each recursive call has the expected instantiated hypothesis type. | [Substitution](../src/core/data.rs) and [NbE](../src/core/nbe.rs) |
| [No.Eliminators.checked_step](EliminatorUsage.lean) | A saturated constructor step preserves the instantiated result and the exact residual of the projected application flows. | [Open reductions](../tests/eliminators.py) |
| [No.Quotient.checked, principal and factors](Quotient.lean) | A lift on a represented class consumes the map and representative once. The respect obligation characterizes maps on classes. | [Quotient controls](../tests/eliminators.py) |
| [No.Quotient.binding_sound, liftAt_sound and opened](EliminatorGraph.lean) | An installed lift uses the earlier declaration slots and preserves the target and residual budget through the original binders. | [Private imports, shadow declarations and copied products](../tests/eliminators.py) |
| [No.Quotient.beta_sound and No.EventText.Subject.Replay.under_beta](LiftBeta.lean) | Substitution into an inline map retains the LF target and the original linear budget through the caller's binders. | [Captured operand and erased proof](../tests/eliminators.py) |
| [No.Eliminators.Forward.declaration and common_roles](Positivity.lean) | Reducing an accepted declaration preserves the direct recursion check. Two accepted signatures reaching a common reduct agree on field grades and recursive positions. | [Data declarations](../LF.md#data-declarations-and-case-analysis) |
| [No.EventText.History.ordered and forward](DataOrder.lean) | The registered prefix of any decoded data block satisfies declaration order and preserves constructor grades and recursive positions under forward reduction. | [Event headers](EventText.lean) |
| [No.IndexPositive.monotone, prior_step and realizes](FamilyModel.lean) | The constructor operator is monotone at a fresh indexed family. Taking its least fixed point preserves the meaning of every earlier block. | [Direct occurrence check](IndexPositive.lean) |
| [No.IndexPositive.linked, linked_projected, impossible and rejects_void](CaseModel.lean) | Constructors, ordinary cases and projections of dependent cases and induction over natural indices need no additional validity premise. Data-only indexed signatures exclude witnesses for unseeded fibers and the empty object. | [Event proof comparison](../tests/event_proofs.py) |
| [No.EventText.Subject.certified](SubjectCertificate.lean) | A method at each constructor implies the actual predicate at the observed subject. | [LF subject controls](../tests/subjects.py) |
| [No.EventText.Subject.observe_iff](SubjectDispatch.lean) | The immediate method application retains all operands and generated induction calls, or the subject is neutral. | [Method observations](../tests/bench/method.rs) |
| [No.EventText.Subject.Replay.opened](SubjectReplay.lean) | A direct subject-dependent step uses its registered methods and one shared linear context. | [Full and compact openings](CaseMethodCases.lean) |
| [No.EventText.Subject.Tag.certified](SubjectTagProof.lean) | An ordinary case computes the predicate argument at the actual constructor. The generated product and live method agree after substitution. | [Computed subject tags](../tests/subjects.py) |
| [No.EventText.Subject.Tag.opened](SelectorReplay.lean) | A computed result tag permits type conversion while the input still fixes the immediate method, fields and recursive calls. | [Equal and distinct tags](../tests/bench/method.rs) |
| [No.EventText.Subject.Replay.method_beta](MethodSubstitution.lean) and [operand_action](OperandAction.lean) | Substituting the actual operands into an applicative LF body preserves its dependent result and the entire run of the charged arguments. | [Substitution for direct predicates](#substitution-for-direct-predicates) |
| [No.EventText.Subject.Replay.Program.followed and Method.Live.prefix_bounds](MethodContinuation.lean) | Following a lexical helper preserves the caller's judgment and budget. Source positions decrease and every accepted substitution fits the expansion limit. | [Following earlier definitions](#following-earlier-definitions) |
| [No.EventText.Subject.Replay.Program.direct_body](DirectMethod.lean) | Direct case and induction bodies preserve the actual subject, declaration slots and linear usage through unfolding and simultaneous substitution. | [Substitution for direct predicates](#substitution-for-direct-predicates) |
| [No.EventText.Subject.Tag.Program.body](MethodBody.lean) and [Method.Application.reduce](MethodReplay.lean) | A linked definition opens at the selected slot. The open LF and Core applications agree on linear use, and the exact substituted result has a Core certificate with the same verifier behavior. | [Checking a selected method body](#checking-a-selected-method-body) |
| [No.EventText.Subject.Replay.Site.pass, Replay.Program.passed and Tag.Program.passed](DependentBranch.lean) | The incoming case or induction supplies ordered fields and any recursive hypotheses at their declared grades. The projected and selected applications preserve the open linear run. | [Observed choices](CaseMethodCases.lean) |
| [No.EventText.Subject.Replay.Program.chosen and Tag.Program.chosen](SubjectChoice.lean) | The original opening gives the selected method its declared product, ordered arguments and caller budget. | [Observed choices](CaseMethodCases.lean) |
| [No.EventText.checked_conversion and matchesCase_sound](CaseConversion.lean) | The caller's open indices and the constructor's indices yield convertible subject and result types in all three eliminators. | [Open reductions](../tests/eliminators.py) |
| [No.IndexEvents.projected_row and linked_projection](CaseMotive.lean) | Both indexed operators use the source-generated motive product. Substituting another subject in the checked motive body leaves the type unchanged. | [Mixed rows](../tests/events.py) and [source binding](../tests/event_proofs.py) |
| [No.EventText.linked_step](DataStep.lean) | A saturated root with matching arithmetic index keys converts to an exact registered case and preserves its declared result. | [Linked graph and manifest](EventProof.lean) |
| [No.EventText.linked_case_flow and witnessed_case_flow](CaseFlow.lean) | The checked graph or row stream supplies the graded field flows and handler for a saturated root case. The reduction preserves the resource run. | [Linked case operands](../tests/event_proofs.py) |
| [No.EventText.linked_case_reduct and witnessed_case_reduct](CaseReduct.lean) | The immediate method application checks at the original goal with the same linear residual. | [Typed mixed arguments](CaseSpine.lean) |
| [No.EventText.Header.demanded_iff](CaseDemand.lean) | The syntactic head path identifies exactly the exposed cases beneath applications, projections and sum eliminations. | [Observed demand](../tests/bench/method.rs) |
| [No.EventText.Graph.demandStep_iff](Scrutinee.lean) | A checked traversal agrees in both directions with registered contractions under lambdas, nested subjects and selected operator or constructor prefixes. | [Demand routes](DemandSpec.lean) |
| [No.EventText.linked_under](CaseOpen.lean) and [witnessed_under](CaseReduct.lean) | The input check derives typing and equal resource runs through the enclosing eliminations and lambda prefix. | [Actual Rust method selection](../tests/bench/method.rs) |
| [No.EventText.linked_demand, observed_demand and Demanded.composed](ProjectedOpen.lean) | The input types both the call reached through subject projections and its immediate method. Both preserve the resource run. Each recursive call gets the same algebra at its own child indices. | [Case and induction comparisons](../tests/bench/method.rs) |
| [No.EventText.MixedReduct.CheckedView.shape_ok and object_role](ObjectField.lean) | A known object shape excludes natural results. [Checked arguments](ShapeArgument.lean) determine dependent result shapes at the original applications. | [Field and projection probes](../tests/bench/method.rs) |
| [No.EventText.observed_selection and observed_beta](MethodSelection.lean) | The original link checks the selected handler with unchanged operands and resource run. Core handles a visible lambda for each field. Indexed beta consumes recognized natural, object and [erased type and motive fields](ParameterMethod.lean) and retains later arguments and caller frames. | [Handler traces](../tests/bench/method.rs) |
| [No.EventText.observed_resume](CaseResume.lean) | One application exposed by an indexed handler reaches the waiting constructor under the same caller frames, goal and resource run. | [Nested cases](../tests/bench/method.rs) |
| [No.EventText.MixedReduct.Readback.verify_before](DefinitionPrefix.lean) and [No.EventText.Delta.checked, reject_void](DefinitionMeaning.lean) | Earlier references preserve the same indexed proof and flow in the shorter signature. A linked final definition over generated data cannot establish the empty type. | [Opaque and closed callers](CaseMethodCases.lean) |
| [No.EventText.DefinitionChain.checked and reject_void](DefinitionChain.lean) | One source and one graph supply the caller and every definition checked in its own strict prefix. The closed goal holds in the ordered model and cannot be the empty type. | [Shared bodies, changed visibility, forward references and unused linear arguments](../tests/bench/method.rs) |
| [No.EventText.observed_definition](DefinitionCase.lean) | Two linked openings agree with the actual declaration and caller graph. Unfolding and applying the checked body reaches a registered constructor with unchanged resource use. | [Definition and alias comparisons](../tests/bench/method.rs) |
| [No.EventText.observed_handler](DefinitionHandler.lean) | Dispatch, projection and unfolding in one registry take the original caller to the waiting constructor, preserving goal, usage and the definition at every retained occurrence. | [Defined handler comparisons](../tests/bench/method.rs) |
| [No.EventText.observed_chain](CaseChain.lean) | A later dispatch resumes at the exact computed caller with the same checked definition, goal and usage. | [Repeated calls](../tests/bench/method.rs) |
| [No.EventText.observed_weak](WeakCase.lean) | Every computed prefix checks at the original goal with the same waiting frames and resource run. [Transition composition](WeakHead.lean) determines the terminal trace uniquely. | [Weak-head traces](../tests/bench/method.rs) |
| [No.Core.congruence and injective_iff](Injectivity.lean) | Every core type expression preserves conversion. It reflects conversion in a parameter exactly when that parameter occurs. | [Refutation and units](../examples/units.no) |
| [No.Core.conversion_iff and arithmetic_iff](Conversion.lean) | Conversion by double-negation normalization and the ground arithmetic procedure decide their declarative rules. | [Object checking](Checker.lean) |
| [No.Core.check_iff](Checker.lean) | Every valid explicit certificate yields a derivation and every derivation has a certificate. | [Object judgment](Core.lean) |
| [No.Descent.terminating and application](Descent.lean) | A strict constructor-subtree check implies well-founded recursive calls for the pattern model. All three STLC preservation premises decrease on evaluation derivations. | [Structural check](../src/core/modes.rs) |
| [No.Freeze.scan_iff and stable](Freeze.lean) | A successful scan computes the dependency closure. Accepting additional edges within that closure keeps it unchanged. The graph is an input to the theorem. | [Family freezing](../src/core/freeze.rs) |
| [No.Worlds.accepts_iff and transport](Worlds.lean) | Reachability agrees with segmentation into whole context blocks. Admitting worlds transport a legal prefix. The individual dependent block checks are parameters. | [Regular contexts](../src/core/worlds.rs) |
| [No.Stlc.Hoas.EvalScope.transport](EvalScope.lean) | Scoped substitution computes the source index for the same third evaluation proof in a structurally matched application clause. | [Computed indices](../TWELF.md#re-entering-the-schedule-after-substitution) |
| [No.Stlc.Hoas.ScopedPremise.scheduled](ScopedPremise.lean) | With canonical closed evaluation and typing judgments and the linear usage premise when required, the normalized third request meets both input axes. | [Joint re-entry](../TWELF.md#re-entering-the-schedule-after-substitution) |
| [No.Stlc.Hoas.OpenBlocks.admits_iff and determined](OpenBlocks.lean) | A graded block matches exactly when some object-type substitution instantiates its pattern. Every parameter in the chosen block is then determined. | [Type patterns](../TWELF.md#preservation-under-a-repeated-block) |
| [No.Stlc.Hoas.Normalized.underBinder and spelling](Normalized.lean) | Every recognized open schedule admits a fresh binder at any type. Changing symbol spellings preserves recognition. | [Schedule checks](../tests/schedule.py) |
| [No.Stlc.Hoas.OpenBlocks.admitted_iff](OpenBlocks.lean) | Field replay succeeds exactly when a single segmentation covers the chosen destinations and the table contains each object and typing reference. | [Repeated blocks](../TWELF.md#preservation-under-a-repeated-block) |
| [No.Stlc.Hoas.OpenBlocks.AdmittedAt.local_fields](OpenBlocks.lean) | Both endpoints, their typing evidence and the preservation hypothesis belong to the same block instance. | [Local evaluations](../TWELF.md#evaluating-a-local-variable) |
| [No.Stlc.Hoas.Normalized.certified](Normalized.lean) | A matching schedule derives the typed interpreter’s answer on canonical STLC inputs in the declared world and preserves the exact linear residual. | [Normalized schedules](../TWELF.md#normalized-schedules-for-closed-stlc) |
| [Contextual.projects](ContextRows.lean), [visited](ContextCursor.lean) and [preserved](ContextGoal.lean) | The concrete LF binder cursor validates a typed context, its local evaluation permissions and its linear slots for the normalized preservation theorem. | [Checking a concrete context](../TWELF.md#checking-a-concrete-preservation-context) |
| [Contextual.observed](ContextSyntax.lean) and [replayed](ContextEvidence.lean) | The live typing is the complete result argument of the given preservation claim, weakened through the continuation binder. Hidden arguments and nominal declaration references survive. | [Matching the live typing derivation](../TWELF.md#matching-the-live-typing-derivation) |
| [Contextual.common](ContextReduction.lean) and [converted](ContextConversion.lean) | A successful comparison of the original continuation terms yields forward paths to a common reduct. Their LF usage checks remain independent. | [Comparing a continuation after conversion](../TWELF.md#comparing-a-continuation-after-conversion) |
| [No.Coverage.Schedule.checked_recursive](Inheritance.lean) | For each finite canonical input, a schedule whose recursive requests all inherit fields at their declared indices has an output and a projected derivation. | [Inherited inputs](../TWELF.md#inherited-recursive-inputs) |
| [No.Coverage.Schedule.carry and direct_input](Inheritance.lean) | In a grouped schedule each destination axis may select a different source axis. Matching constructor diagrams transport canonical evidence for the exact child and its indices across the two sets of local levels. | [Paired parity](../examples/paired-parity.no) |
| [No.Coverage.Schedule.Reentry.step and complete](Inheritance.lean) | Well-founded induction tracks the whole request, the type of the answer and each observed binding under every substitution preserving the earlier observations. | [Indexed answers as inputs](../TWELF.md#indexed-answers-as-inputs) |
| [No.Coverage.Schedule.form_act, form_input and input_form](ConstructorForm.lean) | Substitution in a constructor pattern gives a tree exactly when each occurring variable supplies one. For one homogeneous free sort, these trees characterize canonical inputs. | [Constructor grammar](../TWELF.md#recursive-inputs-from-earlier-answers) |
| [No.Coverage.Schedule.ordered_complete and ordered_of_inherited](AnswerInduction.lean) | Coverage, lexicographic descent and closure of requests imply existence of a derivation. This includes inherited inputs and requests assembled from earlier answers. | [Recursive checker](../TWELF.md#recursive-inputs-from-earlier-answers) |
| [No.Coverage.Schedule.checked](ScheduleText.lean) | Each compatible closed input has a matching projected clause with a decreasing, exhaustive continuation and all parameters filled from its inputs and returned evidence. | [Indexed clause schedules](../TWELF.md#indexed-clause-schedules) |
| [No.Coverage.Schedule.checkedTermination and checkTermination_of_checked](ScheduleOrder.lean) | Every projected call decreases in a fixed lexicographic order under arbitrary substitutions. The single-coordinate schedule check implies this termination check. | [Lexicographic descent](../TWELF.md#lexicographic-descent) |
| [No.Coverage.Schedule.Group.checkedTermination and termination_of_recursive](ScheduleGroup.lean) | Selecting each member's own measure yields a well-founded call relation, even with different arities. Every recursively accepted group passes this independent check. | [Grouped schedules](../TWELF.md#mutually-recursive-schedules) |
| [No.Coverage.Schedule.Group.checkedRecursive](ScheduleGroup.lean), [Reentry.step](Inheritance.lean) and [coveredResume](Schedule.lean) | Each member has a derivation for every canonical input. The continuation matches the named callee's answer at its own indices. Inherited calls may cross result types. Chaining answers into new requests uses one constructor grammar across arities. | [Mutual coverage](../TWELF.md#mutually-recursive-schedules) |
| [No.Coverage.output_coverage](CoverageMatrix.lean) | Given a returned constructor at the output type, a matching clause substitution agrees on the previously known columns. | [Projection and tests](../TWELF.md#output-coverage) |
| [No.Coverage.branches_iff and all_cases](CoverageMatrix.lean) | The independent matrix checker covers every simultaneous constructor choice and every assignment satisfying its index constraints. | [Coverage projection](../TWELF.md#input-coverage) |
| [No.Eliminators.SubjectSplit.demanded, enumerate, aligned and allocated](SubjectSplit.lean) | A rigid opposing result forces a constructor. Complete nullary choices preserve solutions up to reduction and partition the decoder interval. | [Subject choices](../tests/decoder.py) |
| [No.Eliminators.SubjectSplit.joint, spelling and mixed](SubjectIndices.lean) | Joint index comparisons preserve the equations on repeated inputs and distinguish scalar reads by occurrence. | [Indexed cases](../tests/explicit.py), [visible representatives](../tests/modules.py) |
| [No.Coverage.DataView.equation, arguments and cycle](DataView.lean) | Scoped alias comparison and the projected data equation agree after substitution. Only surviving slots constrain a match. | [LF application spines](RawSpine.lean) |
| [No.Coverage.sound and head_coverage](Coverage.lean) | A checked index refinement covers all satisfying instances of that symbolic row. Matching STLC derivations have compatible outer heads. | [Direct input coverage](../src/core/coverage.rs) |
| [No.Modes.valid_clause and schedule](Modes.lean) | Known inputs and previously observed outputs determine the next call's inputs up to conversion. The pattern model assumes the stated constructor cancellation laws. | [Mode checker](../src/core/modes.rs) |
| [No.Stlc.Hoas.runTo_iff and beta_index](Hoas.lean) | Object evaluation agrees with the licensed LF rules and object substitution corresponds to LF beta reduction. | [Higher-order signature](../examples/stlc.no) |
| [No.Stlc.Hoas.linear_iff and many_iff](HoasBudget.lean) | A linear derivation requires single-use binders and enough available slots. An ordinary derivation runs at empty budget exactly when it uses no linear hypothesis. | [Mixed blocks](../TWELF.md#preservation-under-a-repeated-block) |
| [No.Stlc.Hoas.level_read_iff](HoasSubstitution.lean) | Replacing a successful hypothesis read preserves its residual exactly for the same slot or two reusable slots. | [Local results](../TWELF.md#evaluating-a-local-variable) |
| [No.Stlc.Hoas.live_children_at and LiveAt.retained](HoasSubstitution.lean) | The argument gets precisely the function's remaining budget. A level survives exactly when it was available and the term did not use it. | [Open application](../TWELF.md#transporting-a-normalized-request) |
| [No.Stlc.Hoas.proof_apply and live_third_at](HoasSubstitution.lean) | LF substitution into a hypothetical typing produces the exact canonical proof and preserves the parent's live levels. | [Third premise](../TWELF.md#substitution-in-the-third-request) |
| [No.Stlc.Hoas.follows and scheduled](HoasSchedule.lean) | With canonical field interpretations, the third request computes the same term and proof as the typed interpreter. | [Indexed schedules](../TWELF.md#indexed-clause-schedules) |
| [No.Stlc.Hoas.interpret_tm and interpret_of](HoasQuote.lean) | Interpreting quotations with a table containing the required fields recovers the canonical term and proof. | [Canonical typing fields](../TWELF.md#canonical-typing-fields) |
| [No.Stlc.Hoas.canonical_of and lambda_trace](HoasTyping.lean) | Closed typing quotations have canonical constructor evidence. Projecting the recorded hypothetical field gives the lambda proof's usage trace. | [Typing signatures](../TWELF.md#canonical-typing-fields) |
| [No.Coverage.Schedule.Transport.field_eq and resume](Transport.lean) | Rewriting a request preserves observations of graded fields. Preserving the descent and output columns also preserves the result family and continuation. | [Request transport](../TWELF.md#transporting-a-normalized-request) |
| [No.Stlc.Hoas.normalize_at and Normal.transport](HoasPremise.lean) | Substitution justifies replacing the two computed columns of an open request. In the preservation schedule both lie outside the descent and output dependencies. | [Application case](../TWELF.md#substitution-in-the-third-request) |
| [No.Stlc.Hoas.follows_normal_at and NormalAt.resources_after](HoasPremise.lean) | Under repeated typing-only blocks, the two canonical answers lead to a normalized third request with the parent application's exact residual. | [Request transport](../TWELF.md#transporting-a-normalized-request) |
| [No.Stlc.Hoas.follows_normal and recorded_usage](HoasPremise.lean) | The first two typed answers lead to a canonical third typing input after substitution. A linear parent discharges the bound hypothesis exactly once. | [Canonical typing fields](../TWELF.md#canonical-typing-fields) |
| [No.Stlc.Hoas.typed_iff and linear_preservation](Adequacy.lean) | Canonical typing reconstructs a de Bruijn typing. The result retains exactly the same live LF hypotheses. | [Generated syntax and proofs](StlcCases.lean) |
| [No.Stlc.Hoas.verified](HoasUsage.lean) | Replacing each object variable by an erased term and a linear typing hypothesis preserves the resource trace and residual of the scheduled result. | [Open typing examples](../examples/linear-stlc.no) |
| [No.RuleTree.checked](RuleTree.lean) | For each member of a checked group, every finite input tree yields an output and a derivation. Calls across families decrease the same input rank. | [Source verification and projection](../TWELF.md#rule-trees-from-frozen-signatures) |
| [No.RuleTree.adequate and checked_ground](RuleGround.lean) | Derivability is equivalent to existence of a ground application with one substitution for every binder and premise. An accepted fold has such a proof for its computed output. | [Ground applications](../TWELF.md#ground-applications) |
| [No.RuleTree.Ground.family_unique and Ground.unique](RuleGround.lean) | Each proof constructor names one relation. A full proof determines that relation and both arguments. | [Mutual folds](../TWELF.md#mutually-recursive-rule-trees) |
| [No.RuleTree.Replay.certified](RuleReplay.lean) | Every emitted proof instantiates the complete ground spine for the supplied input and the interpreter's computed output. | [Replaying a computed fold](../TWELF.md#replaying-a-computed-fold) |
| [No.Coverage.Schedule.Ground.realize, typed, complete and certified](ScheduleGround.lean) | Matching free signatures supply canonical inputs for every finite tree. Each member has a ground answer on every such input. Scheduled derivations and ground proofs agree on each typed pair of trees, including the answer chosen by replay. | [Matching the two projections](../TWELF.md#matching-a-schedule-to-a-ground-proof) |
| [No.Coverage.Schedule.Fold.complete and adequate](FoldGround.lean), [Fold.certified](FoldReplay.lean) | Each member of a checked free-sort schedule has typed ground evidence for every input tuple of the declared arity. Each emitted certificate preserves the callee, hidden arguments, earlier answers and premise positions. | [Ground replay with several inputs](../TWELF.md#ground-replay-with-several-inputs) |
| [No.Coverage.Schedule.Data.has_act and Typed.invert](DependentPattern.lean), [Data.input](MixedInput.lean) | Substitution in a checked pattern preserves its instantiated type exactly when every occurring variable has its instantiated type. Typed input rows supply canonical evidence for all visible axes, with hidden indices at their original levels. | [Dependent inputs](../TWELF.md#ground-replay-with-dependent-inputs) |
| [Data.checked](MixedSchema.lean), [Data.reentry and inferClause](MixedClause.lean), [Data.complete and adequate](MixedGround.lean) | Each checked member has a typed answer on every legal input row. The callee's telescope types later requests built from earlier indexed answers. A scheduled derivation exists exactly when a ground proof exists at the same inputs and output. | [Lamp echo](../examples/lamp-echo.no) |
| [Data.emit_of_typed and emit_quote](MixedEmit.lean), [Data.certified](MixedReplay.lean) | Every printed object quotes back to its original constructor tree. A successful replay supplies typed inputs and answer, the exact printed proof with binder visibility, and a scheduled derivation. | [Source replay controls](../tests/schedule.py) |
| [Data.Charged.slot, Grounded.usage and Charged.residual](MixedUsage.lean) | Each printed application uses its declared grades. Substituting an open argument flow in one position acts by that slot's grade. The closed proof, answer and annotated query preserve every ambient budget. | [Dependent inputs](../TWELF.md#ground-replay-with-dependent-inputs) |
| [Fold.fit_exact and Tracks.advance](ScheduleFit.lean), [Data.Valid.first](MixedChoice.lean) | The first matching clause is selected in declaration order. The executable substitution agrees with the semantic one at each observed level, leaving the other levels free. | [Return matching](../TWELF.md#indexed-answers-as-inputs) |
| [Schedule.Source.checked, Rule.slot, first and certified](ScheduleSource.lean) | A linked schedule matches the frozen declaration graph and measured positions. Every parameter and premise occupies its actual level, and the selected clause has its original rank among the rules of that family. | [Checked declaration comparison](../TWELF.md#checking-the-frozen-declarations) |
| [Schedule.Source.Replay.ordered_calls and linked](ScheduleReplay.lean) | Each call in the ordered execution uses the checked declaration ordinal and the complete argument spine at its own position in the replay graph. | [Indexed evidence comparison](../tests/bench/schedule.rs) |
| [Schedule.Source.Descent.Compared.instantiated, positions and linked](ScheduleDescent.lean) | A measured call keeps its equal prefix and follows a proper application path at the next coordinate under every substitution. Both declaration graphs retain the endpoint at its actual binder depth. | [Checker comparisons](../TWELF.md#checking-the-frozen-declarations) |
| [Data.Live.residual](ScheduleUsage.lean), [transport](ScheduleBalance.lean) and [declared_grade and linked](ScheduleWorld.lean) | For balanced unary clauses over admitted first-order blocks, the live input and answer of an existing execution agree on every residual level and on failure. Constructor grades follow the checked source slots. | [Linear mirror](../TWELF.md#live-objects-under-repeated-assumptions) |
| [Data.Live.specialize_iff, unique, instance_at and older](ScheduleBlock.lean) and [block_slot](ScheduleWorld.lean) | The fields determine each erased parameter at a chosen block position. Every local domain uses the actual earlier fields and agrees with its frozen graph address. | [Typed mirror](../TWELF.md#inferring-a-block-parameter-from-its-fields) |
| [Live.replayed](OpenExecution.lean), [Cursor.application](ScheduleCursor.lean), [checked_open](OpenContinuation.lean) | A supplied open rule execution has its actual answer at the live continuation edge and uses the same linear levels as its input. | [Supplied open execution](../TWELF.md#linking-a-supplied-open-execution) |
| [Ambient.close_typed and recovered](AmbientSlots.lean), [live_answer](AmbientCoverage.lean), [checked_plan and complete](AmbientWorld.lean) | The bare `--schedule PLAN` check for typed open payloads preserves constructor splits and live balance under admitted repetitions. Source verification is separate. Each typed open input has a typed execution and answer with the same live residuals. | [Covering local payloads](../TWELF.md#covering-local-payloads) |
| [Ambient.chosen](AmbientOrder.lean) and [reified, ordered_ok and linked_outcome](OrderedContinuation.lean) | Reopening preserves first matches at every call. Given a linked open binding, `--schedule PLAN --ordered DAG` compares the exact selected proof and answer or reports a resource shortfall. Rust checks the plan and graph against the source separately. | [Replaying the first open answer](../TWELF.md#replaying-the-first-open-answer) |
| [Runnable.run_allowed](MixedRun.lean) and [Ambient.outcome](AmbientBudget.lean) | For a typed open input passing the uniform coverage check, the bounded interpreter returns a typed ordered witness or an explicit resource shortfall. | [Replaying the first open answer](../TWELF.md#replaying-the-first-open-answer) |
| [Fold.derive_more](FoldLimits.lean), [Data.derive_allowed](MixedRun.lean), [Data.outcome](MixedReplay.lean) | A checked typed request produces an ordered certificate or a resource shortfall. Increasing the allowances of a successful run preserves its exact witness and adds the surplus to the remaining expansion budget. | [Overlapping clauses and exhaustion](../tests/schedule.py) |
| [No.Totality.total and No.Stlc.Schedule.complete_linear](Totality.lean) | An interpreter for covered, decreasing rule trees with justified outputs succeeds at sufficient depth. The STLC instance preserves exact linear residuals. | [Typed rule trees](../TWELF.md#totality-of-a-typed-rule-tree) |
| [No.Stlc.Of.open_iff and open_preservation](StlcUsage.lean) | The open checker consumes exactly the free occurrences. Preservation returns a certificate with the same residual. | [Linear STLC](../examples/linear-stlc.no) |
| [No.Stlc.total, total_linear and unique](Stlc.lean) | Derivation-directed preservation in the STLC model and determinism of evaluation. | [Language semantics](../TWELF.md) |
| [No.Skew.lookup_iff and capture](Skew.lean) | Skew-tree lookup agrees with a flat environment and quotation increases the index by the number of intervening binders. The model abstracts arena allocation and uses mathematical sizes. | [NbE environments](../src/core/nbe.rs) |
| [No.Quantitative.tracked_iff](Tracked.lean) | A tracked derivation exists exactly for the flow computed from some checked certificate erasing to the term. | [Quantitative checker](Quantitative.lean) |
| [No.Quantitative.Tracked.subst](GradedSubstitution.lean) | Capture-avoiding substitution at every argument grade preserves the redex's linear footprint. | [Substitution](Core.lean) |
| [No.Quantitative.same_verifier and recheck](GradedPreservation.lean) | A finite sequence of principal reductions preserves the entire budget-to-residual function of an accepted certificate. | [Quantitative checker](Quantitative.lean) |
| [No.Quantitative.Elimination.cut_cases](GradedCut.lean) | Moving a cut through projections and graded applications into open additive handlers preserves the footprint in both orientations. | [Structural contraposition](../LF.md#structural-contraposition) |
| [No.Core.preserve and recheck](Preservation.lean) | An ungraded certificate retains its type through finite sequences of principal reductions under all term constructors. | [Object checker](Checker.lean) |
| [No.Multiplicity.specializes and compose_iff](Multiplicity.lean) | Successful universal checks specialize at every assignment. Composition scales its input grade by the two argument grades. | [Concrete instances](../tests/multiplicity.py) |
| [No.Explicit.text_sound and reject_void](CoreText.lean) | Every accepted text has checked evidence of its decoded goal and a closed residual. No such text can have decoded goal `void`. | [Graph tests](../tests/core.py) |
| [No.Levels.same and address](Levels.lean) | Clearing a linear slot and removing its lexical level leave corresponding residuals. | [LF residual](../src/core/lf.rs) |
| [No.Levels.accepts_eq and rejects_void](Lexical.lean) | Reinserting erased type binders gives an equivalent checker for the core fragment. | [Generated comparisons](UsageCases.lean) |
| [No.Quantitative.sound and linear_once](Quantitative.lean) | Accepted evidence has the goal type and balances the computed flow on each path. | [Generated comparisons](UsageCases.lean) |
| [No.Certification.checked_iff and frequent](Certification.lean) | The scalar and sampled record criteria imply acceptance of the ground decision by the executable quantitative checker. | [Arithmetic certificates](Scalar.lean) |
| [No.Core.Has.substTy](Core.lean) | Simultaneous type substitution preserves typing under impredicative binders. | [Type parameters](../LF.md#eliminator-result-sorts) |
| [No.Core.Has.weaken and Has.subst](Core.lean) | Term weakening and capture-avoiding substitution preserve typing. | [Kernel rewriting](../src/core/lf.rs) |
| [No.Core.walk_fixed, closed_subst and closed_shift](Scope.lean) | A binder traversal protecting all loose variables is the identity. In particular substitution and shifting can reuse closed core terms. The Rust implementation additionally deals with unresolved symbols. | [Scope cache](../src/core/lf.rs) |
| [No.Core.unpack_hide](Core.lean) | With the typing premises of a hidden package and handler, the unpack and its principal reduct have the same outer result type. | [Small projection](../tests/lf.py) |
| [No.Core.Has.sound](Core.lean) | Every derivation in a valid context has a true interpretation. In particular there are no closed inhabitants of `void` or `lt 1 0`. | [Negative tests](../tests/consistency.py) and [positive examples](../tests/lf.py) |
| [No.Usage.balance, binder_once and agree](Usage.lean) | All paths of an accepted flow have the same counts, with one use per discharged linear binder. | [Residual checking](../src/core/lf.rs) |
| [No.Projection.residual_bound](Projection.lean) | Bounded unsigned wires give signed equality, sum and product residuals of the stated sizes. | [Projection bounds](../SOUNDNESS.md) |
| [No.SignedPlan.compile_iff, ring_iff and accepted](SignedPlan.lean) | The widened record enforces the original signed ranges, equations and unique auxiliary values. | [Signed lowering](SignedText.lean) |
| [No.SignedText.succeeds, roundtrip, compact_iff and unique](SignedText.lean) | A tuple has a record exactly when it satisfies the statement and all intermediate bounds. Its full and compact records are unique. | [Signed examples](../tests/signed.py) |
| [No.SignedOpening.associated, linked and coordinates](SignedOpening.lean) | The derived destination order preserves the source witness. Two graphs with different hidden inputs cannot match the same compact file. | [Computed-query checks](../tests/signed_opening.py) |
| [No.OpeningRanks.ranks, matched and numeric](OpeningRanks.lean) | A checked opening selects one eligible preimage at its visible rank. Sorting a complete draw recovers numeric order for computed queries. | [Width comparisons](../tests/signed_opening.py) |
| [No.WeightedTable.GraphEvidence.draw_eq, selected_trace and opened_trace](RangeEvidence.lean) | Checked choice requests fix the terminal intervals. The selected proof keeps its original private address and ordered inputs through the signed opening. | [Range replay and hidden completions](EvidenceDrawCases.lean) |
| [No.WeightedTable.GraphEvidence.published_order, isolated and opening](EvidenceOrder.lean) | The complete key permutation uses each first proof slot once. Independent replay and a successful opening preserve its graph and original inputs. | [Live permutation comparison](../src/decoder/range_law.rs) |
| [No.WeightedTable.GraphEvidence.opened, issue_iff and reuse_iff](DrawOpening.lean) | The selected graph fixes the complete signed tuple. Reordering can preserve the key and unused tape while changing the required compact opening. | [Shifted square](EvidenceDrawCases.lean) |
| [No.SignedCertificate.opened, ranked and linked](SignedCertificate.lean) | At one source, displayed answers can have multiple completions. The complete certificate determines the checked tuple including its hidden input values. | [Checked links](../tests/signed.py) |
| [No.SignedText.QueryRows.resolve_eq](QueryRows.lean) and [Application.input_order](SignedQuery.lean) | Reverse traversal of shared arithmetic resolves the same ordered source inputs as the query layout. | [Operand resolution](../src/core/frontend/computed.rs) |
| [No.InputCharge.whole, complete, budget and shortfall](InputCharge.lean) | The generated input suffix decodes to the hidden tuple. A digit budget fixes the paid prefix and the exact first unpaid position. | [Input and key traces](../tests/bench/answer_trace.rs) |
| [No.WordPool.Numeral.token_eq](IntegerInput.lean) and [No.PooledInput.certificate](PooledInput.lean) | Paid decimal words preserve the hidden input order, exact values and previous pool on rewind. | [Input loop](../src/core/lf_parse.rs) and [integer ingestion](../numbers/src/nat.rs) |
| [No.SharedCalc.PooledSource.trial_ok and certificate](PooledSource.lean) | The ordered input handles feed the original variable IDs and preserve arithmetic status on rewind. | [Computed argument checks](../src/core/frontend/computed.rs) |
| [No.ClaimBindings.check_iff](ClaimBindings.lean) and [No.PooledClaim.trial_eq and read_eq](PooledClaim.lean) | Live-word checks preserve pins, aliases and the computed answer decision under the stated LF obligations. | [Claim matching](../src/core/frontend.rs) |
| [No.WordPool.Arithmetic.comparison_eq](IntegerCompare.lean) and [No.FamilyDecision.all_ok](FamilyDecision.lean) | The full conjunction agrees with the family predicates on the displayed tuple under checked operand sorts. | [Closed decision](../src/core/lf.rs) |
| [No.FamilyRewrite.traversal](FamilyRewrite.lean), [ProofHead.entered](ProofHead.lean) and [ProofVisit.trace_ok and paid](ProofVisit.lean) | Instantiation and the closed decision determine proof checking visits at every fuel cut. | [Family reduction](../src/core/lf.rs) and [phase checks](../tests/bench/answer_trace.rs) |
| [No.LiteralSpine.visited](LiteralSpine.lean) and [No.ClaimKey.published](ClaimKey.lean) | Right-to-left weak-head visits preserve the typed public key and withhold it on exhaustion. | [Key extraction](../src/decoder/answers.rs) and [partial visits](../tests/bench/answer_trace.rs) |
| [No.ClaimVisit.traced and paid](ClaimVisit.lean) | A checked family application gives the same ordered visits as its scoped claim program at every fuel cut. | [Measured claim checks](../tests/bench/answer_trace.rs) |
| [No.ClaimElab.issued](ClaimElab.lean) | The opened claim and its family domains determine the checked application and its charge through the input boundary. | [Elaboration](../src/core/elab.rs) and [phase costs](../tests/bench/answer_trace.rs) |
| [No.ScalarTrial.visits and threshold](ScalarTrial.lean) | The assembled reader derives all phase visits and a sharp cutoff for publishing typed keys with rollback. | [Product trials](ProductPhaseCases.lean) and [measured fuel](../tests/bench/answer_trace.rs) |
| [No.PooledClaim.refuted_iff](PooledClaim.lean) and [No.ScalarTrial.rejection](ScalarTrial.lean) | The last proof tick separates exhaustion from wrong polarity after a successful match. Both withhold the key. | [Isolated trial](../src/core/lf_parse.rs) |
| [No.DecimalText.read_signed, signed_iff and between](DecimalText.lean) and [No.SignedCertificate.readback](SignedCertificate.lean) | All numeric fields of a checked certificate round-trip. Equal endpoint signs and digit counts give the same profile throughout an integer interval. | [Signed words](SignedSource.lean) |
| [No.ProbeOpening.opened, resumed and write_iff](ProbeOpening.lean) | A successful private probe yields a compact file for its exact witness when the ordered plan fits. Resumption preserves that witness. | [Private orders](../tests/signed_opening.py) |
| [No.SignedGraph.linked](SignedGraph.lean) | The LF graph uses the recovered tuple and its definition agrees pointwise with the decoded formula. | [Signed declaration graphs](#checking-the-elaborated-signed-definition) |
| [No.QuadraticBounds.project_ok](QuadraticRegion.lean), [hints_ok and work](QuadraticSweep.lean) | Signed coefficient aggregation preserves every satisfying root. Reverse emission is bounded by the original observation and producer entries. | [Quadratic bounds](#enumerating-bounded-scalar-answers) |
| [No.AnswerSupport.component_source](ComputedSupport.lean) and [Components.assembly_iff](SourceComponents.lean) | Independent component assignments assemble to exactly the witnesses of the original query, preserving alias and literal bindings. | [Source labels](FactorLabels.lean) and [disconnected controls](../tests/answer_support.py) |
| [No.AnswerSupport.Components.Table.join](ComponentProduct.lean) and [candidates_ok](ComponentSupport.lean) | Disjoint selections join without duplicate input rows, under one bound on local solves and product cells. | [Support verification](#enumerating-bounded-scalar-answers) |
| [No.AnswerSupport.Components.specialize_iff and specialize_partition](BoundarySlice.lean) and [connected_ok](ComponentSupport.lean) | A fixed source origin gives exact slices with reusable component labels. Successful joins cover all original input rows without repetitions. | [Conditional components](#splitting-a-connected-source-before-a-large-join) |
| [No.AnswerSupport.computed_exact, preimages_exact and index_order](ComputedSupport.lean) | Independent representatives recover all complete witnesses once, with one lexicographic rank per displayed key. | [Computed argument enumeration](#enumerating-bounded-scalar-answers) |
| [No.PolynomialFields.covers](PolynomialFields.lean), [PolynomialRuns.collect_ok](PolynomialRuns.lean) and [PolynomialSupport.rows_ok](PolynomialSupport.lean) | Intersecting all one-parameter polynomial restrictions gives each original source row exactly once, including computed inputs. | [Scaled products and reflected inputs](../tests/answer_support.py) |
| [No.PolynomialFields.subscriber_count, wake_count and ready_origin](PolynomialFields.lean) | Filling a source slot releases every occurrence, including aliases. A successful inverse identifies exactly one unresolved operand. | [Competing polynomial definitions](../tests/answer_support.py) |
| [No.WriterPlan.alternate, rejected](WriterPlan.lean), [dispatch_order, ticket_bound and execute](WriterQueue.lean) | Choosing a lower-degree formula keeps all original obligations and preserves each accepted physical assignment. | [Competing definitions](#competing-definitions-at-one-original-coordinate) |
| [No.ConflictRanks.witnesses, impossible](ConflictRanks.lean) and [refreshed](DivisorRetry.lean) | Only checked contradictions can remove original ordinals. Updated runs preserve each surviving witness and require new bounds. | [Checking a possible zero](#checking-a-possible-zero-before-retrying) |
| [No.DirectedBounds.InverseQueue.visits](InverseQueue.lean) and [discovered, protectedWrites](InverseDiscovery.lean) | Ordinary wakes take priority over still-needed inversions. The signed queue discovers and charges its own divisor requests. | [Signed producer schedules](#checking-signed-arithmetic-through-a-producer-schedule) |
| [No.DirectedBounds.Divisor.protectedWrites](InteriorDivisor.lean) and [Exterior.safeWith](ExteriorWrites.lean) | A same-owner divisor with no legal zero can supply an inverse once its earlier writes agree with the retained formula. | [Signed producer schedules](#checking-signed-arithmetic-through-a-producer-schedule) |
| [No.DirectedBounds.Sections.safe, guards](ProducerSections.lean) and [accepted, refused](TrialLedger.lean) | Filtering by physical owner preserves every speculative prefix and leaves cross-owner comparisons in place. Deferred point costs add across sections. | [Signed producer schedules](#checking-signed-arithmetic-through-a-producer-schedule) |
| [No.DirectedBounds.Exterior.retained_ok, partition and safe](ExteriorWrites.lean) | Multiple local writers can share a verified pivot while remaining equations own distinct destinations. | [Signed producer schedules](#checking-signed-arithmetic-through-a-producer-schedule) |
| [No.DirectedBounds.PointReplay.checked, Checked.safe and debit](PointReplay.lean) | A checked arithmetic completion at each legal rank bounds all speculative writes in any order, including inverse steps. | [Signed producer schedules](#checking-signed-arithmetic-through-a-producer-schedule) |
| [No.DirectedBounds.Writes.exact](ProducerOwnership.lean), [certified, safe_prefix and completion](DirectedBounds.lean) | Every alternative prefix respects the checked orientation, signed bounds and repeated-output checks. | [Signed producer schedules](#checking-signed-arithmetic-through-a-producer-schedule) |
| [No.ZeroProbe.product_iff, product_ok](ProbeValues.lean) and [run_exhausted](ZeroProbe.lean) | A nonzero scalar factor gives a unique integral inverse or a divisibility conflict. A depleted probe cannot refute an original value. | [Signed product probes](../src/solver/zero.rs) |
| [No.ConflictRanks.edited, Edit.replay and Edit.rechecked](RetryReplay.lean) | Paid conflicts remove old ranks while retaining order, multiplicity and the same specialized query on every surviving witness. | [Original-rank probe comparison](../tests/bench/retry.rs) |
| [No.Separator.Incidence.posted_eq](ReaderIndex.lean), [No.ZeroProbe.exclude_ok, budget and ask_ok](ZeroProbe.lean) | Each zero probe uses original rule occurrences and supplies nonzero evidence only through a checked contradiction. | [Late choices](#late-choices-on-original-coordinates) |
| [No.ZeroProbe.singular_ok](ZeroProbe.lean), [No.Fiber.certified](FiberRecovery.lean), [No.WriterBounds.Certificate.safe](WriterBounds.lean) | A checked slope determines one input after every feasible zero is ruled out. Original computations remain bounded in the presence of multiple writers. | [Late choices](#late-choices-on-original-coordinates) |
| [No.Fiber.mark_ok, missing_iff and Proposal.checked](FiberAgreement.lean) | Starting at the original pivot runs, checked visits recover the unique missing input and establish value agreement and bounds at all requested free slots. | [Producer decisions](../src/solver/polynomial.rs) |
| [No.Progression.solve_ok](Progression.lean), [No.RankedRuns.meetAlong_at](RunIntersection.lean), [No.ZeroProbe.excludeLines_ok](ZeroProbe.lean), [No.Fiber.cross_ok](FiberCross.lean) | Equal slopes at two independent pivots require compatible offsets, legal runs and a surviving symbolic test. | [Late choices](#late-choices-on-original-coordinates) |
| [No.LateChoice.Covered.unique and restored](LateChoice.lean), [target_iff](LateInverse.lean), [rank_zero_iff, admitted and discovered](LateSupply.lean) | A finite projected digit covers each source witness once. Deferred cross-owner obligations remain necessary at replay. | [Late choices](#late-choices-on-original-coordinates) |
| [No.AffineCover.Plan.rank_iff](AffineCover.lean) and [No.AffineCover.Sampler.projected](AffineSampler.lean) | Merging affine alternatives gives one rank per original candidate. Exact private probes recover supported keys with the same conditional count law. | [Correlated coordinates](#ranking-one-correlated-group) |
| [No.AnswerSupport.coverage, exact, visible_exact and rank_exact](AnswerSupport.lean) | Enumeration covers exactly the satisfying tuples of the decoded query. Projection retains a key iff some completion satisfies it. | [Scalar draws](../tests/answer_support.py) |
| [No.Exposure.remove, live_mass and split_totals](Exposure.lean) | Live cell counts give the remaining path masses. Subdivision preserves mass and adds an occurrence. | [Weighted paths](#weighted-paths-and-public-draws) |
| [No.WeightedTable.accounts](WeightedTable.lean), [occurrence, reweighted, sampled and retry](WeightedDraw.lean) | After coverage, path multiplicities and proof identity survive grouping. The public slot transcript determines the same distinct keys. | [Decoder comparisons](../tests/decoder.py) |
| [No.AnswerShuffle.remove_perm, same_keys, exhaustive and next](AnswerShuffle.lean) | Sparse slot removal samples projected keys without replacement under independent uniform slot choices. | [Bounded source support](#enumerating-bounded-scalar-answers) |
| [No.AnswerShuffle.advance_add, permuted_keys and application_first](AnswerProbe.lean) | Private membership resumes at the same key. A checked hit fixes the first key for every valid continuation of the chosen slots. | [First-answer comparison](../PERFORMANCE.md#probing-the-first-answer) |
| [No.DrawCursor.next_add, accounted, retry and outcome](DrawCursor.lean) | Global row fuel composes across pauses. A checker error keeps the exact pending cursor and a retry consumes no new slot choice. | [Rust cursor](../src/solver/ambient.rs) and [trace comparison](CursorCases.lean) |
| [No.DrawCursor.advance_future](DrawSemantics.lean) and [No.AffineCover.Sampler.checked, first_draw and recovered](AffineCursor.lean) | The affine cursor preserves each remaining displayed answer and recovers the exact source row at a hit. | [Overlapping alternatives](#ranking-one-correlated-group) and [signed openings](ProbeOpening.lean) |
| [No.RankedRuns.difference_mem, difference_normal and difference_select](RunDifference.lean) | Subtracting normalized interval streams preserves every surviving numerical rank. | [Independent fields](Rectangle.lean) and [correlated fields](AffineLine.lean) |
| [No.AffineCover.Numeric.select_eq and rank_iff](NumericLanes.lean) and [Sampler.computed_order and dense_iff](NumericCursor.lean) | Interleaved affine lanes support numeric rank and selection. Reordering preserves the recovered private row. | [Numeric order](#numeric-order-across-affine-lanes) |
| [No.SpanCheck.check_iff](SpanCheck.lean), [No.SpanRows.validates_ok](SpanRows.lean) and [No.AffineCover.Dense.issued and source_at](DenseLanes.lean) | A verified formula supplies an original private assignment at every certified answer rank, including the interior of each run. | [Coverage and lookup](#certifying-a-completion-at-every-rank) |
| [No.SignEnvelope.envelope, checks_iff and first_rank](SignEnvelope.lean) | Testing the sign breakpoints suffices for an eligible monotone checker, including the public key read. | [Replay at sign changes](#replay-at-sign-changes) |
| [No.ReplayTrace.joined, subtrace and first_rank](ReplayTrace.lean) | Scoped literal replay preserves ordered tick sites under widening. Exact reader correspondence implies sign-monotone charges. | [Measured LF phases](../tests/bench/answer_trace.rs) |
| [No.RunEnvelope.earliest, representative and replay](RunEnvelope.lean) | Legal-rank search covers every reachable sign pattern for a fixed affine row across gaps. | [Opposing signs](../tests/bench/answer_trace.rs) |
| [No.AffineLine.compiled, canonical, census and first_rank](AffineLine.lean) | A single affine class uses the first varying visible slope to restore sorted ranks while retaining hidden arguments for replay. | [One affine class](#one-affine-class-in-source-order) |
| [No.AffineLine.index_iff, recover_iff and publication_count](AffineInverse.lean) | An original affine key determines one private assignment. A failed replay withholds the whole ordered result. | [Checked publication](#one-affine-class-in-source-order) |
| [No.RunProfiles.transition and test_iff](RunProfiles.lean) | When each profile occupies a single interval, bisection finds every adjacent change across all legal runs. | [Computed input ticks](ComputedLine.lean) |
| [No.RunProfiles.accounting](ProbeWork.lean) and [No.CellProfiles.work, axis and combined](CellProfiles.lean) | Cached bisection, decimal changes and shared LF trials have separate bounds over the legal ranks. | [Profile search](../src/solver/line.rs) |
| [No.QuadraticProfiles.ranks_iff](QuadraticProfiles.lean) and [certified](QuadraticCertificate.lean) and [coverage and text_iff](QuadraticReplay.lean) | Each quadratic uses its own turn. The shared probes preserve the joint observation on a single original assignment. | [Profile search](../src/solver/line.rs) |
| [No.QuadraticRanks.valid, full and printed_count](QuadraticRanks.lean) | A leading affine pivot gives a checked inverse and exact publication counts on the certified image. Full support additionally requires coverage. | [Ranked witnesses](#one-affine-class-in-source-order) |
| [No.ComputedLine.compact, first_rank and published](ComputedLine.lean) | A checked visible pivot fixes hidden inputs. Signed digit profiles suffice under the stated reader correspondence. | [Computed affine line](#one-affine-class-in-source-order) |
| [No.AnswerPhases.shared, key_trace and key_value](AnswerPhases.lean) | Shared definitions and repeated result uses receive separate charges. Reverse key reads restore every declared argument. | [Source key visits](../src/core/lf.rs) |
| [No.AliasVisit.equal_eq and matching_eq](AliasVisit.lean) | The scalar comparison path determines the matching charge of repeated direct arguments after source casts. | [Kernel equality](../src/core/lf.rs) and [forced values](../src/core/nbe.rs) |
| [No.SharedCalc.walk_eq](SharedCalc.lean), [computations_iff](ApplicationCalc.lean) and [No.ComputedReplay.accepts_shared](ComputedReplay.lean) | Evaluating shared arithmetic bindings and checking every use gives the same result as checking the source equations. | [Computed queries](../src/core/frontend/computed.rs) |
| [No.SharedCalc.equations](SharedCalc.lean) and [NumericView.Call.target and equality](NumericView.lean) | Posted arithmetic equations preserve the original solution projection for fixed and compared outputs, including repeated links and unused natural parameters. | [Numeric views](../src/core/frontend/views/arithmetic.rs) |
| [No.SharedCalc.Stream.lookup, stopped, unpublished and replay_eq](StreamCalc.lean) | Grouped observations preserve the first failure and the register table of the successful prefix. | [Forward replay](../src/core/frontend/computed.rs) |
| [No.SharedCalc.Pooled.replay_ok, trial_eq and application](PooledCalc.lean) | Pooled registers preserve values and errors through the shared arithmetic walk. Rewind restores the caller’s pool. | [Isolated answer trials](../tests/bench/answer_trace.rs) |
| [No.ComputedReplay.recovered, correspondence and paid_eq](ComputedReplay.lean) | The interpreter checks every input against its source use and preserves the full paid prefix within each profile. | [Answer phases](../tests/bench/answer_trace.rs) |
| [No.PrivateComponent.fixed, same_rank, empty and alternatives](PrivateComponent.lean) | A sole surviving private root fixes its original fields and charges while leaving each public rank unchanged. | [Hidden proof arguments](../RELATIONS.md#independent-affine-classes) |
| [No.ReplayBudget.additive, reference and maximum](ReplayBudget.lean) | One-class trials against a shared reference determine the exact charge of the assembled source witness. | [Independent replay costs](#combining-independent-replay-costs) |
| [No.ReplayBudget.from_roots, joint and admitted](ReplayProbes.lean) | Legal-rank probes produce an attaining witness and decide strict budget admission for the fixed reader. | [Original positions](SourceComponents.lean) |
| [No.RankTransport.permutation, compose, inverse and No.AffineView.View.ranks](RankTransport.lean) | A support bijection reindexes ranks. Monotone and antitone maps simplify the permutation to the original or reversed order. | [Ranking interleaved affine classes](#ranking-interleaved-affine-classes) |
| [No.AffinePivots.sum_rank and No.ComputedPivots.peak_rank](AffineOffsets.lean) | One-root offsets from rank zero add up to the rank of the assembled maximum-cost witness. | [Independent replay costs](#combining-independent-replay-costs) |
| [No.ComputedPivots.inspected and text_threshold](AffineInspection.lean) | A successful inspection computes a legal maximum-cost witness and the exact strict budget boundary for generated decide text under the supplied visit model. | [Independent replay costs](#combining-independent-replay-costs) |
| [No.ComputedPivots.legal_value, complete and text_iff](ReplayAdmission.lean) | Every probe of a supported active product is a source witness. Admission agrees with exhaustive replay at every allowance. | [Independent replay costs](#combining-independent-replay-costs) |
| [No.SwapRemove.rank_step, census and sorted_table](SwapRemove.lean) | Dense removal and sparse replacement give the same selected rank and remaining slot order. | [Census traversal](../src/decoder/answers.rs) |
| [No.LimbOrder.fixed and canonical](LimbOrder.lean) and [No.AnswerKey.injective and numeric](AnswerKey.lean) | Packed keys retain the sorts and values of every argument. At fixed sorts the table has the numeric tuple order. | [Key comparison](../src/decoder/answers.rs) |
| [No.AnswerKey.divideLimb_exact and decimal_eq](AnswerDecimal.lean), [write_eq](AnswerDisplay.lean) | Division by one limb yields the exact quotient and remainder. Rendering uses the recovered values and original implicit positions. | [Division](../numbers/src/nat.rs) and [answer rendering](../src/decoder/answers.rs) |
| [No.AnswerKey.sorted_table, displayed, display_injective and printed_count](AnswerDisplay.lean) | Display preserves key identity at fixed sorts and implicit positions. Prefix counts apply to the emitted lines. | [Natural spelling](DecimalText.lean) and [sampling](SlotBits.lean) |
| [No.WordPool.inline_some, signed_ok and import_ok](WordPool.lean) | Packing, index extraction and cross-pool import preserve the integer and its typed key under the live-pool contract. | [Number pool](../numbers/src/lib.rs) |
| [No.WordPool.History.chain_exact, same, imported and copy_eq](PoolChains.lean) | Hash collisions preserve value equality inside a live pool. Prefix copy and rewind agree on every retained chain and address. | [Pool lifetime](../numbers/src/lib.rs) |
| [No.WordPool.History.rewind_keep, saved and window](WordKeep.lean) | Retaining one live result preserves the prefix and places a reclaimed base at the mark. Old addresses survive exactly under the stated lifetime conditions. | [Retained comparison windows](../src/affine/comparisons.rs) |
| [No.WordPool.Arithmetic.combineWords_iff, combineWords_eq, add_eq and sub_eq](IntegerPool.lean) | Signed add and subtract give exactly the word and store of the mathematical result. | [Inline and pooled arithmetic](../numbers/src/lib.rs) |
| [No.WordPool.Arithmetic.mul_eq](IntegerProduct.lean) | Multiplication gives the same word and store contract, including high-limb overflow and exact cancellation of signs. | [Schoolbook rows](../numbers/src/nat.rs) |
| [No.WordPool.Arithmetic.single_divide and small_divisor](IntegerDivide.lean) | Signed correction preserves the Euclidean quotient, remainder and original live handles. | [Pool division](../numbers/src/lib.rs) |
| [No.WordPool.Binary.limb_ok and divide_eq](IntegerWide.lean) | Limb-local shifts and subtraction give exact Euclidean division across all widths. | [In-place long division](../numbers/src/nat.rs) |
| [No.WordPool.Width.test_eq](IntegerWidth.lean) and [No.WordPool.Root.solve_eq](IntegerRoot.lean) | Bit budgets measure the full magnitude. Restoring square root computes the floor and detects perfect squares. | [Language integers](../numbers/src/lib.rs) |
| [No.WordPool.Centered.compute_ok, polynomial and affine](WordWindow.lean) | Integer endpoints and the omitted interior preserve exactly the points satisfying both bounds. | [Quadratic propagation](../src/integer_domain/arithmetic.rs) |
| [No.WordPool.Product.roots](WordRoots.lean) | Exact product roots respect both endpoints and holes, with no repeats. | [Affine product choices](../src/affine.rs) |
| [No.WordPool.Residue.bounded and forced_product](WordResidue.lean) | A signed product with explicit bounds visits at most two more representatives than there are distinct holes. | [Forced products](../src/affine.rs) |
| [No.WordPool.Views.image_ok and pull_ok](WordViews.lean) | The live image and inverse image intersect explicit bounds and exclusions exactly. | [Domain intersections](../src/integer_domain.rs) |
| [No.WordPool.Distances.measured](WordDistance.lean) and [No.WindowOffsets.filtered](WindowOffsets.lean) | Rebased offsets enumerate exactly the ordered surviving labels after checked subtraction, clipping and deduplication. | [Window offsets](../src/integer_domain.rs) |
| [No.WordPool.Windows.restrict_ok and ranked](LiveWindow.lean) | Both width checks succeed on an admitted window. Failure restores the pool. Success preserves the chosen coordinate and supplies each surviving ranked value. | [Candidate values](../src/solver.rs) |
| [No.WordPool.Project.root_domains, candidates_ok and original](WordProjection.lean) | Fixed points reach the final representative. Product choices retain the original positions and all remaining obligations. | [Affine choice](../src/affine/products.rs) |
| [No.AffineView.Square.retained, charged and deferred](SquareChoice.lean) | Typed inverse squares retain the original operand witness and preserve any deferred window. | [Decoded signs and recovered inputs](../tests/decoder.py) |
| [No.WordPool.Links.Tracks.read and sum_bound](WordFind.lean) | A live walk takes at most the floor of the base-two logarithm of the component size. | [Parent traversal](../src/affine.rs) |
| [No.WordPool.Links.relate_ok](WordRelate.lean) and [execute, rejected and projected](WordForest.lean) | Ordered signed links preserve original IDs through joins and fixed cycles. Accepted forests supply the live projection. | [Affine forest](../src/affine.rs) |
| [No.WordPool.Links.Slots.walk_ok](ForestSlots.lean) and [relate_ok, projected and wake_ok](ForestJoin.lean) | Indexed links preserve the original representative, reflected offset, component size and listener registration. | [Compact parent array](../src/affine.rs) |
| [No.WordPool.Links.Slots.at_path, selected and No.AffineView.Projection.Seen.first](RefineOrder.lean) | A selected ID keeps its own slot. Without a selection the scan visits each requested root in the coordinate of its least original ID. | [Affine refinement](../src/affine.rs) |
| [No.WordPool.Links.Slots.detach_ok](SlotUndo.lean) and [Trail.related, link_growth and lookup](TrailUndo.lean) | Reverse-order undo and arena rewind recover the original parent array, reader heads, pairs and lookups. | [Reversible trial](../src/affine/observers.rs) |
| [No.WordPool.Edges.collect_ok, reconstruct and incidence](WordEdges.lean) | Signed links account for exactly the selected producer equalities. Residual factors still use the original positions. | [Scalar producers](../src/scalar.rs) |
| [No.WordPool.Review.transport_ok](WordQuestion.lean) and [clip_ok](WordClip.lean) | Signed links transport a live comparison window. Incident restrictions preserve any satisfying peer in that window. | [Guard clipping](../src/scalar/guard.rs) |
| [No.WordPool.Review.retry, reviewed and at_entry](WordGuard.lean) | A successful exclusion justifies skipping the comparison at this key. The charged trace gives the minimum replay allowance. | [Guard review](../src/scalar/guard.rs) |
| [No.BitTape.below_iff](BitTape.lean) and [draw_iff, unique and publication_count](SlotBits.lean) | Rejection sampling preserves the exact suffix and gives each checked order the same bit-prefix count at fixed retries. | [Word replay](TapeCases.lean) |
| [No.LivePrefix.choose_iff, positive_decision and fallback_iff](LivePrefix.lean) | Ordered neighbors suffice for exact live-prefix coverage. Positive score tests retain the same choice under the stated rounding conditions. | [Local draws](../src/frontier.rs) |
| [No.AffineEndpoints.check_iff and reduced_eq](AffineEndpoints.lean) | Affine bounds and equalities need only the two extrema. Disequalities additionally require their forbidden roots to be absent. | [Single affine class](../RELATIONS.md#a-single-affine-class) |
| [No.Rectangle.compile_ok, source_witness and census_rank](Rectangle.lean) | Each independent public tuple has its numerical census rank and a private completion whenever every private field is inhabited. | [Independent fields](#ranking-independent-scalar-fields) |
| [No.AnswerOrder.prefix_count, source and visible_next](AnswerOrder.lean) | Filtering a uniform permutation by exact projected membership gives equal counts for each possible next key. | [Answer support](AnswerSupport.lean) |
| [No.Projection.no_nat_count](Projection.lean) | At most ⌊(B−1)/253⌋ pairwise coprime divisors of a positive integer below 2^B can each be at least 2^253. | [Prime selection](../proof/src/field.rs) |
| [No.Lowering.compile_iff](Lowering.lean) | The emitted gate plan and resolved scalar clauses have the same bounded assignments. | [Clause expansion](../src/air.rs) |
| [No.Index.substitute_both, instantiate and instantiate_ty](Index.lean) | Substitution acts on the natural and type environments, including under quantifiers and inside ordered family arguments. | [Substitution](../src/core/lf.rs) |
| [No.Index.substitute_motives and instantiate_motive](Index.lean) | Substitution of a motive agrees with interpreting its body as a predicate on lists of naturals, including under other motive binders. | [Erased motives](../BACKEND.md#erased-motives) |
| [No.Index.normal_ok and conversion](Index.lean) | Folding closed arithmetic and turning a specialized natural arrow into a natural product preserve the proposition. | [Mixed quantification](#natural-quantification) |
| [No.Index.verifiedIn, verified and refutes_fiber](IndexedUsage.lean) | Accepted evidence is sound under a valid context for each interpretation of natural, type and motive variables. A checked counterexample refutes its own instance. | [Counterexamples](../examples/refute.no) |
| [No.Index.least and exhausted](Find.lean) | Successful bounded search returns the least false natural instance. Exhaustion certifies only the scanned range. | [Search comparisons](../tests/indexed.py) |
| [No.Index.accept_sound and accepts_first](Counterexample.lean) | A passing answer has the requested name and refutes the fiber within the bound. The least false instance always gives such an answer for a well-scoped query. | [Counterexample reader](FindText.lean) |
| [No.CheckedNaturalLink.linked and fixed_inputs](CheckedNaturalLink.lean) | A decoded natural ring opening fixes the hidden inputs of every linked LF proof, even at the same displayed answer. | [Projection replay](../tests/judgment.py) |
| [No.Source.exact, certify and frequent](Source.lean) | The checked wire annotations describe the input proposition. Accepted answers carry evidence for the actual vector of natural arguments. | [Source comparison](SourceText.lean) |
| [No.LocalNatural.applied, defined and charged](LocalNatural.lean) | Instantiation preserves the outer slots, substitutes arguments in order and agrees with evaluating the body in the extended environment. The size check counts repeated uses. | [Local arithmetic reader](NaturalBody.lean) and [triangle replay](../tests/judgment.py) |
| [No.SourceText.relationValues_ok](SourceText.lean) | Reconstruction checks the visible answer and the separate input suffix against the prepared record and proves the relation on the visible arguments. | [Independent witnesses](../tests/judgment.py) |
| [No.Scalar.validated_iff and frequent_decide](Scalar.lean) | For a checked lowering and a prepared assignment, exact replay is equivalent to intermediate coherence and ground LF inhabitation. The nested counting criterion implies `decide`. | [Scalar compilation](../src/jit.rs) |
| [No.Judgment.iff_record and frequent_to_decide](Judgment.lean) | Logical inhabitation coincides with a bounded completion for the specific triangle family. The sampled counting criterion implies a checked ground decision in the core. | [One source definition](../examples/pythagoras.no) |
| [No.Triangle.checked_iff and wrong_pair_count](Triangle.lean) | Characterization of both solutions and the deterministic projection bound for a fixed invalid record. | [Triangle exports](TrianglePlans.lean) |
| [No.Encoding.unique_opening](Encoding.lean) | For one decoded plan, equal commitment input bytes imply the same nonce, all the same wire values, and the same input assignment. | [Streaming encoding](../proof/src/record.rs) and [cross-check](../proof/examples/check_encoding.rs) |
| [No.Postfix.certificate and sound](Postfix.lean) | Passing instruction streams build typed quantitative evidence and consume every linear input once on every path. | [Term instructions](../proof/src/comparison/search/term.rs) |
| [No.Footprint.equivalent and stack_iff](Footprint.lean) | A resource mask fits precisely when residual checking can succeed. Full consumption gives the full mask. | [Residual checker](Usage.lean) |
| [No.Stack.typed](Stack.lean) | A valid stack trace from empty to a single goal with all resources yields a typed body with one use per linear input on every path. | [Term checker](Postfix.lean) |
| [No.Selector.one_hot](Selector.lean) | Boolean flags and the Boolean idle complement select at most one opcode when small counts embed injectively. | [Opcode flags](../proof/src/comparison/search/term.rs) |
| [No.StackAir.accepted](StackAir.lean) | Selected per-slot field updates enforce stack operations and resource masks. | [Additive stack](Stack.lean) |
| [No.StackSignals.evidence](StackSignals.lean) | The 12-slot transition equations, boundary conditions and public type assumptions imply an accepted postfix witness. | [Field transitions](../proof/src/comparison/search/term.rs) |
| [No.Proth.prime and radix](Proth.lean) | The candidate criterion implies primality and the exact power-of-two root orders. | [Checking the field](PrimeCheck.lean) |
| [No.PrimeCheck.accepted and fft_root](PrimeCheck.lean) | The executable candidate test supplies the modular and field root conditions. | [Runtime selection](../proof/src/field.rs) |
| [No.PrimeField.field and checked_radix](PrimeField.lean) | A certified modulus supplies the field and residue encoding. The accepted root specializes to each supported width. | [Arithmetic specification](Montgomery.lean) |
| [No.CandidateMask.pack_unpack, unpack_pack and same_iff](CandidateMask.lean) | The first 128-bit word splits into a 124-bit candidate index and four discarded bits, with equal indices precisely for equal candidate moduli. | [Transcript experiment](../tests/late.py) |
| [No.Candidates.first and ring_evidence](Candidates.lean) | The chosen pair is the first success. Distinct accepted moduli supply the size and coprimality hypotheses of the projection bound. | [Differential test](../tests/late.py) |
| [No.FieldDraw.Challenge.bound, Attempts.bound and outside](FieldDraw.lean) | With fresh ideal 256-bit words, the low 254 bits and rejection tests give the field and outside-point mass bounds. The denominator for heavy points includes tapes that exhaust 128 attempts or remain unfinished at a finite prefix of the inner loop. | [Field challenge](../proof/src/field/fold.rs) and [outside point](../proof/src/field/deep.rs) |
| [No.TwoCoset.geometry, reserve, excluded and point](TwoCoset.lean) | A larger radix separates two fourfold cosets from each other and the trace roots. If the shift raised to the power `4n` is `−1`, the construction uses a radix of order `16n` in place of `8n`. A fresh outside draw excludes at most `1 + 9n` values. | [Paired samples](MaskedView.lean) and [reserve geometry](SplitReserve.lean) |
| [No.HonestRate.selected_rate, no_candidate and total](HonestRate.lean) | The honest causal prover reaches linked acceptance except for candidate search failure and at most 33 · 2⁻²⁵⁶ of selected tapes under the conditional sampling laws. | [Linked proof](NativeHeader.lean) |
| [No.NativeRefusal.challenge, outside_errors and runtime](NativeRefusal.lean) | Given a certified field and fresh ideal blocks of the requested size, one outside-point call fails with probability at most 3 · 2⁻²⁵⁶ at the runtime budget. | [Field and outside draws](NativeFri.lean) |
| [No.Compare.compile_iff](Compare.lean) | Every prepared satisfying record has exactly one bounded extension satisfying the ring equations. | [Width and mutation tests](../tests/ring.py) |
| [No.Compare.frequent_evidence](CompareLink.lean) | Under the same sampled-trace conditions for the expanded plan, the original arithmetic LF link succeeds. | [Reconstruction](ArithmeticText.lean) |
| [No.ArithmeticLink.text_sound](ArithmeticText.lean) and [frequent_link](ArithmeticLink.lean) | A successful four-way link supplies a checked ground judgment. The same link follows conditionally from the sampled-trace assumptions. | [Four-way checks](../tests/record.py) |
| [No.CheckEvents.union_sound, variable_roles and fitsInstance_iff](CheckEvents.lean) | Merging binder addresses adds disjoint footprints in any slot order. Core graph readback distinguishes type and object occurrences and bounds each type instance before expansion. | [Fixed-width derivations](../BACKEND.md#fixed-width-events) and [mutation tests](../tests/events.py) |
| [No.Index.fitsNat_iff, fitsType_iff and fitsMotive_iff](IndexBounds.lean) | Measuring a substitution before expansion checks the exact size and height of the instance. | [Event replay](#lf-events-against-a-source-signature) |
| [No.EventTyping.typed](EventTyping.lean) | Equality of the demanded tag pairs implies successful core type checking. Context lookup and elimination annotations use the public term. | [Event plan](../BACKEND.md#proving-typing-and-linear-usage) |
| [No.IndexEvents.motiveArg_iff](IndexEvents.lean) and [No.IndexTyping.typed](IndexTyping.lean) | An accepted derivation reads back the graph with its actual natural, type and motive arguments. Agreement of the type equations implies checking at the instantiated goal. | [Mixed binders and grades](../tests/events.py) |
| [No.IndexEvents.globals_fixed](EventClosed.lean) and [No.Index.normal_inst, normal_instTy and normal_instMotive](IndexNormal.lean) | Closed declarations survive weakening. Normalizing a body before substitution preserves the normal form of the result. | [Mixed substitutions](../tests/events.py) |
| [No.IndexEvents.ready](EventOrder.lean) and [No.EventText.graph_depth](EventText.lean) | Framing supplies the synthesis flags and pair bounds. Graph descent fits the annotation depth. | [Event replay](../tests/events.py) |
| [No.IndexEvents.canonical_reading, sound and validate_eq](EventUsage.lean) | Successful replay implies successful annotation. Restoring annotation and independent verification gives the same Boolean result on every input. | [Graph readback](EventReadback.lean) |
| [No.IndexEvents.term_typed, witness_typed and witness_holds](EventUsage.lean) | Each replayed term admits a typed graph reading with the recorded linear footprint. Successful replay yields the goal under the opaque declarations. | [Dropped and copied inputs, interleaved binders](../tests/events.py) |
| [No.UseCount.run_iff](UseCount.lean) | The two-number certificate at zero is equivalent to an empty run for supported flows. An erased subterm contributes zero after independent scope and type checks. | [Arithmetic records](EventProof.lean) |
| [No.EventProof.values_evidence, text_evidence and frequent_link](EventProof.lean) | The producer's record contains the inputs extracted from the rows. Link acceptance gives typing and quantitative verification against the decoded source. Frequent residual acceptance at two distinct certified primes suffices for a fixed prepared opening with exact omitted definitions. | [Full and compact links](../tests/event_proofs.py) |
| [No.Permutation.assigned_iff](Permutation.lean) and [No.PermutationTape.sound](PermutationTape.lean) | Equal counts and matching sums in each class characterize type-preserving permutations. An accepted block selects such an order. | [Permuting linear inputs](../BACKEND.md#permutations-within-a-type) |
| [No.Relative.rankable](Relative.lean) and [No.PlanTree.pair_iff](PlanBinding.lean) | A nested pair shares its exact capture set. The two arms can reorder matching inputs independently. | [Shared captures](../BACKEND.md#sharing-captures-in-an-additive-premise) |
| [No.ChoiceTape.exact_iff](ChoiceTape.lean) | With the public slots fixed, a selection passes exactly for the private values generated by its encoder. | [Declaration choices](../BACKEND.md#choosing-a-declaration) |
| [No.Spine.transfer](Spine.lean) and [No.PlanTree.Row.filled](PlanRow.lean) | A specialized linear application supplies closed evidence. Filling a validated indexed tree gives typed evidence and preserves the selected heads and addresses. | [Indexed inputs](../examples/route.no) |
| [No.PlanTree.uses_eq](PlanCounts.lean) and [prepend_iff](PlanApplication.lean) | Evidence recovers each argument's capture counts. The corresponding address split preserves disjointness. | [Local and global competition](../BACKEND.md#sharing-sites-between-locals-and-constants) |
| [No.IntegerRows.entails](IntegerRows.lean) and [No.Pattern.Rigid.Linear.infer_keeps](PlanLinear.lean) | Mandatory affine rows can determine a literal without guessing the remaining indices. | [Joint constraints](../BACKEND.md#combining-arithmetic-constraints) |
| [No.Index.Ix.inverse_iff](IndexInverse.lean) and [No.Pattern.Rigid.Equation.replay](PlanEquation.lean) | A unique unary inverse gives a literal whose substitution normalizes to the requested value. | [Arithmetic indices](../BACKEND.md#inferring-a-literal-from-arithmetic) |
| [No.Pattern.Rigid.selected, keeps_level and literal_forced](PlanSupport.lean) | Local labels constrain live index choices without losing a compatible selected level. | [Rigid premises](../BACKEND.md#resolving-live-indices-from-local-premises) |
| [No.PlanTree.Alternatives.forced and remaining](PlanTree.lean) | Each sibling contributes only mandatory captures, preserving every disjoint placement. | [Polymorphic methods](../BACKEND.md#opening-a-polymorphic-method) |
| [No.PlanTree.Capacity.decreases](PlanCapacity.lean) | Intersecting available labels with earlier ones shortens the list exactly when some multiplicity has decreased. | [Shared and competing inputs](../tests/spine.py) |
| [No.PlanTree.Program.case_slot](PlanTree.lean) | An ordinary case operator has the generated type at its source-registered slot. | [Ordinary cases](../BACKEND.md#planning-an-ordinary-generated-case) |
| [No.PlanTree.Program.projection_slot and model](PlanTree.lean) | Every extra slot comes from a generated projection. A graph using a projected head has the same signature. | [Dependent cases](../BACKEND.md#inferring-a-dependent-case-motive) |
| [No.Pattern.anchored_iff and exhausted](Pattern.lean) | A whole premise or result determines a canonical body at independently fixed indices. Saturated local families cannot supply disjoint siblings. | [Interleaved method arguments](../BACKEND.md#inferring-a-family-argument-from-a-premise) |
| [No.Pattern.Markers.profile_iff](PlanProfile.lean) and [Symbolic.rankable_iff](PlanOrbit.lean) | Complete marker classes determine the lexical positions up to exchanges preserving every marker multiplicity. | [Permuting erased indices](../BACKEND.md#permuting-erased-indices) |
| [No.Pattern.Tower.specialized](PlanTower.lean) and [Symbolic.captures_iff](PlanOrbit.lean) | Each order restores the payload and uses exactly the captures of its concrete application. | [Mixed and symbolic heads](../tests/spine.py) |
| [No.Pattern.Joint.restrict_iff, commute and sameObservation](PlanRelation.lean) | One label constrains all its occurrences together. Independent assignments commute and covered candidate sources are redundant. | [Interacting families](../BACKEND.md#checking-interacting-family-arguments) |
| [No.Pattern.abstractMotive_eq_iff](PlanAbstract.lean) | Simultaneous abstraction is inverse to instantiation on canonical bodies at distinct variables. | [Reversed indices](../tests/spine.py) |
| [No.PlanTree.projected_head](PlanApplication.lean) | A checked projected head first instantiates its motive at the declared arity. | [Bare-product rejection](../tests/spine.py) |
| [No.PlanTree.reusable_iff](PlanApplication.lean) | For a captured term, the reusable argument check succeeds exactly at empty demand. | [Induction methods](../BACKEND.md#reusable-operands-and-induction) |
| [No.PlanTree.bindUntracked_iff and introUntracked_iff](PlanBinding.lean) | Erased and reusable binders preserve the captured addresses and read back their lexical grades. | [Mixed binders](../tests/spine.py) |
| [No.Pattern.Telescope.peel_apply and apply_stamp](PlanTelescope.lean) | Readback recovers all ordinary operands and the selected dependent arguments in a mixed telescope. | [Interleaved applications](../BACKEND.md#dependent-natural-arguments) |
| [No.PlanTree.index_iff](PlanScope.lean) and [ranks_iff](PlanApplication.lean) | A dependent natural argument uses its own lexical variable and exact linear address. | [Live index](../examples/dependent.no) |
| [No.PlanTree.complete, replay and unique](PlanTree.lean) | Each legal filling of a validated application tree has bounded cells at its declared offset. Distinct accepted records under one mixed plan give distinct proofs. | [Source-only plans](#linear-applications-from-the-source-alone) |
| [No.Routing.compiled](Routing.lean) | In the general plan active branches yield typed evidence with a checked footprint and inactive branches consume nothing. | [Application trees and projections](../tests/spine.py) |
| [No.Applications.text_evidence and frequent_link](Applications.lean) | A source-linked opening yields quantitative evidence for the decoded goal under its global assumptions. Frequent residual acceptance at three distinct certified primes suffices for a fixed prepared opening with exact omitted definitions. | [Distinct applications under one plan](../tests/spine.py) |
| [No.TermLink.physical_compact and physical_masks](TermLink.lean) | Both physical stack models imply closed LF evidence after restoring the public telescope. | [Link tests](../tests/core.py) |
| [No.TermLink.sound](LinkedText.lean) | Linked acceptance ties the graph's decoded claim and syntax to the reconstructed instruction stream. | [Swap replay](../PROOFS.md) |
| [No.Compact.recover and checked](Compact.lean) | Push counts recover disjoint resource sets and unrestricted application forbids argument captures. | [Arrow-only instructions](../proof/src/comparison/search/term.rs) |
| [No.Counters.accepted](Counters.lean) | With injective counts through 65,535, a valid compact trace produces an accepted witness. | [Compact counter layout](../proof/src/comparison/search/term.rs) |
| [No.Record.check_iff and rejected_count](Record.lean) | Exact checking is equivalent to the decoded relation. For a prepared record that fails, the full-domain trace theorem bounds accepting characteristics. | [Independent reader](CheckRecord.lean) and [runtime](../proof/src/record.rs) |
| [No.Bridge.complete, accepted_count and enough](Bridge.lean) | Exact acceptance implies linked modular acceptance. A fixed false assignment passes at most the public divisor bound, so exceeding it gives deterministic acceptance of the integer statement. | [Replay](../proof/src/record.rs) and [bounds](../proof/src/opening.rs) |
| [No.FirstFailure.first, cap_le and trial_rate](FirstFailure.lean) | Price the first failed equation of a fixed assignment using only public widths and earlier gates. | [Plan magnitudes](../proof/src/tape/magnitude.rs) |
| [No.MultiProjection.single, attempts and distinct](MultiProjection.lean) | Projection only, for a fixed record per pin and all prescribed late characteristics. | [Prospective repetition](../SOUNDNESS.md#prospective-repeated-projection) |
| [No.Polynomial.Degree.zeros](Polynomial.lean) | A polynomial of degree at most d vanishing at more than d distinct points vanishes everywhere. | [Quotient check](../proof/src/field/padding.rs) |
| [No.Air.trace_iff](Air.lean) | Arithmetic constraints on the lowered rows and exact side conditions are equivalent to the linked modular check, including arbitrary inactive payloads. | [Selectors](../proof/src/field/padding.rs) |
| [No.Air.false_trace_count](Air.lean) | The full-domain quotient check on linked, covered, degree-bounded traces inherits the public bound on accepting characteristics. | [Projection soundness](../SOUNDNESS.md) |
| [No.Fingerprint.collisions](Fingerprint.lean) | Two distinct fixed columns with n real wires pass the scaled multilinear and Horner equality at fewer than n distinct admissible challenges, regardless of aligned length. | [Integer and field opening](../proof/src/field/link.rs) |
| [No.column_link](Link.lean) | Low-bit-first multilinear folding, scaled by the product of the denominators, equals the Horner fingerprint of the first 2^depth values. The challenge lies outside the subgroup. | [Column link](../proof/src/field/link.rs) |
| [No.DeltaTape.transport, gather_change and fingerprint](DeltaTape.lean) | Propagating weights through sums and products at two checked endpoints preserves the weighted change, including repeated addresses. | [Change audit](../proof/src/field/link/delta.rs) |
| [No.DeltaTape.one_wrap and four_roots](DeltaTape.lean) | Reduction on the roots can leave a nonzero quotient off the domain. | [Product control](../PROOFS.md#checking-changes-across-products) |
| [No.ProductCut.product, change and compose](ProductCut.lean) | A product differs from its interpolant by `(T^n−1)D`. The change in this term corrects the reverse product rule. The multiply selector contributes `M D` to the quotient. | [Off-domain products](../PROOFS.md#checking-changes-across-products) |
| [No.ProductCut.full_iff, padded and blended](ProductCut.lean) | The quotient fits degree `2n−3` on the full coset iff all trace rows satisfy the constraint. With correct openings the mixed column fits degree `2n−1`. | [Field composition](../proof/src/field/composition.rs) |
| [No.Separator.Exact.restore, unaffected and disconnected](ComponentRows.lean) | Replacing a guarded parameter by its live value preserves the local row indices. Other components retain their private choices. | [Reusing component answers](../RELATIONS.md#reusing-complete-component-answers) |
| [No.Separator.Exact.store_part, store and Reading.unique](ComponentRows.lean) | Given an acyclic definition order, the unpinned local choices preserve each table. All original choices together determine at most one checked record. | [Scalar reconstruction](../src/scalar.rs) |
| [No.Separator.Summary.reduce_iff, contract, monotone and idempotent](ReducedCover.lean) | Trimming each run to supported endpoints preserves exactly the joint support of the hull, mask and runs. The order compares runs by containment in an old run. An empty reduction refutes the branch under the original pins. | [Shared coordinates](../RELATIONS.md#searching-through-a-shared-coordinate) |
| [No.Separator.Summary.unscale_iff and Conditional.inverse](ScaleInverse.lean) | A fixed positive factor gives the exact preimage of the result cover. Replaying either operand order retains the original gate and pin assumptions. Zero checks only the output. | [Shared coordinates](../RELATIONS.md#searching-through-a-shared-coordinate) |
| [No.Separator.SparseSupport.image_iff, product and after_pins](SparseSupport.lean) | A capped rectangle gives singleton candidates in strict order. Multiple input pairs can share one candidate. Rechecking pins filters this support, while the original gate still decides whether a candidate has a witness. | [Sparse projection](../src/scalar/projection.rs) |
| [No.Separator.Conditional.variableScale and applyScale](VariableScale.lean) | A changing cofactor gives necessary quotient bounds. Applying the proposal to the current slot keeps earlier restrictions, including when the product aliases an input. The original gate and pins justify each exclusion. | [Shared coordinates](../RELATIONS.md#searching-through-a-shared-coordinate) |
| [No.Separator.enumerate_exact and Exact.fiber](ComponentRows.lean) | Given exact local tables and distinct separator candidates covering the solutions, every checked assignment satisfying the pins has a unique cursor. Filtering by an observable key retains all its witnesses. | [Separator joins](../src/scalar/separator.rs) |
| [No.Separator.piece_finite, traversal_perm and traversal_exact](ComponentTraversal.lean) | Scheduling a component's unpinned variables gives a stable exact table with sufficient fuel. Completed searches agree up to permutation. The interval scan and completed searches give exactly one cursor per checked assignment. | [Local search and component answers](../RELATIONS.md#reusing-complete-component-answers) |
| [No.Separator.certifyOrder_iff, certifyOrder_unique and Exact.firstSplit](ComponentRows.lean) | Every surviving cursor needs a distinct, defined candidate rank. Any strictly ranked permutation agrees with the ordered concatenation of exact child tables, including empty children. The rank must reflect the solver’s branch order. | [Split::rank](../src/solver.rs) and [Piece::certify](../src/scalar/separator.rs) |
| [No.Separator.traversal_first and Exact.filtered_order](ComponentTraversal.lean) | The Lean interval traversal skips holes and follows singleton choices to its first split. Distinct ranks on that wire determine the complete order of the filtered cursors. | [Component reuse](../RELATIONS.md#reusing-complete-component-answers) |
| [No.Separator.group_ranks, ReplayOrder.same and Exact.filtered_replay](ComponentTraversal.lean) | Sorting each block by the traversal's next choice and resolving ties recursively or by fresh local search recovers the entire ordered list of witnesses after a supported pin edit. | [Refining tied blocks](../RELATIONS.md#refining-tied-blocks) |
| [No.Separator.Column.selected, Step.result and Exact.recovered](ComponentTraversal.lean) | Backward selection retains a subsequence of the original definitions. Reading its required addresses and replaying the selected gates recovers the exact witness value, with subtraction checked by reversed addition. | [Recovering a computed split](../RELATIONS.md#recovering-a-computed-split) |
| [No.Separator.Narrower.recovered_guard](ComponentTraversal.lean) | A supported pin edit preserves the selected arithmetic gates before any changed guard is checked. Reading the entry's own separator, current pins and required stored operands therefore gives exactly the same screening decision. | [Filtering completed tables](../RELATIONS.md#filtering-completed-tables) |
| [No.Separator.ComparisonWindow.Test.window_iff, Avoids.link, Test.both and Test.single](ComparisonWindow.lean) | Equalities can change at two points. Order comparisons can change on a half-open interval. Excluding these values through signed views and testing jointly moved pins supplies the local obligations for [Narrower.checked](ComponentRows.lean). | [When a comparison keeps its truth](../RELATIONS.md#when-a-comparison-keeps-its-truth) |
| [No.Separator.Column.layout_original, restrict_iff and Exact.tighten_fix](ComponentRows.lean) | Removing newly pinned columns in descending order tests their original addresses. After tightening old bounds, this retains exactly the matching witnesses, including a successful empty tuple. | [Adding pins](../RELATIONS.md#cost-of-adding-pins) |
| [No.Separator.FlatRows.fix_ok and complete_iff](FlatRows.lean) | Overlapping prefix copies and tail writes retain exactly the matching rows at the calculated setup cost. | [Pin compaction](../src/scalar/guard.rs) |
| [No.WordPool.Rows.compact, columns and empty_columns](WordRows.lean) | Decoding retains each survivor at its original position in the filtered order, including zero-width records. | [Stored choices](../src/scalar/separator.rs) |
| [No.WordPool.Retention.threshold, insufficient and missed](RowRetention.lean) | Pin additions preserve the exact local debit on failure. A discarded table cannot supply a partial result. | [Case budgets](../src/scalar/separator.rs) |
| [No.Separator.Slice.backward, reset and admitted](ProjectionSlice.lean) | Slicing keeps original visits and records their private inputs exactly, including cycle reads. | [Projection reasons](../src/scalar/projection.rs) |
| [No.Separator.Slice.pin_identity, Checked.excluded, irrelevant and exclusive](ProjectionReuse.lean) | A checked reason excludes only under its own live assumptions. The work count excludes exactly those supplied IDs read at least once across components. | [Reusing projections](../RELATIONS.md#reusing-projections-across-cases) |
| [No.WordPool.Split.accepts and covers_iff](WordSplit.lean) | Exact partition acceptance includes host width limits and arbitrary live origins. | [Private intervals](../src/scalar/projection.rs) |
| [No.Separator.ProjectionUnion.runs_eq_unite and retain_ok](ProjectionUnion.lean) | Tie order preserves merged runs. Filtering sorted candidates preserves order and multiplicity. | [Ordering and selection](../src/scalar/projection.rs) |
| [No.MaskFold.bounded, spec and monotone](MaskFold.lean) | Folding to smaller powers of two bounds the number of active pairs and preserves all products. Narrowing the inputs can only remove output bits. | [Arithmetic rejection](../RELATIONS.md#rejecting-impossible-arithmetic-branches) |
| [No.Separator.ProjectionImage.transfer_iff and Conditional.transfer](ProjectionImage.lean) | Forward transfer meets the current target with both ordered interval images and the residue test. A dense product can admit additional congruent residues. | [Forward projection](../src/scalar/projection.rs) |
| [No.RootResidues.seeded_fact, linked_fact, scaled_fact, directed_fact and survives](RootResidues.lean) | Product masks transported to a shared output root preserve every original assignment in any order. | [Reordered and interleaved products](../tests/residues.py) |
| [No.RootResidues.image_iff and selected_fact](RootResidues.lean) | The wrapping image contains exactly the directed trials and retains the product of the original signed ports. | [Full product masks](../tests/bench/residues.rs) |
| [No.Separator.UnitEdge.Linked.survives and bounded](UnitEdge.lean) | The signed view between two inputs sharing a root preserves every legal residue in at most 64 pairs. | [Affine aliases and independent masks](../tests/residues.py) |
| [No.Separator.ProjectionImage.diagonalTransfer_iff and Conditional.diagonalTransfer](ProjectionImage.lean) | Two reads of one wire use the exact diagonal residue image, preserving every legal result in the current target. | [Repeated inputs](../src/scalar.rs) |
| [No.Separator.Forms.Builder.first_use, posted_first and preserves](ResidualBuilder.lean) | Successful graph construction gives each result a distinct destination and its writer as the first incident factor. With covering bounds, the residual check keeps every original witness. | [Scoped calls and pre-bound destinations](../src/scalar.rs) |
| [No.Separator.Forms.ordered_of_first_use and expand_ok](ResidualExpansion.lean) | Given fresh producers and exact signed labels, the two compacted rows hold for every original witness. Each active writer earns credit at most once. | [Row expansion](../src/scalar/forms.rs) |
| [No.Separator.Forms.Projection.disjoint_ok and No.Separator.Forms.capped_work](ResidualComparison.lean) | An interval or divisibility contradiction excludes both equations holding together. Expansion, coordinate reads and comparison share a single component allowance. | [Shared affine forms](../src/scalar/forms.rs) |
| [No.Separator.Forms.Cases.batch_ok, step_ok and replay_ok](ResidualCases.lean) | Combining coefficients preserves the original coordinates. Checking fresh pins shares the remaining comparison allowance across calls. | [Residual pin tests](../src/scalar/separator.rs) |
| [No.Separator.Forms.Quotient.certified and preserves](ResidualWalk.lean) | With covering input bounds and ordered producers, the signed walk and row check preserve every original witness. | [Signed coordinates](../src/scalar/quotient.rs) |
| [No.Separator.UnitEdge.link_iff, through_comp, pivot_iff and Conditional.link](UnitEdge.lean) | Unit edges transfer both covers exactly across the original ports. A shared port retains only supported fixed points. | [Projection steps](../src/scalar/projection.rs) |
| [No.Separator.ProjectionMeet.intersect_iff and Summary.restrictRuns_iff](ProjectionMeet.lean) | The two-cursor meet and subsequent reduction preserve exactly the common values. | [Projection runs](../src/scalar/projection.rs) |
| [No.Separator.Slice.visited_all and published](PrivateSplit.lean) | Private intervals yield one checked conclusion only after validating coverage, replaying every branch and paying the scan cost. | [Projection replay](../src/scalar/projection.rs) |
| [No.Separator.Exact.fixed_columns](ComponentRows.lean) and [Exact.replay](ComponentTraversal.lean) | The compact layout preserves all unpinned choices. A certified permutation of the surviving cursors then reproduces a completed fresh traversal in order. | [Component reuse](../RELATIONS.md#filtering-completed-tables) |
| [No.Separator.Producer.layout, Live.poll and replay_ok](ProducerQueue.lean) | A successful producer schedule checks the defining gates and derives the storage layout. An incident scan preserves the pending wake invariant. Every successful full assignment can be reconstructed in any valid dependency order. | [Scalar reconstruction](../src/scalar.rs) |
| [No.Separator.Stored.Represents.restore, filter and traversal_records](StoredColumns.lean) | Restoring a guard pin retains the original stored columns. Tightening preserves the surviving private tuples. Completed component traversals give exactly one cursor per checked full record in physical slot order. | [Original wire oracle](../src/scalar/columns.rs) |
| [No.Separator.ComponentReplay.schedule_eq, replay_iff and verified](ComponentReplay.lean) | A compiled partition checks the original public record and keeps every source occurrence and local value. | [Live component rows](../tests/bench/components.rs) |
| [No.Separator.Incidence.owner_iff, permits_iff and records](Incidence.lean) | The checked natural factor graph determines the connected components, literal and separator guards, producer directions and stored choice IDs. Completed searches reconstruct each checked record once. | [Partition and guard tests](../src/scalar/columns.rs) |
| [No.Separator.FixedPorts.same_bucket, replay and original](FixedPorts.lean) | Holding the same wire IDs fixed preserves each factor’s bucket. Only current pin values can justify projections and guard tests. The original record includes each supplied wire once. | [Changing and dropping shared inputs](../src/scalar/columns.rs) |
| [No.Separator.FixedPorts.accounted and reuse](ScopedProjection.lean) | Shared ports are literals only for grouping. Replay reads their original wire IDs. A repeated ID counts once across proof slices, even when other IDs carry the same integer. | [Warm and cold pin checks](../tests/separator.py) |
| [No.Separator.Wake.run_iff, all_reads and records](IncidentWake.lean) | The incident scans produce a schedule exactly when one exists. Every original factor receives a notification with all ports ready. Replaying the resulting order keeps the same checked records. | [Out-of-order notifications](../src/scalar/columns.rs) |
| [No.DynamicReplay.Domain.project_eq, indexed_eq, filter_batch and backdate](DynamicReplay.lean) | Clipping signed endpoints and clearing each hole yields the exact packed membership mask. With explicit bounds inside 1 through 64, filtering a shared batch preserves membership for every integer. Equal masks justify keeping the change stamp. | [Domain projection](../src/integer_domain.rs) and [cell stamps](../src/db.rs) |
| [No.DynamicReplay.Tally.probe_eq](DynamicReplay.lean) | The two bit masks give the same read prefix and action as counting supported values, for every word width that covers the group. | [Hidden singles](../src/db.rs) |
| [No.DynamicReplay.Distinct.Complete.hall, Complete.no_shortage and injection_safe](DistinctSupport.lean) | A deficient subset precludes a complete assignment. The checked cut and saturated support preserve every legal wire value for any search proposal. | [Finite-domain matching](../src/solver/matching.rs) |
| [No.DynamicReplay.Capacity.holds_iff, one and preserve](Capacity.lean) | Each occurrence consumes one place. Tight cuts preserve every legal assignment across repeated wires and pinned values. | [Per-value capacity](../src/solver/capacity.rs) |
| [No.DynamicReplay.Capacity.Table.preserve, published and invariant](CapacityTable.lean) | Capacity cuts on a reordered subset retain legal assignments and publish only the corresponding original exclusions. | [Bounded occurrence blocks](../src/solver/coordinates.rs) |
| [No.DynamicReplay.Cover.project_iff, replay_ok, reject and combine](PermutationCover.lean) | A solution projects to a cover of the numbered columns. A cover assigns the original wires and preserves independent residuals. | [Permutation incidence and search](../tests/bench/cover.rs) |
| [No.DynamicReplay.Cover.Projection.project_iff, replay_ok and reject](ResourceCover.lean) | Required columns assign wires and fill permutations. Optional columns prevent two resource members from using the same date. | [Mask, pin and overlap cases](PermutationCoverCases.lean) |
| [No.DynamicReplay.Cover.Search.branch, unfinished and refuted](CoverTrace.lean) | Every completion retains a pending branch. A checked traversal that closes all siblings proves absence of a cover. | [Column, row and restoration events](../tests/bench/cover.rs) |
| [No.DynamicReplay.Cache.step_ok and run_eq](DynamicReplay.lean) | With a shared cell bank, each ordered support query agrees with a cold scan across arbitrary edits. Equal results can retain their change revision with fresh dependencies. | [Permutation support](../RELATIONS.md#reusing-deterministic-work) |
| [No.incremental](Replay.lean) | Reuse of previously checked gates is valid if every read, including the recorded output, agrees and all other gates are checked. | [Revision checking](../proof/src/record.rs) |
| [No.TapeRevision.Index.read_build](RevisionIndex.lean), [Valid.overlay](RevisionWords.lean) and [warm](RevisionWarm.lean) | Distinct in-range edits on fewer than 65,535 wires give valid sparse addresses. Spelling-only edits preserve the limb reader. Successful warm publication preserves the prior slot order, even when replacements arrive in another order. | [Revision arena](../proof/src/tape/revisions.rs) |
| [No.TapeRevision.prefix_reads, recheck_iff, body_iff and commit_eq](RevisionExact.lean) | Later compact definitions leave earlier gate reads unchanged. For complete bounded words and an accepted prior, reuse gives the fresh acceptance decision. The byte stream includes unused wires. Rejection preserves the prior assignment. | [Mixed edit histories](../proof/tests/revisions.rs) |
| [No.TapeRevision.borrowed](RevisionTape.lean) | The borrowed declaration reader and the packed tape inputs agree on all retained addresses. They give identical forward columns, physical reverse results and weight-length failures in both layouts. | [Successive assignments](../PROOFS.md#proving-successive-assignments) |
| [No.TapeRevision.Retained.narrow](RevisionPrefix.lean) and [Pressure.read_banks, temporary and maximum](RevisionPressure.lean) | Private 16-bit digits preserve change decisions and reads from both banks. The peak counts the old bank separately from initialized proposal and sweep vectors. | [Revision arena](../proof/src/tape/revision_tests.rs) |
| [No.TapeRevision.Pressure.changes_payload and stream_balance](RevisionPressure.lean) | Spelling bytes acquired, released and reused at publication account for the change in owned text over an entire revision stream. | [Mixed edit histories](RevisionArenaCases.lean) |
| [No.TapeRevision.Prepared.atomic and bridge](RevisionArena.lean) | Original reads agree with both sweeps and declaration bytes. Warm slots survive publication, and rejection preserves slots, words and spellings. | [Mixed edit histories](RevisionArenaCases.lean) |
| [No.independent](Replay.lean) | For one immutable assignment, checking two gate lists separately is equivalent to checking their concatenation. | [Parallel scheduler](../proof/src/record.rs) |
| [No.glue](Replay.lean) | A cover by valid tiles yields a global assignment if all observations of each wire agree with its owner. | [Public boundaries](../proof/src/comparison/natural/tiles.rs) |
| [No.project](Replay.lean) | Exact gate satisfaction implies projected satisfaction under operations preserving addition and multiplication. Order and disequality remain exact. | [Runtime field](../proof/src/field.rs) |
| [No.agrees_on_trace](Mask.lean) | A vanishing-polynomial mask preserves every point where the vanishing factor is zero. | Alternative masking design |
| [No.PaddingMask.Schedule.observe_lift and constraints](PaddingMask.lean) | Interpolating a correction that vanishes on active and alignment rows gives a right inverse at fixed outside points. Reserved rows keep both selectors zero. | [Padding diagnostic](../proof/src/field/padding.rs) |
| [No.PaddingMask.Schedule.simulator, uniform and growth](PaddingMask.lean) | With enough reserved rows, translating independent mask choices preserves the ordered five-column observations. A full domain must grow for a nonempty observation list. | [Observation model](../RESEARCH.md#6-state-a-separate-hiding-theorem) |
| [No.PaddingMask.Schedule.coupled, inverse and adaptive_uniform](AdaptiveMask.lean) | An observer may choose later points from earlier replies. Equal transcript counts hold when the distinct points on each branch fit in the reserve. | [Adaptive observations](../RESEARCH.md#6-state-a-separate-hiding-theorem) |
| [No.MaskedAD.reply and dots](MaskedAD.lean) | The three requests in physical byte order include the reserve terms before batching. | [Residual requests](RetainedOpening.lean) and [public layout](SupportBytes.lean) |
| [No.MaskedCheck.full, retained and prior](MaskedCheck.lean) | Frequent joint checks give a common interpretation of the masked replies in the selected field. | [Byte constraints](CompactBytes.lean) and [suffix interpretation](MaskedSuffix.lean) |
| [No.Rows.direct_full, direct_retained and replies](OpeningRows.lean) | The public partition determines both the trace and the three word sums for full and retained records. | [Retained byte requests](RetainedOpening.lean) |
| [No.MaskedWire.bridge and uniform](MaskedWire.lean) | The three masked byte replies give the five masked residual columns. A bounded adaptive observer sees the same joint counts with the public simulator. | [Tape queries](OpeningRows.lean) and [adaptive simulation](AdaptiveMask.lean) |
| [No.MaskedMix.honest, extracted, constraints and exceptional](MaskedMix.lean) | Using a fixed mask as the base and weighting the quotient first preserves the degree bound and trace extraction. The ideal weight budget covers sixteen draws. | Prospective [batching](Batch.lean) and [sampled path checks](Combined.lean) |
| [No.MaskedView.uniform and paired](MaskedView.lean) | Joint simulation of the full mixed vector, adaptive rows, masked tape replies and requested mask values at fixed public challenges. | Prospective [masked batch](MaskedMix.lean) |
| [No.MaskSampler.exact_space, certified and uniform](MaskSampler.lean) | Sampling 2n independent field coefficients gives every allowed mask vector exactly once across all coefficient strings. The in-place FFT agrees with direct evaluation. | [Joint simulation](MaskedView.lean) |
| [No.LateMask.realization, factor and selected](LateMask.lean) | For a single honest commitment, bound the statistical error of reducing prior 512-bit coins in the selected field. | [Native selector](NativeProjection.lean) |
| [No.FrameView.ideal_order, transmitted_eq and selected](FrameView.lean) | Transfer the single-field event bound from one honest preselection frame to the joint masked FRI and sumcheck observation. | [Byte matrix](PublicMatrix.lean) and [encoded view](JointOpening.lean) |
| [No.mask_translation](Mask.lean) | If a fixed linear observation map on masks is onto and all observed vanishing factors are nonzero, a bijection of mask choices makes any two data vectors agree on those observations. | Conditional hiding lemma |
| [No.Composition.honest_mix, extract and trace_degree](Composition.lean) | Degree below n implies both terms fit below 2n. Two successful weights isolate their varying summand. Fitting both the plain and shifted column on enough nonzero points implies degree below n. | [Row composition](../proof/src/field/composition.rs) |
| [No.Wiring.layout_agrees, transpose and pull_opening](Wiring.lean) | Scattering the Lagrange weights to shared wires and evaluating the resulting linear form gives the same opening as gathering the column and interpolating. | [Verifier wiring](../proof/src/field/deep.rs) |
| [No.AffineTape.reconstruction, forward_trace and tape_opening](AffineTape.lean) | Ordered affine definitions uniquely reconstruct omitted wires under the original bounds and residual checks. Forward replay in the field gives the original rows. Pulling the opening back to retained wires preserves its value. | [Prover tape](../proof/src/tape.rs) |
| [No.Boundary.partition, affine_sublist and products](BoundaryPlan.lean) | Affine definitions form an ordered sublist of integer definitions by gate. Every private product remains in the residual trace, including repeated occurrences. | [Tape selection](../proof/src/tape.rs) |
| [No.Boundary.tape_fill](BoundaryPlan.lean) and [No.ExactSweep.affine_opening](ExactSweep.lean) | Appending the recovered products to the supplied words gives the original affine inputs and preserves the residual column opening. | [Tape inputs](../proof/src/tape/boundary.rs) |
| [No.Residual.active_order, check_iff and table_iff](Residual.lean) | After exact replay of the omitted equations, validity of the residual table and exact side checks characterize the full modular check on linked wires. | [Trace selection](../proof/src/tape.rs) |
| [No.Residual.frequent_evidence](Residual.lean) | The sampled-trace hypotheses on the reduced domain and exact omitted equations give the original LF link for a certified, prepared comparison plan. | [Opening verifier](../proof/src/opening.rs) |
| [No.Boundary.reconstructed, roundtrip and unique_payload](BoundaryText.lean) | Packing and replaying the boundary of a checked record recovers its full assignment. Only one retained vector reconstructs that assignment. | [Boundary replay](../proof/src/tape.rs) |
| [No.Compare.text_evidence](ArithmeticText.lean) | For either opening, the reconstructed ring record yields verified explicit evidence and the original source claim. | [Cross-checks](../tests/judgment.py) |
| [No.LiveTape.released, transpose and live_opening](LiveTape.lean) | With valid actions and releases, the interleaved reverse sweep clears all weights and computes the same opening as interpolation on the original rows. | [Tape opening](../proof/src/opening.rs) |
| [No.Streaming.reverse_lagrange and streamed_opening](Streaming.lean) | For distinct roots of unity and an outside point, prefix and suffix products supply the Lagrange weights in reverse order. Zero padding enters the suffix while the tape consumes only active rows. | [Weight generation](../proof/src/field/deep.rs) |
| [No.FusedSweep.value and total_eq](FusedSweep.lean) | Changed products use an affine correction at the old and new endpoints. A single reverse pass gives the weighted current column in either layout. Unchanged outputs stay at the boundary, and aliased operands accumulate both contributions. | [Sparse product updates](../PROOFS.md#producing-a-proof-from-two-checked-records) |
| [No.DeltaSweep.transport and streamed_opening](DeltaSweep.lean) | For two checked records, the previous opening plus the live change gives the current residual interpolant in every column. Both use the same field, roots and outside point. | [Two-endpoint proof producer](../PROOFS.md#producing-a-proof-from-two-checked-records) |
| [No.RecordLimbs.exact, order_eq and gate_eq](RecordLimbs.lean) | Delayed carry in 64-bit cells and high-digit-first comparisons implement all six exact gates for every decoded width and checked scratch schedule. | [Integer reconstruction](../proof/src/tape/slot_tests.rs) |
| [No.RecordLimbs.Scratch.capacity, read_copy and run_eq](RecordLimbs.lean) | Every checked scratch slice fits the allocated buffer. A copy changes just one word. Flat replay returns exactly the digits of the reference outputs. | [Decoded dimensions](PlanLayout.lean) and [Rust scratch](../proof/src/tape/boundary.rs) |
| [No.RecordLimbs.Inputs.ordered, bounds, from_full and No.RecordLimbs.replay_iff](RecordInputs.lean) | Literal, supplied and cut offsets form distinct consecutive ranges within their buffers. Both packed layouts recover the full record on every retained wire. | [Rust input addresses](../proof/src/tape.rs) and [offset comparison](SlotCases.lean) |
| [No.RecordLimbs.Inputs.valid_iff, flat_unique and pending_iff](RecordInputs.lean) | At every positive stride, a checked raw buffer determines exactly one vector of supplied words and the same table as packing those words. | [Pending boundary](../proof/src/tape/boundary.rs) |
| [No.ExactSweep.scheduled_inputs](PlanSchedule.lean) and [No.ExactAllocation.checked, peak and minimum](ExactAllocation.lean) | The allocator generates safe minimum-size scratch for every decoded plan at the fixed gate and publication orders. | [Rust allocation](../proof/src/tape/boundary.rs) and [slot comparison](SlotCases.lean) |
| [No.ExactCursor.publication, cursor_le and zero_slots](ExactCursor.lean) | Gate order and declaration order give the same cursor at every publication, including the initial durable prefix. | [Rust visitor](../proof/src/tape/boundary.rs) and [cursor comparison](SlotCases.lean) |
| [No.DecimalDigits.carry](DecimalDigits.lean) and [No.RecordLimbs.Decimal.block_eq and scan_eq](DecimalBlocks.lean) | Every full and partial block gives the reference decimal result, including fixed-width overflow. | [Digit parser](../proof/src/record.rs) and [byte checks](../proof/src/tape/slot_tests.rs) |
| [No.RecordLimbs.compactBytes_iff, framed_payload_iff and framed_spelling](RecordBytes.lean) | Compact files require canonical decimal words and exact separators. Replaying them gives the full record's little-endian bytes. | [Rust byte stream](../proof/src/tape/slot_tests.rs) and [Lean comparison](SlotCases.lean) |
| [No.Boundary.emitted](BoundaryWriter.lean) and [No.Ascii.roundtrip](Ascii.lean) | Printing any checked assignment produces a compact UTF-8 file whose exact replay recovers every declaration. | [Rust emission](../proof/src/tape.rs) and [opening comparison](SignedOpeningCases.lean) |
| [No.ExactSweep.gate_order and monitor_eq](ExactSweep.lean) | Observing each checked gate and each declaration in one pass agrees with separate folds over the fully checked assignment, including rejection. | [Checked rows](../proof/src/tape/boundary.rs) |
| [No.WireOpening.bytes_dot, replies and disclosed](WireOpening.lean) | Three linear forms on the exact preimage bytes plus public offsets and selectors give the five ordered residual openings. A disclosed compact replay agrees. | [Byte requests](../BACKEND.md#three-requests-on-the-integer-opening) |
| [No.WireSumcheck.complete, sound and native](WireSumcheck.lean) | A degree-two sumcheck reduces the three byte replies to one authenticated evaluation, with conditional error at most (1 + 2d)/q. Correct replies give the native residual comparison. | [Byte requests](WireOpening.lean) and [residual comparison](NativeProjection.lean) |
| [No.PublicMatrix.unique, compatibility, complete and sound](PublicMatrix.lean) | A single framed byte matrix fixed before field selection supplies the combined terminal through one authenticated evaluation. | [Byte folding](WireMatrix.lean) and [masked opening](PublicOpening.lean) |
| [No.WireMatrix.address, compatibility and sound](WireMatrix.lean) | A fixed prefix of at most six coordinates converts a single authenticated payload matrix evaluation into the required word evaluation in the selected field. | [Word sumcheck](WireSumcheck.lean) and [column identity](Link.lean) |
| [No.InterleavedView.uniform, sound and zero_challenge](InterleavedView.lean) | For a fixed nonzero lane challenge, the honest round functions and combined terminal evaluation admit simulation given the public total and weights. Verification separately assumes prior binding. | [Sumcheck](WireSumcheck.lean) |
| [No.PublicOpening.combined, verified, complete, sound and joint](PublicOpening.lean) | One sumcheck covers both word and reserve contributions. Its public verification predicate assumes authentication of one combined terminal value. | [Masked replies](MaskedWire.lean) and [interleaved sumcheck](InterleavedView.lean) |
| [No.PublicCheck.verify_iff, honest, required and sound](PublicCheck.lean) | The public field checker consumes one coefficient pair per round and requires accepted evidence for the combined terminal value. | [Conditional verifier](PublicOpening.lean) |
| [No.MatrixCheck.verify_iff, required, complete and sound](MatrixCheck.lean) | Derive the unique matrix evaluation from the terminal scalar and check one token on the extended path. | [Byte matrix](PublicMatrix.lean) and [public packet](PublicCheck.lean) |
| [No.GoldOpening.shape, canonical and reply](GoldOpening.lean) | A fixed payload and three reserve columns supply exactly the masked byte requests. | [Masked arithmetic](MaskedAD.lean) |
| [No.GoldSound.honest, accepted and authenticated](GoldSound.lean) | Above the projection cap, agreement and masked trace frequency force the source assignment and scratch. | [Early equations](EarlyTrace.lean) and [masked constraints](MaskedSound.lean) |
| [No.MaskedSound.claims, active and accepted_one](MaskedSound.lean) | Frequent masked openings and heavy masked batches on one compact message enforce the original assignment and scratch above the public projection cap. | [Matrix check](MatrixCheck.lean), [masked batch](MaskedMix.lean) and [projection bound](RetainedBound.lean) |
| [No.WireSplit.splitKnown, restored, reply_iff and check](WireSplit.lean) | Specialize the three requests at known wire coordinates and restore the same masked reply. | [Reverse tape](WireOpening.lean) and [public packet](PublicCheck.lean) |
| [No.PublicClosure.split, fixed_iff, independent and response](PublicClosure.lean) | Reuse public products bound to the same record and retain every private constraint and required word. | [Disclosure consumer](../proof/src/tape/disclosure.rs) |
| [No.JointOpening.uniform, coefficients and encoded](JointOpening.lean) | Joint simulation of the masked FRI observations and one complete sumcheck path sharing the same reserve cells. | [Masked view](MaskedView.lean) and [public opening](PublicOpening.lean) |
| [No.WireStream.basis, coefficients and provenance](WireStream.lean) | A checked physical reverse pass emits the exact affine offsets and private coefficients. Every active private input retires once by logical address, including aliased inputs and product cuts. | [Word coefficient comparison](../proof/src/field/wire_tests.rs) |
| [No.WireStream.displacement and bytes](WireStream.lean) | The original declaration index locates the little-endian block. Evaluating only emitted blocks gives the dense reply on a disclosed record. | [Bridge](WireCases.lean) and [construction cost](../proof/bench/coefficients.rs) |
| [No.WireReads.partition, byte_count and block_bytes](WireReads.lean) | A single duplicate-free list of byte ranges covers used supplied inputs and all reconstructed nonlinear cuts. Each block is the original little-endian word. | [Read counts](../BACKEND.md#what-the-compact-verifier-reads) |
| [No.WireReads.disclosed](WireReads.lean) | After exact replay and a matching pin, agreement on the requested blocks gives the same five values as the pinned forward traversal. The full declaration hash and the field projection log remain separate obligations. | [Compact verifier](../proof/src/opening/fresh.rs) and [disclosed comparison](WireCases.lean) |
| [No.WireBlocks.placement, agrees and prepared](WireBlocks.lean) | One checked residual record supplies every requested byte and the same five values as the resident forward verifier for each admissible query. | [Reverse verifier](../proof/src/opening/replies.rs) and [packed block check](WireCases.lean) |
| [No.WireOpening.linked, accepted and signed](WireOpening.lean) | For one prior bounded record, correct byte answers and the nested sampling premises imply the existing linked-trace hypothesis and, at sufficiently many certified primes, integer acceptance. | [Open authentication obligations](../SOUNDNESS.md#linear-answers-on-the-fixed-bytes) |
| [No.ForwardSweep.projected, opens_iff and streamed_opening](ForwardSweep.lean) | A checked field coloring permits one projection per distinct active wire. A successful compact replay and matching pin yield the five interpolated openings. | [Streaming verifier](../proof/src/opening/fresh.rs) and [projection traces](../proof/src/tape/slot_tests.rs) |
| [No.PreparedProjection.address, bytes_fold, openings and residual](PreparedProjection.lean) | Resident row indices select the original byte blocks. Every later outside point gives all five interpolated columns. | [Prepared verifier](../proof/src/opening/prepared.rs) and [plan changes](../proof/tests/prepared.rs) |
| [No.ExactSweep.visit_prefix and visit_all](ExactSweep.lean) | After successful replay, skipping checks preserves slot ownership and returns the same words through any requested declaration. | [Checked boundary visits](../proof/src/tape/boundary.rs) |
| [No.Relabel.equivalent and transport](Relabel.lean) | A checked permutation of omitted destinations transports compact replay and preserves both row layouts at a common field projection. | [Renaming benchmark](../proof/bench/destinations.rs) |
| [No.DestinationOrder.minimum, least_permutation and replay](DestinationOrder.lean) | Definition order minimizes integer scratch over all destination permutations at fixed gate order. Inverse readback restores the original wire vector. | [Signed reconstruction](RelabelCases.lean) |
| [No.FreeList.transport](FreeList.lean) and [No.FieldAllocation.transport](FieldAllocation.lean) | Each renamed wire retains its first arithmetic use and physical field slot. The free list and peak agree. | [Renumbered plans](../proof/bench/destinations.rs) |
| [No.Relabel.forward, reverse_result and reverse_allocated](SweepRelabel.lean) | Under a common field and separate successful pins, forward logs and row folds correspond. Fused sweeps on accepted endpoints agree on the full reverse result. | [Projection logs](RelabelCases.lean) and [changed products](../proof/bench/destinations.rs) |
| [No.DestinationOrder.same_opening and source](DestinationOrder.lean) | A successfully decoded rewrite preserves acceptance of compact bytes and recovers the original signed answer after restoring the full record. | [Serialized plans](../proof/bench/destinations.rs) |
| [No.DestinationPeak.timely, attained and least](DestinationPeak.lean) | A gate witness meeting the exact peak proves minimality across all checked renamings with fixed gate order. | [Reproduction](../proof/bench/destinations.py) |
| [No.ExactSweep.resident](ExactSweep.lean) and [No.ExactPeak.minimum and replay](ExactPeak.lean) | Simultaneously needed reconstructed words bound exact scratch. A matching checked allocation is minimal and preserves both success and rejection. | [Integer allocator tests](../proof/src/tape/slot_tests.rs) |
| [No.ExactSweep.replay_iff, position and prepared](ExactSweep.lean) | Checked scratch reuse preserves exact integer acceptance and declaration order. Filtering the emitted vector and reserving zero and one gives the same ordered field rows. | [Compact integer replay](../proof/src/tape/boundary.rs) and [prepared projection](../proof/src/opening/prepared.rs) |
| [No.SlotSweep.refinement, fused_value and fused_eq](SlotSweep.lean) | A checked coloring yields cleared physical adjoints and the correct weighted column. The fused pass covers both layouts and agrees with the two-pass residual opening. | [Allocator comparison](../proof/src/tape/slot_tests.rs) and [Lean driver](SlotCases.lean) |
| [No.FreeList.allocated and lower](FreeList.lean) | Simultaneous arrivals precede retirement. The peak equals the largest closed overlap for either pass. | [Slot comparison](SlotCases.lean) |
| [No.FieldAllocation.arrivals, departures, checked and minimum](FieldAllocation.lean) | The first and last arithmetic reads give a minimum field coloring accepted by the reverse checker. | [Rust allocation](../proof/src/tape.rs) and [checks](../proof/src/tape/slot_tests.rs) |
| [No.SlotPeak.lower, check_of_fits, minimum and run](SlotPeak.lean) | The overlap certificate bounds storage for any assignment respecting these lifetimes. A matching checked coloring uses the smallest physical adjoint array and preserves the opening. | [Field allocator tests](../proof/src/tape/slot_tests.rs) |
| [No.Boundary.product_permutation and changed_count](ChangeCount.lean) | Compact product outputs and fresh product events agree up to permutation and count the same integer changes. | [Product suffix](../proof/src/tape/changes.rs) |
| [No.CurrentSweep.frame, captured and columns](CurrentSweep.lean) | Filling compact inputs at first use and computing affine results in physical slots gives the accepted live reads and the selected column in either layout. | [Current tape](../proof/src/tape.rs) and [live comparison](SlotCases.lean) |
| [No.Relabel.sparse](SparseRelabel.lean) | For a checked renaming of the same edit in a common field, the original correction stack suffices for the renamed reverse sweep. | [Pythagorean edit](../proof/bench/destinations.py) and [stale correction control](../proof/bench/destinations.rs) |
| [No.CorrectionRepair.admitted, greatest and reuse](CorrectionRepair.lean) | An ordered scan keeps the greatest usable subsequence and rejects malformed correction streams before releasing any result. | [Repair checks](../proof/bench/transport.rs) and [slot comparison](SlotCases.lean) |
| [No.CorrectionCheck.check_iff, keys, discard and reuse](CorrectionCheck.lean) | Matching gate IDs and valid current equations suffice to reuse any retained subset of corrections. | [Validation and regeneration](../PROOFS.md#checking-saved-product-corrections) |
| [No.SparseSweep.prefix_replay, cursor and checked](SparseSweep.lean) | Checked compact inputs yield the exact old affine prefix and a single log whose reverse consumption clears all adjoints and gives the weighted current column in either layout. | [Scratch and product comparison](../proof/src/tape/slot_tests.rs) |
| [No.ResidualSweep.streamed_opening](ResidualSweep.lean) | The reverse sweep propagates through omitted definitions without consuming row weights and evaluates the residual column interpolant. | [Live weights](../proof/src/tape.rs) |
| [No.AffineView.Window.ranked_iff](AffineProduct.lean) and [No.AffineView.Gaps.restore_iff](Gap.lean) | Signed product bounds select the exact ordered intervals of a shared representative. Removing open gaps preserves the original witness coordinates. | [Scalar answer enumeration](#enumerating-bounded-scalar-answers) |
| [No.AffineView.Domain.transport, observe and reconstruct](AffineView.lean) | Signed translations and reflections preserve the original assignments under domain transport and reconstruction. Relocated observations use the inverse view. | [Affine search](../src/affine.rs) |
| [No.AffineView.Comparison.compare_twice, all_roots and ordered](AffineComparison.lean) | Once two original ports share a representative, equal slopes reduce to an offset test. Opposite slopes give an exact integer restriction on the doubled root. Projecting back filters the original labels in order, preserving multiplicity. | [Comparisons on a shared root](../RELATIONS.md#comparisons-on-a-shared-root) |
| [No.AffineView.Comparison.all_pairs, directions and conflict](AffineComparison.lean) | Canonical ordering and reflection convert each comparison into an exact bound or exclusion on a signed root pair. A conflict requires both bound directions and rules out every original assignment. | [Opposite bounds on a signed gap](../RELATIONS.md#opposite-bounds-on-a-signed-gap) |
| [No.AffineView.Pair.project_iff, both, original and parity](AffinePair.lean) | Projecting the shared intervals for a sum and a difference eliminates one integer root exactly. With exclusions, the residual tests on the other root preserve all and only the original assignments. | [Joint sum and difference bounds](../RELATIONS.md#joint-sum-and-difference-bounds) |
| [No.AffineView.Pair.single](AffinePair.lean) | With one signed gap, a lower or upper endpoint transfers only through the corresponding explicit bound of the other root, accounting for reflection. | [A bound from one comparison](../RELATIONS.md#a-bound-from-one-comparison) |
| [No.AffineView.Comparison.linked_iff and Pair.holes_iff](AffineHoles.lean) | Singleton gaps become signed equalities in a second forest whose lifted assignment recovers every original root. Wider bands discard a candidate exactly when the entire induced peer interval lies in its explicit exclusions. | [Tight comparisons and exclusions](../RELATIONS.md#tight-comparisons-and-exclusions) |
| [No.ScaledObservation.read_inverse, restrict_iff, recover_step and project_iff](ScaledObservation.lean) | Exact divisibility restricts the shared seed progression. The resulting integer coordinates retain a common parameter. | [Scaled observations](../src/affine/scales.rs) |
| [No.ScaledObservation.follow_iff, collision and recover_iff](ScaledObservation.lean) | Signed scaled edges transport integral observations, including exact divisor checks and parallel-constraint rejection. | [Affine search](../src/affine/scales.rs) |
| [Projection.Ready.equal and reconstruct](AffineProjection.lean) | Skipping unconstrained wires retains every root, every explicit exclusion and each original witness through fixed cycles. | [Root domains](../src/affine.rs) |
| [Projection.correspondence](AffineListeners.lean) | Listeners registered before a sequence of signed links agree with eager reads from the final dense projection. | [Listener tests](../src/affine/observers.rs) |
| [No.Opening.agreement, opening and bad_points](Opening.lean) | Barycentric evaluation agrees with the degree-bounded interpolant. An exact divided-difference test fixes its claimed value. A wrong fixed column passes at fewer than n distinct outside points. | [Full-record opening](../proof/src/field/deep.rs) |
| [No.Fri.complete](Fri.lean) | For every list of r challenges, a polynomial of degree below 2^r folds to a constant. | [Radix-two folds](../proof/src/field/fri.rs) |
| [No.Fri.unique_close_challenge](Fri.lean) | If a vector differs from every degree ≤ 2n+1 polynomial on more than 2r opposite pairs, at most one challenge yields agreement with a degree ≤ n polynomial outside r pairs. | [FRI statement](../PROOFS.md#standalone-fri-openings) |
| [No.Sampling.draw_count, child_bound and missed](Sampling.lean) | The exact number of accepted draw sequences is the number of accepted starting positions to the power of the draw count. An incorrect layer has a failing path unless a round drew its exceptional challenge. | [Query sampling](../proof/src/field/fri.rs) |
| [No.Agreement.fold_gap](Agreement.lean) | When d+3r is below the number of pairs, at most r+1 challenges bring a far word within r errors of folded degree d. | [Correlated agreement](../SOUNDNESS.md#many-round-bound-for-inputs-far-from-the-code) |
| [No.Proximity.path_agreement, lucky_count and draws512](Proximity.lean) | Excluding the bounded exceptional challenges, a far rate-one-half word passes at most a 2⁻¹³⁴ fraction of 512-draw sequences under the coset layout assumptions. | [Sampled verifier](../proof/src/field/fri.rs) |
| [No.Batch.joint_gap and recover](Batch.lean) | Each nonexceptional mixture can be undone without enlarging the shared error set. | [Trace mixture](../proof/src/field/composition.rs) |
| [No.Combined.query_bound](Combined.lean) | Without joint agreement, at most a 2⁻¹³⁴ fraction of query sequences pass under the regularity assumptions. | [Sampled paths](../proof/src/field/fri.rs) |
| [No.Extraction.stable and outside_count](Extraction.lean) | Each outside challenge recovers the same nearby trace. A wrong prescribed trace allows fewer than n successful outside points. | [Outside checks](../proof/src/field/deep.rs) |
| [No.SampledTrace.rejected, invalid and triangle](SampledTrace.lean) | Nested cardinality bounds for a decoded record, resolved program and specific puzzle. | [Counting argument](../SOUNDNESS.md#composing-the-counts) |
| [No.FreshDraw.candidates and Account.mixed](FreshDraw.lean) | Conditional finite bounds for adaptive candidate queries and compositions of local charges on surviving tapes. | [Ideal sampling assumptions](../SOUNDNESS.md#composing-the-counts) |
| [No.SingleRun.sound and uniform](SingleRun.lean) | False acceptance bound for one full-layout oracle interaction, including candidate exhaustion, outside openings, mixing, folds and path checks. | [Ideal verifier](../SOUNDNESS.md#one-full-layout-oracle-interaction) |
| [No.CheckedPaths.check_iff, queries and dominated](CheckedPaths.lean) | The batched arithmetic verdict matches every original path. Masking ideal words preserves the ordered draw law. | [Layer checks](../proof/src/field/fri.rs) |
| [No.HonestFri.composition, roundtrip and complete](HonestFri.lean) | Valid trace polynomials yield a low-degree composition. The byte verifier accepts the encoded transcript for every draw sequence. | [FRI prover](../proof/src/field/fri.rs) |
| [No.ScaledComplete.payload, honest and complete](ScaledComplete.lean) | All 25 columns fit degree `2n − 1` on the extension domain. For every list of 25 weights and every fold sequence of the required length, an honest transcript passes every paired path. Subtracting the three reserve contributions gives the claims from the scalar byte requests. | [Scaled batch](ScaledMix.lean) and [scalar openings](ScalarOpening.lean) |
| [No.BatchBytes.honest, parsed_lookup and observed](BatchBytes.lean) | Decoding an honest batch preserves the suffix. Local binding authenticates the parsed maps used by the arithmetic checks. | [Proof reader](../proof/src/field/fri.rs) and [batch format](../proof/src/field/merkle.rs) |
| [No.NativeFri.sources, domain and observed](NativeFri.lean) | Derive the FRI transcript and query indices from the statement, integer root and proof, then authenticate the opened maps. | [FRI verifier](../proof/src/field/fri.rs) |
| [No.CausalFri.prepare, replay and complete](CausalFri.lean) | One honest strategy commits each layer before drawing its challenge. Successful native sampling yields accepted proof bytes. | [Transcript order](../proof/src/field/fri.rs) |
| [No.LinkedComplete.trace and complete](LinkedComplete.lean) | A satisfying integer record supplies a valid polynomial trace and all five matching claims. The linked verifier accepts its honest proof under the sampling and format premises. | [Linked verification](NativeProjection.lean) |
| [No.FriSize.write_limit and layout](FriSize.lean) | All honest unmasked native proofs with 512 draws fit the byte cap. The plan decoder also bounds both padded trace layouts. | [Proof file limit](../proof/lean/CheckProjection.lean) |
| [No.NativeHeader.parse_render, shift_exists and complete](NativeHeader.lean) | The linked completeness proof constructs a parseable statement and obtains a valid shift from the native search. | [Statement parser](NativeFri.lean) |
| [No.ResidualRun.fixed, prepared, table and triangle](ResidualCore.lean) and [compiled](ResidualRun.lean) | One-run bound on the public residual gate list, including comparison compilation and the triangle judgment. | [Residual verifier](../SOUNDNESS.md#one-residual-layout-oracle-interaction) |
| [No.Retry.coverage, counts, sound and residual](Retry.lean) | Adaptive search can reuse the same typed answers and choose a complete transcript after all replies. Each fresh address consumes its own stage budget. | [Retry assumptions](../SOUNDNESS.md#adaptive-retries-across-commitments) |
| [No.NativeAddress.injective, key_eq, candidates and framed](NativeAddress.lean) | Serialized requests distinguish all five retry stages and bind each ordered fold prefix. | [Native transcript](NativeFri.lean) |
| [No.NativeOwnership.parse_iff, blake_iff, shake_iff and Complete.fresh_at](NativeOwnership.lean) | Classify native request groups and prove freshness of each reservation at a new group. | [Journal](NativeJournal.lean) |
| [No.NativeRetry.extracted and sound](NativeRetry.lean) | Bound the probability that any attempted file passes the linked Lean verifier for a rejected full record, in either layout. | [Executable acceptance event](../SOUNDNESS.md#false-acceptance-by-the-native-lean-verifier) |
| [No.NativePrior.scan, recorded and sound](NativePrior.lean) | Derive the candidate record from the earlier digest history and bound false acceptance of either opening format. | [Shared histories](../SOUNDNESS.md#recovering-the-integer-record-before-candidate-sampling) |
| [No.NativeDraw.prior_law, native_law and path_charge](NativeDraw.lean) | Raw XOF response laws imply the candidate and path laws for the retry cache. | [Native addresses](NativeAddress.lean) |
| [No.NativeExposure.stable, later and sound](NativeExposure.lean) | Recover the linked verifier’s typed answers from the history at first exposure of each grouped address. | [Cache construction](../SOUNDNESS.md#deriving-cache-entries-from-grouped-requests) |
| [No.NativeSearch.charge, counts, witness and sound](NativeSearch.lean) | Bound false acceptance across attempts from raw conditional laws. Refusals consume a fresh address and repeats use the existing reply. | [Grouped search](../SOUNDNESS.md#adaptive-search-with-raw-replies-and-refusals) |
| [No.NativeHistory.selection, derive, play and sound](NativeHistory.lean) | Earlier raw replies determine the prerequisite results on each branch, including refusals. | [Grouped raw laws](../SOUNDNESS.md#adaptive-search-with-raw-replies-and-refusals) |
| [No.NativeJoint.projections, repeat_read, counts and sound](NativeJoint.lean) | One chronological execution supplies the three histories, preserves repeated prefixes and charges each message once. | [Shared oracle history](../SOUNDNESS.md#one-chronological-oracle-history) |
| [No.NativeNormalize.run, served and bounds](NativeNormalize.lean) | Expand chronological requests, including repeats and refusals, with explicit issue limits and exact erasure. | [Shared oracle history](../SOUNDNESS.md#one-chronological-oracle-history) |
| [No.NativeRaw.Laws.field and Example.finite](NativeRaw.lean) | Conditional raw byte laws imply the local sampler laws. A one-input example realizes the assumptions. | [Joint journal](NativeJoint.lean) |
| [No.NativeLift.execution](NativeLift.lean) | Lift an adaptive byte-call program to a joint execution across the original finite tapes, including refusals and arbitrary prefix reads. | [Conditional experiment](../SOUNDNESS.md#from-byte-requests-to-a-joint-execution) |
| [No.NativeWorld.live, independent, joint and laws](NativeWorld.lean) | A finite product of 256-bit words supplies conditional block and whole-path sampling laws. | [Raw stream laws](NativeRaw.lean) |
| [No.NativeCalls.select_eq, derive_eq, groups and declarations](NativeCalls.lean) | Replay exact selector and FRI requests, retaining failed reads and repeated XOF prefixes. | [Native transcript](NativeFri.lean) |
| [No.NativeFile.erase and coverage](NativeFile.lean) | Instrumentation preserves the local verifier result and recovers the candidate, challenge and Merkle read premises for accepted files. | [Batch call interpreter](NativeBatchCalls.lean) |
| [No.NativeExact.verify_iff](NativeExact.lean) | Pinned replay accepts exactly the checked full or reconstructed assignment with a matching canonical preimage hash. | [Lean and Rust checks](../tests/lean_projection.py) |
| [No.NativeRelation.accepted, compact, rejected and sound](NativeRelation.lean) | Recover the displayed grounded scalar claim. A false answer implies a false full record in the native experiment. | [Source semantics](Source.lean) and [LF evidence](Certification.lean) |
| [No.NativeReplay.verify_iff, coverage, sound and relation](NativeReplay.lean) | Replay recovers the original verdict and establishes read coverage on completed accepting checks. | [Replay theorem](../SOUNDNESS.md#completed-native-file-checks) |
| [No.NativeDriver.execute, completed, sound and relation](NativeDriver.lean) | All actual submissions of an adaptive driver replay in the same normalized history, including failed checks. | [Driver theorem](../SOUNDNESS.md#adaptive-file-submissions) |
| [No.NativeIdeal.every_program, sound, relation and driver](NativeIdeal.lean) | One finite ideal table covers all possible observer requests and verifier retries for a fixed program. | [Prior bounds](NativeManifest.lean) |
| [No.NativeCost.budget, driver_rate and below](NativeCost.lean) | The file program at fuel 256 issues at most 927,139 byte calls. A certified adaptive driver gets explicit bounds for both false-acceptance events. | [Prior byte budget](../SOUNDNESS.md#explicit-call-budget-at-fuel-256) |
| [No.Coset.distinct, extension and clean](Coset.lean) | A certified half-power and noncolliding shift provide distinct extension points and the required opposite-pair order at every fold. The nonexceptional challenges remain a premise. | [Domain construction](../proof/src/field/deep.rs) |
| [No.Coset.indexed_iff](Coset.lean) | Reducing the original query index modulo each current half length implements the repeated-squaring path, including changes of sign. | [Physical pair indices](../proof/src/field/fri.rs) |
| [No.Montgomery.four_limbs, multiply and block_step](Montgomery.lean) | Low-limb cancellation, canonical reduction, encoded products and raw-block projection, including unreduced blocks below 2²⁵⁶. | [Field operations](../proof/src/field.rs) |
| [No.Limbs.scratch](Limbs.lean) | Four schoolbook additions and four cancellations fit the nine-word array. The remaining value fits four words. | [Multiplication accumulator](../proof/src/field.rs) |
| [No.Borrow.result](Borrow.lean) | The two-borrow final subtraction selects a canonical four-word result satisfying the Montgomery congruence. | [Implementation comparison](../proof/examples/check_limbs.rs) |
| [No.FFT.forward, inverse and extended](FFT.lean) | Recursive radix-two butterflies evaluate the polynomial. The inverse restores the input, and twisting and extending evaluate the interpolant on the shifted domain. | [Transforms](../proof/src/field.rs) and [trace extension](../proof/src/field/padding.rs) |
| [No.Butterfly.permuted and transformed](Butterfly.lean) | The single-swap bit reversal and increasing block-size stages on pure arrays give the same forward evaluations. | [Bit reversal and butterfly loop](../proof/src/field.rs) |
| [No.InPlace.partial_pass, sweeps_correct and forward](InPlace.lean) | Each updated butterfly leaves later inputs unchanged. Bit reversal followed by in-place sweeps in increasing block sizes evaluates the original polynomial. Natural addresses and exact field operations are assumed. | [In-place transform](../proof/src/field.rs) |
| [No.Sudoku.check_iff](Sudoku.lean) | The direct checker accepts exactly the decoded grids that agree with the clues and satisfy every row, column and box permutation. | [9×9 checker](../PROOFS.md#checking-a-sudoku-grid) |
| [No.Board.check_board_iff, checkMatrix_iff and derive](Board.lean) | Checking the grid is equivalent to the five board premises and the clues. The arbitrary list version also enforces shape and positive digits. | [List Sudoku](../examples/list-sudoku.no) |
| [No.Board.group_certificates](Perm9.lean) | Each of the 27 groups has length nine and its 54 arithmetic comparisons admit a checked `decide` certificate. | [Source comparison](Perm9Source.lean) |
| [No.Board.emit_iff and certificate_rows](BoardText.lean) | The decoded grid determines a compact `board` certificate exactly when its premises and clues hold. Textual replay is tested separately. | [Grid replay](../tests/record.py) |
| [No.Merkle.Batch.packet, serialized and recover_prefix](MerkleBatch.lean) | Keeping a suffix of the digest levels preserves roots and ordered opening bytes under shared encoders. Recovery consumes exactly the emitted sibling digests. | [Ordered batch paths](../proof/src/field/merkle.rs) |
| [No.Merkle.Batch.cached_count, rebuild_bound and rounds_eq](MerkleBatch.lean) | The clipped cache has the stated digest count. With two rebuilt levels, at most three leaves and one parent are needed per distinct request. Opposite-pair batches agree at every committed fold. | [Layer order](../proof/src/field/fri.rs) |
| [No.MerkleCalls.erase, collected and replay_calls](MerkleCalls.lean) | Symbolic batch recovery preserves every return value and supplies the actual digest dependencies of accepted batches. | [Merkle lookup requirements](NativeMerkle.lean) |
| [No.Merkle.honest, requested and binding](Merkle.lean) | Pruning unopened subtrees preserves the root and exactly the requested rows. Local binding on compared hashes suffices for agreement at each disclosed path. | [Batch openings](../proof/src/field/merkle.rs) |
| [No.fold_pair](Mask.lean) | The even/odd fold at a nonzero point agrees with the two-point formula in odd characteristic. | [Full fold audit](../proof/src/field/fold.rs) |

The Montgomery limb proofs model unsigned words as bounded naturals. To compare
the executable reduction with the actual Rust loop, run the following
from the repository root.

```sh
cargo build --manifest-path proof/Cargo.toml --release --locked --example check_limbs
(cd formal && lake build Borrow)
(cd formal && lake env lean --run MontCases.lean) | proof/target/release/examples/check_limbs
```

The [generator](MontCases.lean) covers 1,140 products with modulus and
input values near word boundaries. The reduction theorem does not need
primality. The test moduli are chosen for arithmetic coverage only.

The FRI distance counts opposite pairs. The many-round estimate
requires a far initial word and authenticated layers. Connecting every
false statement to this estimate and accounting for Fiat–Shamir
remain open.

[MerkleBatch.lean](MerkleBatch.lean) uses the same tree and root
definitions as [Merkle.lean](Merkle.lean). The absolute row index is
part of each leaf payload. The batch includes rows in ascending index
order, then absent siblings from the lowest level upwards. Requests
are deduplicated again after each division by two. For a nonempty
in-range batch, the receiver recovers the root and leaves any trailing
digests intact. The proof assumes the same ordered evaluations at each
layer and common row and digest encoders. Neither byte parsing nor
generation of the queries is part of this equivalence.

For compiled readers, `scan_eq` replaces recovery with an ordered
scan. Two adjacent siblings yield one parent. A lone child consumes
the next supplied digest on the correct side. The resulting parent
list is already in order. [BatchBytes.readBatch_eq](BatchBytes.lean)
uses the same grouping to count the required path digests. Both
compiler rewrites preserve rejection and the exact unread suffix.
This covers the salted and unsalted readers, including the symbolic
opening that determines the sequence of hash calls.

[MerkleCalls.lean](MerkleCalls.lean) runs the same receiver with
symbolic leaves, branches and supplied digests. It evaluates the
resulting opening from children to parent and records each 32-byte
BLAKE3 request and reply, including the residual wrapper when needed.
`erase` preserves the original batch result on every input. A malformed
route can fail before hashing. An unused path suffix rejects the root
before wrapping it. `count` bounds the requests by 2^(height+1) on
every input, including rejected batches. This covers a full binary
tree and one optional wrapper. Supplied siblings cost no requests.

`collected` proves that the generated calls cover the indexed leaves
and ordered child pairs of a successful recovery. The collector emits
calls oldest first. `Program.replay` uses only the supplied history and
stops at a missing input. `Program.reverse` checks replay in newest-first
journal order. `replay_calls` requires consistent digest answers and a
separate root declaration. This local check establishes no timing
relative to earlier challenge queries.

[PaddingMask.lean](PaddingMask.lean) specializes the translation lemma
to the reserved rows of the public padding diagnostic. On a domain of
size `n` with `k` reserved rows, the product of the factors for all
other roots has degree `n−k`. For `m` distinct fixed outside points
with `0 < m ≤ k`, multiply that product by a correction of degree at
most `m−1`. The result still has degree below `n`. Its values on the
reserved roots realize any targets at the chosen points. The empty
observation list needs no correction.

The public view contains the whole schedule, including lengths, roots,
selectors and fixed challenges, followed by ordered five-column samples.
The simulator receives only that schedule and coins. Uniformity means
permutation of outputs across a complete enumeration of the independent
choices for every reserved data cell.

[AdaptiveMask.lean](AdaptiveMask.lean) lets a public observer ask for
more points after seeing that initial view. It receives the ordered point
list and every five-column reply so far. It can stop or ask again up to
a public limit. A trace root or a request exceeding the distinct-point
budget stops the run without releasing an answer. Repeated reads return
the same value. A full domain admits no samples.

For each completed branch, `toSim` translates the coins using only that
branch's points to compute the correction for the given data. Agreement
on the final list implies agreement on every prefix, so the simulator
chooses exactly that branch. Conversely, `fromSim` runs the observer
on the simulated view to recover the same points and subtracts the
same shift. This gives one permutation of all coin assignments even
when the union of the possible branches exceeds the reserve.
The simulator simply runs the observer with zero active data and fresh
independent coins. Only the proof of equivalence uses the private data.

A composition request picks two indices from the view. The earlier
row supplies the opening at `u`. At the later, distinct point `x`,
[`Blend.read_eq`](AdaptiveMask.lean) recovers the constraint quotient,
all fifteen [column terms](Extraction.lean) and their weighted sum
using just those rows. A request for missing rows, coincident points
or the wrong number of weights fails. `Blend.uniform` preserves the
joint counts when the request list and weights are chosen from the
view. This says nothing about how a commitment determines the weights.

[MaskedMix.lean](MaskedMix.lean) studies a prospective FRI composition
`M + c₀ Q + Σᵢ cᵢ Cᵢ`. The prover must commit to the mask `M` alongside
the trace before mixing. The first fresh coefficient weights the
quotient `Q`. The other fifteen weight the existing column terms in
order. For an honest mask of degree at most `2n−1`, `honest` keeps that
degree bound on the extension domain.

For any fixed `M`, `joint` assumes regular weights, clean folds and a
passing fraction above `2⁻¹³⁴` for 512 draws, checking both signs against
the same mixed oracle. Dropping the mask approximation preserves one
shared error set for the quotient and all fifteen terms. `extracted`
then recovers a nearby trace satisfying the constraints and matching
the claims. With the same trace and mask across at least `n` distinct
eligible outside points, `constraints` gives validity of the prescribed
rows when the claims are their expected openings. Under the conditional
fresh-draw laws, `exceptional` bounds irregular weights by
`16 · (lost n + 1) / q`, one extra draw over the current mix.

The native wire format still uses fifteen weights with the quotient as
the base. Integrating this variant would require a transcript binding
both commitments before the draws, Merkle authentication of the mask
values at every sampled pair, and checks tying those openings to the
same FRI vector.

[MaskedWire.lean](MaskedWire.lean) applies this observation model to
the three [reverse tape requests](OpeningRows.lean). For a valid schedule
with the plan's ordered selector pairs, `bridge` constructs the active
rows from one `Rows.Witness`. Each reply adds the interpolated
reserve contribution to the byte sum before release. The verifier adds
the public affine biases and supplies the two selector values. At every
outside point the five results equal the masked column evaluations.
One set of reserve cells serves all requests for the table. Reserve and
alignment rows have zero selectors.

`MaskedWire.uniform` includes the ordered replies alongside the five
values and the adaptive schedule. The simulator recovers each masked
reply by subtracting its public bias. The same bound on distinct points
applies to the whole branch. Revealing either summand separately falls
outside the theorem.

[MaskedView.uniform](MaskedView.lean) couples these replies with the
entire mixed evaluation vector `V = M + P` and the opened mask values
for the prospective sixteen-weight batch. Fix the field, outside point
`u` and weights. Given an accepted record, `low` derives the degree bound
on `P` for every reserve assignment. An independent uniform mask `M` in
the same degree-below-`2n` evaluation space makes translation by `P` a
permutation. The simulator samples `V` directly and uses the two simulated
rows at `u` and `x` to compute `M(x) = V(x) − P(x)`.

The observer may use `V` and earlier rows when choosing more points.
The initial and subsequent distinct points together must fit the reserve.
`paired` specializes the distribution equality to both signs of every
requested pair in draw order, preserving repeats. It permits deterministic
processing of the joint view, including folds of `V` at public challenges.

[MaskSampler.uniform](MaskSampler.lean) obtains the same joint counts
from `2n` independent uniform field coefficients for either `M` or `V`.
`exact_space` proves a bijection between the `q^(2n)` coefficient strings
and the allowed evaluation vectors. For power-of-two n and a certified
radix, `certified` identifies the shifted, zero-padded in-place FFT of
length `4n` with constant-first Horner evaluation on the ordered coset.
The complete list of strings specifies the distribution. A single
sample evaluates only one string. The proof assumes uniform draws and
makes no claim about a runtime sampler.

[LateMask.selected](LateMask.lean) compares a public count `K` of
independent 512-bit coins fixed before selection with uniform field masks.
For each possible integer preimage, `Joint` requires a fresh independent
product of the commitment digest and all candidate replies at that digest.
`realization` constructs a symbolic finite table for this one commitment.
`factor` proves independence for the actual selector, including refusal.
On each selected branch of positive mass, every event after deterministic
processing of the reduced coins differs from its ideal probability by at
most `K*q/2^512`, with `q < 2^254`. Adaptive searches over commitments,
adversarial fixation, raw integer disclosures and concrete hash security
are outside this comparison.

[FrameView.selected](FrameView.lean) transfers this bound to the
[encoded joint observation](JointOpening.lean) for one honest framed
input and one specified selector outcome, including counter and witness.
For reserve count `h` and public block length `L`, put `K = 3h + 4L`.
The first three groups of 512-bit coins populate X, Y and Z in reserve
order. The remaining coins fill every odd slot. `ideal_order` proves
that this indexing gives the independent uniform reserve and lane
functions after ideal sampling. `transmitted_eq` identifies the combined
terminal scalar with the scaled evaluation of the prior byte matrix.
`selected_full` specializes the result to the full frame. For a retained
profile, `input_retained` and `selected_retained` use the header, retained
bytes and coin string directly, with no padding in the selector input.

[SupportFrame.selected_retained](SupportFrame.lean) specializes the
same conditional comparison to the public support. The selector receives
the fixed header, retained payload and `K = m + 6h` independent 512-bit
coins. First come the three reserve columns, then `m` positive-width
payload positions in declaration order, then the corresponding lane
positions for X, Y and Z in reserve order. `packed_eq` and
`witness_packed` invert this placement on matrices with zeroes in the
unused lane positions. `transmitted_eq` uses the same matrix dimensions
and scaled terminal evaluation as the full-lane layout.

Under the single-input selector law, every event on a nonempty branch
differs from its simulated probability by at most `K*q/2^512`. The
polynomial mask uses independent coefficients drawn after selection.
The outside point, sixteen weights and sumcheck path are fixed, with a
nonzero lane challenge. The observation excludes frame and commitment
bytes, authentication evidence and selector replies. This result gives
no joint guarantee for coins reused across several characteristics.

[SupportBody.read](SupportBody.lean) consumes exactly the retained
payload and these `K` little-endian 64-byte coins. For a fixed external
header, `read_iff` characterizes its image by zeroes at unused lane
positions and exact re-encoding. The key in `count` and `accepted_one`
fixes the header followed by those physical bytes. The caller must
bind the public layout and authenticate the matrix scattered from
that input. The frequency conditions of [MaskedSound](MaskedSound.lean)
still apply within every counted field.

[WordTerminal.selected](WordTerminal.lean) concerns a different
evaluation of the same integer input. Its logical table starts with
eight low-bit-first entries per payload byte. Each of the `K` coins
then occupies one field cell, followed by zero padding. Binding this
evaluation requires the same preselection key to fix the bits and
integer coins. [WordWeights.binding_iff](WordWeights.lean) expresses
the required query on [BitOpening.cells](BitOpening.lean). Prefix
bits retain their logical basis weights. For coin weight `w`, digit
`j` has coefficient `w * 256^j` for every `j` from 0 through 63.
`terminal` proves the resulting dot product equals the logical
evaluation on the decoded compact body. An ordinary byte matrix
opening alone does not supply that authentication.

When at least one supported lane exists, its final coin follows all
reserve words. For a fixed path with nonzero basis weight there,
`simulated` replaces the single terminal evaluation by an independent
uniform scalar, jointly with any function of the earlier ideal coins.
This includes the masked replies by `reply_eq`. For fresh draws,
`bad_path` bounds the chance of zero weight by `d/q` for depth `d`.
On each fixed good path, the one-input selector hypothesis transfers
the joint event bound with error at most `K*q/2^512`. Conditioning on
observed replies can change that error.
The proof excludes commitment and opening evidence, repeated
evaluations and any other disclosure of that last coin. Round messages
require a separate simulation conditional on the visible pair.

[SupportImage.image_iff](SupportImage.lean) gives the exact image of
this decoder for a valid public plan. The matrix must have the bound
header and zeroes outside the public byte positions. Every other byte
is free before residual checks. `pull` gathers the unique physical
input in declaration and coin order. Scattering it preserves all active
bytes and clears the padding, even for a wrong retained product.

[SupportDot.terminal](SupportDot.lean) expresses the same matrix value
as one dot product on the [physical bytes](SupportBytes.lean). In body
order, take the low-bit-first interpolation weight of each byte's public
matrix address, including the six digit coordinates. These addresses
cover every active byte exactly once. Zero-pad the body and weights to
the least power of two covering the body, with one cell for an empty
body. A zero-width word occupies no position. The header stays bound
separately. `binding_iff` transfers the conditional authentication
premise for that dot product to the existing matrix check. The identity
does not authenticate a value or simulate an additional proof.

A protocol still needs to bind the record and reserve to the same
commitment and authenticate the combined replies. These simulations
exclude correlated coins, reuse across tables, integer disclosures,
commitments and authentication paths. They make no claim about the
randomness source or the privacy of an actual proof.

These statements concern abstract values, gate lists and fields. A concrete
refinement proof would also have to account for parsing, finite word widths,
constant binding, wire allocation, partition coverage, the Montgomery
implementation and evaluation of the actual machine code. The cryptographic
claims about commitments, linkage, Fiat–Shamir, masking and FRI are separate.
No theorem here infers integer equality from equality in one field.
