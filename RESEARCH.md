# Research program for No

*We must no. We will no.*

**How little tableau must we build to prove a checked judgment from a
shared, delimited automatic differentiation (AD) tape?** The logical
framework specifies the judgment. Search finds candidate evidence.
The checker determines what must hold for that evidence, independently
of its origin. The tape records shared computations and carries weights
back through them once the proof challenges are known. The aim is a
STARK-style proof that a small independent verifier can check without
repeating search or reading the entire execution. Today `no-check` can
replay supplied evidence without search. For a fresh opening,
[`no-replay --verify-projection`](PROOFS.md#checking-the-link-to-the-plan)
processes every integer in the disclosed assignment.

The experimental [`no-gold` verifier](PROOFS.md#experimental-assignment-proofs-with-no-gold)
checks a proof that the public plan has a bounded solution.
It needs no assignment file. In each selected field it samples the
arithmetic trace and runs the AD tape backward to derive three linear
requests on the committed bytes. A Goldilocks proof checks the replies
against the input committed before prime selection. The
[soundness argument](SOUNDNESS.md#linked-goldilocks-trial) depends on
binding and sampling assumptions. The [benchmark](benchmarks/README.md#experimental-goldilocks-proof-costs)
measures both proof stages together on scheduling and address calculations.

Run [the demo](demo.sh) from a checkout with Rust, Cargo and Bash.

```sh
./demo.sh
```

The demo leaves evidence, public plans, exact records and the triangle's
trace in a fresh directory. [Enable Lean](README.md#proofs) to compare
an inhabitation proof for exchange with a proof about the exact
synthesized transpose graph. The [signed square](examples/signed-square.no)
demo checks which of two roots No used for the displayed answer.
`./demo.sh --gold` adds both assignment proof modes for the triangle.
With [both Lean tools](README.md#independent-verification), it also
checks a padded proof of exchange with
[`--verify-gold-spine`](SOUNDNESS.md#lf-inhabitation-from-the-source-alone).
The source fixes the goal and leaves the term open. To check a specific
caller under the [Gold assumptions](SOUNDNESS.md#lf-typing-for-a-public-graph),
[`--verify-gold-events`](proof/lean/README.md#checking-a-public-lf-graph)
takes the public graph as well. Anyone can reconstruct its integer record.

`./demo.sh --comparison` adds the fixed-field STARKs.
[Proofs](PROOFS.md) specifies each claim. All current proof examples use
public data. The code is experimental and has no security audit.

## The experiment that connects the project

Start with [overlap](examples/overlap.no). Two tiled views share an address.
Search can [reject impossible residues](src/residues.rs) before branching.
An independent enumerator can supply the same address and coordinates.
Both answers must pass the same LF judgment and bounded arithmetic checks.

Commit to the exact integers before selecting the prime. The
[shared tape](proof/src/tape.rs) retains the inputs needed to replay
each affine region. Run it forward to build trace rows. After committing
the columns and drawing the outside point, run the same tape backward
to open them. The reverse pass carries interpolation weights through
additions and public scalings. For example, the shared address `s`
occurs in both `8i + u = s` and `8j + w + k = s`. The weights from
both uses add at the same wire.

The [running experiment](PROOFS.md#affine-tape-experiment) uses the same
public rule twice. A [compact integer opening](PROOFS.md#compact-integer-openings)
omits the outputs of fresh sums and products. Rust and Lean reconstruct
the integers independently. A residual trace omits only affine defining
rows. Their operations still carry weights backward from later rows,
without spending a row weight of their own. The linked verifier checks
the omitted equations exactly.

The [tape law](formal/AffineTape.lean) relates an affine form `a` on
the wires to its pullback on retained inputs `b`. Those inputs include
the values at nonlinear cuts.

```
eval(pullback(a), b) = eval(a, replay(b))
```

After lowering comparisons to ring equations, overlap drops from 19 active
rows to 8. Padding to a power of two now takes 8 rows instead of 32.
The five extended columns occupy 160 field elements instead of 640.
Both layouts use the same integer commitment. Each has its own trace
commitment and interpolation domain. For each layout, direct coefficient
evaluation and reverse accumulation must produce identical proofs.
The [compact verifier](proof/src/tape/boundary.rs) reuses storage as soon
as a word has served its last reader and entered the hash in declaration
order. A late definition at the front of that order can keep many values
live.
[Reordering destinations](PROOFS.md#ordering-destinations-by-definition)
cut peak integer scratch from 197 words to three in one signed example.
Total proof time and peak process memory barely changed. The default
keeps the original order. The [Gold agreement proof](formal/GoldOpening.lean)
checks the linear replies against an earlier commitment. How much of
the verifier's work still grows with the affine prefix?

[Signed scaling](examples/signed.no) uses the same proof machinery.
Bias and wider arithmetic scratch let the natural ring plan express
signed equations. For a [generated plan](formal/SignedText.lean), a
tuple has a record exactly when it satisfies the decoded query and
every argument and intermediate fits the selected width. A product
can overflow even if a later subtraction cancels it. For that plan,
each accepted tuple fixes both the full record and the compact payload.

Compare four costs separately.

1. **Discovery** counts search choices, forced work and rejected intervals.
2. **Recording** counts exact operations, distinct DAG nodes, retained bytes
   and the cost of producing checkpoints.
3. **Replay** counts changed observations, rechecked tasks, projected gates,
   critical path and the cost of validating links.
4. **Proof** counts committed columns, padded rows, opening bytes, host/device
   traffic, peak memory, prover time and verifier work.

The [two decompositions of 25²](examples/pythagoras.no) exercise the
nonlinear boundary. A product of two witness values delimits the
affine pass. Reconstruct a fresh product over the integers, retain it
for the field sweeps and check its multiplication row.
Both `7² + 24²` and `15² + 20²` produce 625. The two squares change. Their
sum does not. The final equality can reuse its previous exact result. A
field challenge tied to the whole assignment can still change. This small
example separates three identities that are easy to conflate.

| Identity | Can be reused when |
| --- | --- |
| A search path | Its branch order, weights, propagation strategy and input state are unchanged |
| An exact computation | Its code, environment and observed dependencies justify the same result |
| A field computation or proof | Its statement, field, domain, representation and relevant transcript challenges agree |

The [full-record runner](proof/src/record.rs) can check producer and
consumer gates concurrently because it receives both results. The
[revision prover](PROOFS.md#proving-successive-assignments) also accepts
compact openings. It follows gate order, reconstructing omitted results
and stopping on failure. A warm revision skips exactly the gate
occurrences whose [original reads](formal/RevisionReuse.lean) agree,
including any claimed destination. A change to an unused private word
can leave every check reusable while changing the integer commitment.
Only successful proof generation publishes the new words and spellings.
The prover derives field challenges again for each proof.

For two checked assignments under one plan, the
[prover](PROOFS.md#producing-a-proof-from-two-checked-records) uses
`Δ(xy) = y₀ Δx + x₁ Δy` to pull weights across changed products.
Folding the old operands into a constant term leaves one reverse sweep
in the current field. [Sparse replay](formal/SparseSweep.lean) recovers
all five openings in either layout. Nonlinear rows stay committed.
For one sparse edit, the [benchmark](PROOFS.md#producing-a-proof-from-two-checked-records)
took 0.90 ms to build and open the residual trace with one sweep,
down from 2.06 ms with two. In the smaller end-to-end comparison,
proof time barely changed. Both assignments still undergo exact
checking. Can the [sparse proposal](formal/RevisionSparse.lean) also
reduce the work of preparing the two endpoints for this sweep?

## Decisions that need evidence

| Tension | Current decision | Test that could change it |
| --- | --- | --- |
| Exact `nat` semantics and a late prime | Resolve control and addresses over integers. Gold proofs lower comparisons to checked ring equations before projection. | Compare [plain batches and padded digit plans](PROOFS.md#padded-proofs-for-wide-arithmetic) on the same inputs, including products just outside the original width. |
| Small, regular GPU arithmetic and a large choice of characteristic | Use Goldilocks for early agreement and a runtime prime for late arithmetic. | Match domains and security requirements before comparing 64-bit repetitions and a 254-bit field. An extension field retains the base characteristic. |
| A compressed tape and low-degree extension | Keep linear forms symbolic. Introduce a new degree-bounded column or explicitly account for the quotient at nonlinear cuts. | Check off-domain evaluations against interpolation. The [four-root example](formal/DeltaTape.lean) gives a nonzero quotient for `X³ · X³` even though it agrees with `X²` on the trace. |
| Narrow tables and a small verifier | First verify multiple narrow proofs with explicit shared integers. | Measure total proof bytes and verification as the number of cuts grows. Replace public cuts with authenticated links and aggregation if verification grows with the workload. |
| Skipping work and trusting the prover | Reuse local results only after validating dependencies. A remote checkpoint is a claim to discharge. | Alter an input, substitute an individually valid child from another run, omit an opening and append unused data. Each inconsistent run must fail. |
| Applicative parallelism and data-dependent control | Parallelize recorded independent checks. A selected continuation must also justify its branch condition. | Compare cold and incremental results when only an untaken branch changes, then when the guard changes. |
| Sampling without replacement and stationary MCMC | Use a live interval set. Local replay and mutation are policies for finding witnesses. | Compare exact root draws with adaptive runs. A removed leaf has zero reverse probability. A stationary sampler needs a separate fixed-support mode and a justified acceptance rule. |
| A proof of existence, a first result and uniqueness | Expose three different judgments. Check positive evidence of exclusion where available. | Compare a forced-move proof with two explicit rivals and a branching certificate. Failure to find a rival is inconclusive. |
| Linear resources and implementation sharing | Keep types and neutral variables at stable levels while consuming live hypotheses. Share code and immutable values. | Applying both projections in sequence must fail. Supplying one projection per additive branch must succeed with matching residuals. |
| Fast evaluator and a trusted JIT | Keep an executable reference semantics. Check a preservation law before specializing. | Compare a native backend to the [checked compiler](LF.md#quotients-for-interrupted-execution) on open terms, ordered reads, faults and waits inside caller segments. |

## Work packages in dependency order

### 1. Establish the kernel's typing rules

The [sort table](LF.md#eliminator-result-sorts) and [Lean model](formal/Kernel.lean)
put the elimination boundary first. The model proves that a kinded result
requires ordinary application of a kinded product. It assumes classified,
instantiated types. The [Hurkens example](tests/reject/hurkens.no) once
passed both entry points, so every change to the rules should exercise
both direct checking and certificate replay.

The [scoped object fragment](formal/Core.lean) admits weakening and
substitution of terms and types. It includes impredicative quantification
and small elimination of a hidden type. Its propositional interpretation
rules out closed inhabitants of `void` and `lt 1 0`. An [indexed
fragment](formal/README.md#natural-quantification) now covers natural
products and bounded counterexamples.
[Subject reduction](formal/Preservation.lean) covers finite sequences
of beta steps, projections, case selection and unpacking, including
reductions under binders. [Quantitative preservation](formal/GradedPreservation.lean)
gives evidence for the reduct with the same goal, grades and residual
resources for the original open budget. Next combine arbitrary type and
term dependencies, account for conversion by normalization and relate
the evaluator and cut commuting conversions to the reduction rules.

[The level correspondence](formal/Lexical.lean) relates the linear
slots in the [quantitative checker](formal/Quantitative.lean) to a model
of the stable levels used by the implementation. The [eliminator
reconstruction](formal/Eliminators.lean) checks direct recursion,
motives, branch indices and the grades of recursive hypotheses on
explicit signatures. [Closure](formal/EliminatorScope.lean) follows
from the input scopes. [One constructor step](formal/EliminatorStep.lean)
preserves the instantiated result and the [projected linear residual](formal/EliminatorUsage.lean)
for a saturated application at the constructor's own indices.
[Open index conversion](formal/CaseConversion.lean) also joins the
subject and motive results for ordinary cases, dependent cases and
induction when the natural indices agree after constant folding.
[Forward reductions](formal/Positivity.lean) preserve the constructor
check and recursive positions under an ordered signature. Symmetric
conversion can introduce a syntactically forbidden occurrence.

The [event reader](formal/DataOrder.lean) establishes declaration
order for its opaque signatures. When the graph root applies an
ordinary case to a fully applied constructor, [replay](formal/CaseFlow.lean)
recovers the operand flows and preserves the linear residual.
The [immediate reduct](formal/CaseReduct.lean) checks at the same goal,
including when the handler is an inline tuple of lambdas. A
[comparison](tests/bench/method.rs) connects this result to the actual
output of one Rust case step on each matching graph.
[Under lambdas](formal/CaseOpen.lean), the input link alone gives
typing and resource preservation for the immediate method application.
The result can depend on the enclosing indices and motives.
[Elimination contexts](formal/CaseDemand.lean) track applications,
projections and sum scrutinees that demand the exposed case.
A [saturated elimination](formal/Scrutinee.lean) can demand a case
inside its own subject. The checker follows that occurrence, even
when the same graph node also occurs in an untouched handler.
[Additive projections](formal/Selection.lean) can select a partially
applied constructor or operator that a pending application completes.
The [demand path](formal/DemandPath.lean) records which frames survive
selection. The original proof types both the reached call and the
immediate handler application.
The [event reader](formal/CaseMotive.lean) checks dependent cases
and induction for any number of natural indices, including zero, when
the motive ignores the erased subject.
[Projected cases and induction](formal/ProjectedOpen.lean) preserve
typing and the linear residual at the first demanded method application,
including under lambdas. The [recursive calls](formal/RecursiveCall.lean)
reuse the same algebra at the indices of their respective children.
[Replaying the induction step](formal/InductionReplay.lean) charges
each hypothesis at its child's original grade.
[Handler selection](formal/MethodSelection.lean) preserves the type
and residual of the application while leaving recursive calls intact.
When the Core handler exposes a lambda for each field, [field
replay](formal/HandlerFields.lean) synchronizes raw substitution with
checked reduction after erasure, preserving any remaining caller
frames. [Mixed methods](formal/MixedMethod.lean) consume successive
arithmetic, object, type and motive fields at their declared grades.
[Object substitution](formal/IndexSupply.lean) lifts any checked
argument through all four binder roles.
[Field recognition](formal/ObjectField.lean) follows ordinary
applications, additive projections and sum cases using the checked
result shapes of lexical and global slots.
[Erased substitution](formal/ParameterMethod.lean) recovers each
type or motive from its original graph and applies it at the
[declared number of indices](formal/ParameterLaws.lean). [Result shapes](formal/MethodShape.lean) use the
[actual type or motive argument](formal/ShapeArgument.lean) when
a result depends on an earlier parameter.
[Resuming a waiting case](formal/CaseResume.lean) contracts one
application exposed by field substitution in an indexed handler.
The original link checks the constructor reached by the outer
case. [Opening a definition](formal/DefinitionCase.lean) also
reaches a constructor by substituting the caller's fields into a
separately checked body. When an inner case selects that definition
as its handler, [the composed step](formal/DefinitionHandler.lean)
uses one registry for both cases and the same definition after graph
addresses change. [Weak-head replay](formal/WeakCase.lean) computes
successive projections, substitutions and unfoldings. Each prefix
preserves the caller's type and resource run. [Repeated dispatches](formal/CaseChain.lean)
can reuse a checked definition when its declaration survives and
the computed application admits a fresh annotation. Remove the need
for reannotation, support subject-dependent motives in event rows
and mixed type and natural telescopes, and prove evaluator refinement.

The [direct occurrence check](formal/IndexPositive.lean)
implies monotonicity in the [proposition-valued model](formal/FamilyModel.lean).
Taking least fixed points in declaration order validates constructors,
ordinary cases and the supported projections of dependent cases and
induction. In [data-only signatures using indexed replay](formal/CaseModel.lean)
this rules out a witness of the empty object and inhabitants of families
with no base constructor. A [witness model](formal/SubjectModel.lean)
retains the constructor tree at each address and recovers this least
model by existential erasure. Its [dependent induction
rule](formal/SubjectMethods.lean) supplies the motive at each actual
child. For one block with natural indices, the [LF graph
certificate](formal/SubjectCertificate.lean) links a predicate and
its opaque methods to the actual declarations and derives the result
for a variable, a constructor telescope or a closed tree. Method
validity is an explicit premise. For direct predicates,
[opening a method step](formal/SubjectReplay.lean) checks both LF
graphs at that same subject. Full and compact records account for
the two alternatives under one copy of the linear context.
A [computed predicate](formal/SubjectTagProof.lean)
selects a natural tag by ordinary case on the subject, including
each recursive child in an induction method. The selector keeps
the child's own indices and the hypothesis inherits its grade.
[Replay with computed tags](formal/SelectorReplay.lean) checks the
original projection and arguments even when two methods have the
same result type. [Selection of a named method](formal/SubjectChoice.lean)
reuses the opening for the original caller and preserves each
operand's type and charge, including open recursive calls.
For `_caseDep` and `_ind`, [caller transport](formal/DependentBranch.lean)
now derives both method judgments from the incoming LF check and
resource run given the registered dispatch and result conversion.
The public receipt continues to check both graphs and one joint
record. [Recursive arguments](formal/ChildOperand.lean) use the
original child indices and retain the charge of each child in the
corresponding hypothesis.
A [linked definition](formal/MethodBody.lean) can now supply a
closed applicative body for a selected method at a fixed tag.
The [Core replay](formal/MethodReplay.lean) checks the open application
and transports its verification through beta. For a
[direct predicate](formal/DirectMethod.lean), LF checks the linked
method body at its declaration. [Simultaneous substitution](formal/MethodSubstitution.lean)
derives the result at the actual arguments, including closed trees
and suspended induction hypotheses. A [typed continuation](formal/MethodContinuation.lean)
can open a sequence of earlier definitions at saturated global heads.
Unopened transport premises remain opaque assumptions. A direct Core
result still needs term-dependent codomains and their substitution law.
Extend LF transport to richer terms and to heads supplied by a variable,
where declaration order need not decrease.
For an indexed [definition opening](formal/DefinitionPrefix.lean),
the annotated body now checks in the declaration prefix strictly
before its own slot, with unchanged resource flow.
[Closed replay](formal/DefinitionMeaning.lean) uses that fact to
rule out the expansion of `void` with one final definition over
generated data declarations. Other opaque objects still need an
interpretation. [Definition-chain replay](formal/DefinitionChain.lean)
now applies the ordered interpretation to one source and its original
dependency graph. It checks each visible body in the prefix before
its declaration and excludes the expanded empty type. The
[closed module checker](LF.md#checking-a-closed-proof-across-modules)
also checks unused source bodies omitted from the graph. The
[import tests](tests/closed_modules.py) exercise changes to visibility
and dependencies. General elaboration remains open.

The [quotient representative law](formal/Quotient.lean) now starts from
a definition in a [source-authenticated graph](formal/EliminatorGraph.lean).
The earlier declaration slots supply the installed identities and
products. The [application fragment](formal/RawSpine.lean) derives
operand checks and the linear residual through leading lambdas,
including inline maps, respect proofs and representatives.
[Open beta reduction](formal/LiftBeta.lean) now preserves the LF target
and usage when the inline map body is applicative. Extend substitution
through nested introductions and general conversion. Derive the
authenticated signature from source checking before extending the
consistency argument.

**Exit test.** In a specified empty signature derive that closed inhabitants
of `void` are impossible and show that successful checking implies the
declarative judgment. The [relative LF checker](formal/LFRelativeSound.lean)
derives typing for every accepted graph. With only its builtins and no
user declarations, it [rejects every proof](formal/LFRelativeAbsence.lean)
of `void` or its expansion. Contradictory postulates change the signature
and invalidate this exclusion.

For `--verify-closed`, [acceptance after loading](formal/ClosedDispatchSound.lean)
gives an [indexed derivation](formal/IndexedDerivation.lean) for the caller
and [excludes the expanded empty type](formal/ClosedDerivation.lean) from
its goal and globals. In a refinement this caller is the packaged action.
A corresponding theorem for the full Rust kernel remains open. The
[bounded generator](tests/consistency.py) searches for counterexamples.

[The Twelf target](TWELF.md) extends these obligations to open
derivations. A mode states which arguments a relation must produce.
A world describes admissible contexts. Each successful output must
meet its own resource contract. The [preservation example](TWELF.md#preservation-under-a-repeated-block)
admits mixed linear and reusable typing hypotheses and licensed local
evaluation results. It still requires a generic block for a fresh
lambda binder. [Typed rule trees](formal/Totality.lean) have a totality
theorem and an executable STLC instance. [Ground replay](TWELF.md#ground-replay-with-several-inputs)
handles several inputs of a common free sort, including lexicographic
calls that consume earlier answers. [Dependent ground replay](TWELF.md#indexed-answers-as-inputs)
can feed an indexed answer into a later premise even when the callee
permutes distinct first-order sorts. It checks each child at its own
indices and retains erased constructor arguments in the printed proof.
[Application charges](formal/MixedUsage.lean) follow the checked
telescopes of the printed proof, answer and query. On checked canonical
requests [the interpreter](formal/MixedReplay.lean) gives the first
matching proof in declaration order or an explicit budget shortfall.
To justify totality directly from a signature, tie each matrix to its
source clause and extend this closed resource law to live assumptions
in open worlds.

### 2. Stabilize explicit evidence

The [LF kernel](src/core/lf.rs) checks explicit terms after elaboration.
[Normalization by evaluation](src/core/nbe.rs) uses indices in syntax and
levels for rigid values. [Data declarations](examples/data.no) generate
one-layer handlers. [Tensor](examples/tensor.no) demonstrates a witness
paired with linear refutation evidence. A term of `not A` can participate
in a cut. A function `A -> void` alone does not supply that evidence.

The [standalone LF checker](src/verify.rs) builds independently of the
solver. [Library loading](src/core/library.rs) checks bundled declarations
against the primitive kernel. An [explicit graph](LF.md#replaying-compiled-lf-evidence)
records the term, goal and transitive dependencies. Replay checks the
source and imports again, then checks the explicit proof directly.
For the [supported fragment](BACKEND.md#fixed-width-events),
[Lean replay](formal/EventUsage.lean) derives a scoped, typed reading
of the decoded graph and its exact resource use from the rows. The
arithmetic planner still annotates the graph to build its equations.
Next prove agreement with Rust parsing, elaboration and traversal,
including after [import revisions](LF.md#revising-imports). Keep parameter
inference, hole filling, renaming and branch heuristics outside the
trusted core.

**Exit test.** Replay [transpose](examples/transpose.no), [tensor](examples/tensor.no)
and a typed Sudoku certificate in a fresh process without invoking synthesis.
Change a binder grade, an imported declaration, a constructor or a public
clue and check the result. The [vector tests](tests/vector_law.py) include
well-typed graphs outside the scope of the
[element-order theorem](LF.md#element-order-in-transpose).

### 3. Make search resumable and incremental

Keep [time to the first correct answer](benchmarks/README.md) visible
while changing the solver. Compare No revisions on the same runner,
separating process startup from repeated queries. Track failures alongside
timings. For weekly comparisons, pin a known revision with the manual
workflow’s `baseline` input. Compare with Twelf and zkFOL where the
queries and answer checks agree, recording setup costs separately.

[The frontier](src/frontier.rs) samples surviving dyadic intervals by
their mass. The [scheduler](src/decoder.rs) can back up locally, restart
at the root or mutate a recorded random choice. Keep the random tape and
frontier separate from deterministic observations. Different addresses
can describe the same derivation. Different derivations can return the
same value.

[`--draw-answers`](RELATIONS.md#drawing-distinct-scalar-answers) groups
checked successes by their typed ground arguments in source order.
Four paths returning `p 1` and one returning `p 2` give two equally
likely first answers under the fair-bit model. A [depth-first walk](PERFORMANCE.md#collecting-checked-support)
can fill the table for a single bounded arithmetic definition.
Traced and weighted runs use the interval decoder. Both exhaust their
search before drawing without replacement from the same sorted keys.
Unresolved branches block the draw. [Direct ranking](RELATIONS.md#independent-polynomial-components)
also handles several independent roots with affine or quadratic
dependents. The first varying public coordinate of each component
orders its surviving values. [Two roots, one plan](PROOFS.md#two-roots-one-plan)
connects ordinary and ranked witnesses to the same arithmetic checker.
An ambiguous public square can force a return to search. A failed
[Lean enumeration](formal/README.md#enumerating-bounded-scalar-answers)
leaves the support unknown.

Can we draw earlier? [Lean's sparse shuffle](formal/AnswerShuffle.lean)
gives each remaining key the same chance after any feasible prefix,
given uniform slot choices and exact membership. For a [bounded signed
plan](formal/SignedSupport.lean), test each private completion at the
chosen width. If the first witness overflows, another may still justify
the key. [Private rank probes](formal/AnswerProbe.lean) preserve a
pending key across suspensions. A checked hit determines the first
answer for all completions of the same slot prefix. The
[Rust experiment](PERFORMANCE.md#probing-the-first-answer) measures
when probing saves a census. [Cursor accounting](formal/DrawCursor.lean)
now covers the global row allowance, saved branch and private offset,
and retries after a checker error. For [one correlated group](formal/AffineCursor.lean),
the generated cursor recovers an original private row at each hit.
Changing the clause order can change that row while leaving the
visible draw unchanged. The [general cursor law](formal/DrawSemantics.lean)
specifies exactly what the row evaluator must establish. Relate the
Rust replies to the LF semantics.

[Numeric selection](formal/NumericLanes.lean) interleaves correlated
offsets without enumerating their integer ranges. [Reindexing the cursor](formal/NumericCursor.lean)
preserves the private witness and puts candidates in numeric tuple order.
[Checked row formulas](formal/DenseLanes.lean) can certify an original
private completion for every candidate rank. An endpoint proposal
must pass every guard on its entire interval. A [conditional replay bound](formal/SignEnvelope.lean)
tests sign changes of public and private fields. [Ordered replay traces](formal/ReplayTrace.lean)
derive the charge comparison for a fixed evidence shape. Across
[separated runs](formal/RunEnvelope.lean) of one affine row, probing
the first legal point of each sign change needs only agreement within
the same sign pattern. For a [single affine class](formal/AffineLine.lean),
the first varying public field determines whether numeric selection
reads those roots forward or backward. For affine comparisons,
[checking the extrema and excluded roots](formal/AffineEndpoints.lean)
is equivalent to checking the source at every surviving value. The
[Rust audit](tests/bench/answer_trace.rs) compares actual tick sites by
phase. The [production path](src/solver/line.rs) also tracks the decimal
width of each hidden input. For example, two positive inputs summing
to 201 both require three digits only at (100,101) and (101,100).
Sign probes alone miss that peak. The [fixed `decide` model](formal/ScalarTrial.lean)
derives ordered visits through key extraction. [Independent components](formal/ReplayBudget.lean)
allow local maxima to be combined into a legal joint witness.
A [private component](formal/PrivateComponent.lean) with a unique
surviving rank contributes fixed operands at their original positions.
The [constructor test](src/solver/private_spine.no) combines a hidden
implicit, a reflected alias and an interior input-width peak.
Establish agreement with the Rust reader on every eligible declaration,
including its original argument spine. The measured phase comparisons
cover particular sources.

Use a database interface for semantic reads. [Auth](https://github.com/ekmett/auth/blob/50cf909aa2743ac7647074a350593e734a416065/src/auth.ccm#L61-L166)
distinguishes a resident object from a verified opening. In
[Keep](https://github.com/ekmett/keep/blob/d1edf66f47ff8cd58b2531a90c427b4ddbc2f685/src/Control/Keep/Internal.hs#L182-L201)
a checkpoint provides both an answer and a path to its subcomputation.
[Salsa](https://salsa-rs.github.io/salsa/reference/algorithm.html) supplies
the missing rule for changing inputs. If a dependency changes but a query
recomputes to the same value, keep its old change revision and update the
dependency list. Independent children can replay in parallel. A parent
may consume a proposed result before validation, but the final decision
waits for every link. No dependency can be justified by a cycle of guesses.

The [checkpoint cache](src/checkpoint.rs) restores a complete solver
state at the first changed semantic edge. The [support queries](src/db.rs)
track finite domains inside permutation groups. [Dynamic replay](formal/DynamicReplay.lean)
proves agreement with a cold scan across edits, even when an unchanged
answer depends on a different set of cells.
The four-by-four Sudoku regression used 133,504 cold solver steps and
34,262 with both caches, yielding identical seeded intervals. A solver
step counts a goal-processing iteration. It excludes copying and memo
maintenance, so these counts alone cannot establish a wall-time speedup.

The cache budgets about 4 MiB on a 64-bit host for the checkpoint tree.
It charges copied names and argument lists, proof spines, reserved choice
and node storage, and an estimate for sparse child maps. Large immutable
clause calls and atoms can use their [template and heap offset](src/checkpoint/snapshot.rs)
until restoration. Allocator overhead, live search, the shared program,
query plans, integer pool and support database are outside this estimate.
After a refused save the walk still decodes every choice. It can reuse
earlier checkpoints, but cannot attach a descendant across the missing
edge. Recomputing a suffix can consume more steps under a tight limit.

How cheaply can we rule out a region of the search space? The
[affine solver](RELATIONS.md#sharing-integer-coordinates) uses
union-find to reduce dimension exactly. A link `x = ±r + b` lets us
transfer bounds and exclusions on `x` to `r` and recover `x` from `r`.
[Observers](PERFORMANCE.md#signed-affine-observers) must still see
changes in the coordinates they originally read. Keep the
[incidence graph](RELATIONS.md#choosing-a-separator) of the original
wires and constraints alongside the forest. It tells us which parts
become independent once we fix a shared value.

In [overlap](examples/overlap.no), lane reversal gives `w = 3 − v`.
Fixing the address `s` separates the two views. Run
`no --separator 16 2 examples/overlap.no` to search at that boundary.
Address 8 lies in both address intervals. The second view starts at 3,
so its lane would have to be `(8 − 3) mod 8 = 5`, outside the range
0 through 3. The residue check rules it out before we try any tile.

[Abstract interpretation](RELATIONS.md#searching-through-a-shared-coordinate)
gives an upper bound on the set of reachable addresses. Every solution
survives. The filters can also admit addresses that no pair of tiles
shares. To exclude an address, one side must rule out every private
completion under the assumptions it uses. A failed guess or an
exhausted budget leaves the remaining choices open.
We can [reuse a deduction](RELATIONS.md#reusing-projections-across-cases)
while the original constraints and the pins it read still agree.
To accept an answer we [join](formal/ComponentRows.lean) the
[local solutions](formal/ComponentTraversal.lean) at a common address
and check each witness in its original coordinates. Several witnesses
can give the same answer.

Choosing when to move an individual component to a stronger abstract
domain remains experimental. Compare the work a tighter bound saves
on later searches with its cost to derive, maintain and undo. When a
small boundary separates large components, trying its values directly
may cost less than propagating stronger bounds across the whole problem.

**Exit test.** Compare cold and incremental replay under a fixed policy.
With the same random draws and sufficient fuel, require identical
evidence and live intervals. Across different policies compare complete
witnesses in the original coordinates and apply the same duplicate rule.
Measure work along a long common prefix, after divergence with a common
suffix, and under a changed propagator. Test dynamic read sets separately
from the current fixed gate inputs. Count skipped computations and bytes
copied as well as elapsed time.

### 4. Build the general checker and the integer bridge

Follow the [backend design](BACKEND.md). Freeze a bounded integer record
before choosing the characteristic. The first pass also records exactly
which comparison, address or constructor was selected. Translate true
integer obligations to range and carry checks. Extend the reverse sweep
from openings to constraint evaluation. The language's contrapositive
transformation has a separate cut law.

For columns `X` and `Y` of degree below `n`, let `P` interpolate the row
products on `n` roots of unity. Then `XY = P + (Tⁿ − 1)D`. The correction
disappears on those roots but contributes to the quotient.
[ProductCut.streamed](formal/ProductCut.lean) derives the quotient
and composition degree bounds from successful compact replay in either
layout under the field and domain hypotheses.

The [arithmetic proof chain](formal/README.md#from-scalar-clauses-to-arithmetic-gates)
now covers resolved clauses through exact checking and the full-domain
trace bound. The [sampled verifier](PROOFS.md#checking-the-link-to-the-plan)
checks a commitment to the five columns against the complete record at
an outside point. Keep the [compiled Lean checker](formal/Record.lean)
as an independent reference.

The next steps connect these checks to the source judgment.

- **Checking.** A [public graph](BACKEND.md#proving-typing-and-linear-usage)
  fixes the term and the lexical reads in its typing and usage equations.
  For a [linear application](BACKEND.md#linear-applications-from-the-source-alone),
  the source alone fixes the plan. The opening chooses a binder of the
  required type for each argument. For [indexed applications](examples/route.no)
  with a fixed tree, each additive arm checks its own permutation.
  Grouping reads by type lets one sum per group enforce exact use.
  [Alternative declarations](BACKEND.md#choosing-a-declaration) can
  reorder their premises. [Different application trees](BACKEND.md#sharing-inputs-across-different-application-trees)
  can share a permutation when their linear leaves agree with multiplicity.
  For an [ordinary generated case](BACKEND.md#planning-an-ordinary-generated-case),
  the goal can determine the result type and an exposed subject can
  determine the erased family parameters. The planner can [open a
  polymorphic method](BACKEND.md#opening-a-polymorphic-method) while
  preserving every address needed by its siblings.
  For [dependent cases](BACKEND.md#inferring-a-dependent-case-motive),
  distinct natural variables in the subject let the planner abstract
  the goal and check the handler fibers. Each projected slot comes
  from a source-generated product and requires a subject-independent
  motive. [Induction handlers](BACKEND.md#reusable-operands-and-induction)
  can use fresh linear hypotheses while their shared bundle consumes
  no ambient linear inputs. With a disclosed opening, `--link-events`
  checks the supplied graph and `--link-spine` checks inhabitation.
  Both check every integer equation. Changing the order of alternatives
  can change which term the opening represents even with the same plan.
  [`--verify-gold-spine`](SOUNDNESS.md#lf-inhabitation-from-the-source-alone)
  rebuilds the plan from public sources. Declaration-only goals are
  relative to the globals. For [derived goals](formal/ModuleDeclarations.lean)
  Lean checks the data and definitions in declaration order.
  The verdict leaves the choice of term open. A planning failure
  settles nothing about inhabitation.
  A [family argument](BACKEND.md#inferring-a-family-argument-from-a-premise)
  can occur between other operands when independent inputs fix its
  formal indices. [Several families](BACKEND.md#checking-interacting-family-arguments)
  can share observations from one typed input. When unary markers
  expose every index, [one application plan](BACKEND.md#permuting-erased-indices)
  covers whole classes of orders, including overlaps and repeated
  observations with an available producer. Different tuples can share
  a body when their changing marker classes leave the payload invariant.
  A renaming between two rigid observations can determine a connected
  path or cycle, even when one observation merges two names. The
  planner preserves its legal rotations and the independent exchanges
  of the remaining names. Complete observations let the planner
  exchange disjoint components with matching ordered marker profiles
  and rotate each cycle independently. Each observed path can
  supply missing edges forced at every viable start. One partial
  placement suffices when the remaining slots cannot affect either
  observed type. Several partial paths can jointly determine
  the payload. Removing starts that lack a partner in another row
  can expose fixed, disjoint losses even when two pins block the
  same start. For uneven numbers of survivors, bounded prefix counts
  rank the compatible placements. Sharing equivalent suffixes could
  cover larger instances where the product of row sizes overstates
  the work.
  Conversion and inference without an independent index observation
  remain open.
- **Class functions.** A method reference alone says little about
  behavior. The [barrier example](LF.md#one-function-for-both-barrier-positions)
  asks one function to restore both positions. In the supported
  finite fragment, [each checked assignment](formal/RefinedModel.lean)
  determines a total function on the constructors. Two witnesses may
  disagree on unlisted inputs. Extend this link to richer data while
  retaining the [checks on shared calls](tests/gold_spine.py).
- **Projection.** The [reverse pass](formal/WireOpening.lean) reduces
  the residual data columns to [three requests](BACKEND.md#three-requests-on-the-integer-opening)
  on retained bytes. The [two-stage proof](SOUNDNESS.md#linked-goldilocks-trial)
  checks all three against the same bit columns committed before prime
  selection. The [Lean bound](SOUNDNESS.md#raw-byte-observers) covers
  adaptive submissions on a fixed statement in a finite ideal model.
  The [source checks](tests/gold_relation.py) exercise agreement with
  Rust. Proving that agreement and justifying concrete transcript
  assumptions remain open.

**Exit test.** Change one address, branch guard, carry, reduction, lookup
multiplicity or field challenge. Require rejection. Account for all
sources of error and state the verifier's dependence on signature size,
trace length and number of pieces. Polylogarithmic verification of a
general LF computation remains a target.

### 5. Place work on the right hardware

The [hybrid prover benchmark](PERFORMANCE.md#residual-proofs-on-cpu-and-gpu)
offloads interpolation, coset shift and evaluation of five columns to CUDA.
Keeping them resident through composition reduced the largest warm native
run from 147 to 107 ms, including an extra 2 MiB download. Device setup
alone took 119–124 ms. The CPU still reads all five columns for commitment,
opens them by reverse replay and handles FRI. Each proof must match the
CPU reference byte for byte and pass the linked and sampled CPU verifiers.

**Exit test.** Compare the complete prover with more work kept resident,
including [replay from tape inputs](PERFORMANCE.md#running-the-tape-on-the-gpu).
Retain the same verification checks and measure cold and warm latency,
round-trip traffic and peak memory separately.

### 6. State a separate hiding theorem

Keep disclosed openings and cut values public. For the experimental
`padded` writer, Lean now compares [adaptive releases](SOUNDNESS.md#repeated-attempts-on-one-plan)
with a witness-free byte simulator. Fix one public statement, caller
and attempt cap before sampling. The policy can choose a different
eligible witness after each public history. The comparison includes
the visible calls, proofs, refusals, verdicts and stopping behavior.
It assumes independent uniform tapes and a sufficiently large common
finite ideal oracle. Both CLI modes can disclose witness information.

The [padding experiment](PROOFS.md#padding-experiment) checks the row layout and quotient identity.
Padding and blinding have different jobs. Repeating a legal transition
fills the unused part of a radix-two domain without adding entropy. One
[standard technique](https://dev.risczero.com/proof-system/stark-by-hand)
reserves random rows and gates the execution constraints off these rows.
Choose the number of blinding rows before rounding up. Enforce the last
real state, control the transition into the random region, include all
shifted openings and check the degree and FRI budgets. Masking by a random
multiple of the trace vanishing polynomial is another design with its own
degree cost. In either design, opening a whole cut value in public defeats
hiding of that value. Cache deterministic work separately from fresh masks.

[The fixed-observation simulator](formal/PaddingMask.lean) proves the
surjectivity premise of the [mask translation lemma](formal/Mask.lean)
for the reserved-row layout. Fix the domain split, field, selectors,
challenges and an ordered list of off-domain evaluation points
independently of the private data and coins. Include any shifted or
opposite locations in that list.
With at least one reserved row per distinct point, a simulator can put
zeroes in the active data columns and use fresh independent uniform
coins for the three data cells of each reserved row. Lean proves equal
counts for the resulting five-column views under complete finite
enumeration. Repeated points yield the same value each time.

The [adaptive extension](formal/AdaptiveMask.lean) allows a public
observer to choose each new point from the earlier points and replies.
Only the distinct points on one run must fit the reserve. For example,
two reserved rows allow a first query at one point and a second at
either of two others depending on the first reply. The simulator uses
the same observer and fresh coins. It matches the joint counts of
the point sequence, the replies and the stopping length.

An exactly full domain has no reserved rows, so the observer receives
no samples in that experiment. Reserving for any sample at that
boundary at least doubles the padded size.

**Exit test.** Exercise [repeated nonces, refusals and early stops](formal/SimulationBatchCases.lean).
Account for the cost of preparing all attempts even when the caller
stops early. Extend the observation model to timing and implementation
leakage. Concrete hash and randomness assumptions still need independent
justification.

### 7. Formalize the connected path

The [Lean specifications](formal/README.md) connect decoded statements,
bounded records and column openings. A [shared allocator](formal/FreeList.lean)
uses the minimum number of slots at a fixed order for both
[integer replay](formal/ExactAllocation.lean) and [field projection](formal/FieldAllocation.lean).
The [compact reader](formal/RecordBytes.lean) reconstructs the full
little-endian assignment. Given a matching pin, [prepared projection](formal/PreparedProjection.lean)
agrees with a fresh compact sweep for every row consumer in either layout.
Prove that the Rust implementations refine these models and connect the
results to the kernel via checked quotation and arithmetic semantics.
[Auth's Lean replay proof](https://github.com/ekmett/auth/blob/50cf909aa2743ac7647074a350593e734a416065/lean/AuthReplay.lean#L46-L96)
is a useful model for separating representation and binding assumptions.
The [resuming machine](LF.md#resuming-an-interrupted-caller) now saves the
outstanding load, segment suffix, next caller cursor and unspent command
budget. The checked law in No gives the same checkpoint as replay from
the start under any increase of the three horizons. The resulting observations
agree with direct source evaluation of a compiled expression.
The [native session](runtime/src/lib.rs) exposes typed pauses and
optional callback observation. The [compiler bridge](tests/resumption/compiler.rs)
compares emitted instructions and ordered reads with the No definitions,
then checks the resulting session against direct source evaluation on
open expressions, faults and interruptions inside issued segments.
[Bounded preparation](LF.md#bounding-a-shared-expression) counts every
use of shared syntax while retaining just the current path for execution.
The same replay checks cover materialized and incremental sessions.
No proves the [instruction count](examples/compile_size.no) including
the continuation and the [stack peak](examples/compile_peak.no) of a
compiled expression, bounding the stack at any blocked load.
The [program counter law](LF.md#resuming-at-a-program-counter)
connects aligned slices of immutable instruction storage to the checked
caller and suffix semantics for arbitrary programs. The [pulse scan
law](LF.md#scanning-only-new-pulses) shows that retrying just the unread
interval for an outstanding request preserves the checkpoint, including
on repeated visits to a cursor. [Native log replay](LF.md#checking-native-probe-logs)
checks each observed pulse, the first unread offset and the checkpoint.
The [single-pulse law](examples/probe_window.no) proves that each probe
preserves the result of finishing the remaining scan. This connects
any accepted log to the uninstrumented window transition, and a chain
of advances to fresh execution. The [totality proof](LF.md#bounding-the-number-of-provider-calls)
constructs a finite accepted log for any checkpoint and bounds the
pulse and callback counts of all accepted logs. The [history and
partition laws](LF.md#sharing-read-histories-across-advances) recover
the exact logical callbacks from shared prefixes and show that splitting
a run preserves their order. The [absolute update law](LF.md#checking-absolute-session-updates)
handles arbitrary requests to a fixed provider, including unchanged
windows and atomic rejection of a decrease. [Fresh source evaluation](tests/resumption/fresh.rs)
checks the Rust session on generated schedules. A general Rust
refinement still needs to relate each iterator step and mutation of the
stack, command budget and saved boundary to the checked transition,
including the first unread pulse derived from that boundary and the
exact calls observed by the client.

## Reproduction

| Question | Starting point |
| --- | --- |
| What does the language check? | [LF guide](LF.md) and [protocol tests](tests/lsp.py) |
| Did a search strategy change the accepted statement? | [Replay mutations](tests/replay.py) and [interval checks](tests/decoder.py) |
| Can two valid pieces be joined incorrectly? | [Tile tests](tests/tiles.py) |
| Does replay save work or time? | [Gate replay](proof/examples/replay.rs) and [worker scaling](proof/bench/tiles.py) |
| When does a reverse sweep save space over streaming the rows? | [Shared tape and streaming comparison](PROOFS.md#affine-tape-experiment) |
| Is the useful GPU quantity a matrix or a tape? | [Compressed GPU experiment](proof/bench/compressed.cu) |
| What is proved today? | [Proof boundaries](PROOFS.md) |
