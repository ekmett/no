# Checked specifications

Run `./formal/check.sh` from the repository root with Lean 4.24.0,
Bash and Python 3. The checker uses the standard library, promotes
warnings to errors and audits the axioms printed for the principal
theorems against `propext`, `Classical.choice` and `Quot.sound`.

Run `lake build` in this directory to compile all specifications together.

[Kernel.lean](Kernel.lean) models the [eliminator result sorts](../LF.md#eliminator-result-sorts).
It abstracts over context lookup, substitution, normalization, handler
typing and resource use. It proves the sort boundary for this model.
Proving consistency and correspondence with the executable checker
remains open.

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
turning a function to `Void` into first-class refutation evidence.
Dependent families, indexed data, quotients, normalization, resource
accounting and the executable checker remain outside this theorem.

[Usage.lean](Usage.lean) projects the resource side of a derivation onto
linear reads, sequencing, additive choice, binders and argument checks.
Every flow has at least one path. An accepting run removes precisely the
units used along any path. Consequently the two branches of an accepted
choice consume equal resources, and a live linear binder is used exactly
once. The model ignores occurrences inside erased arguments and checks
unrestricted arguments with an empty outer budget. It assumes a well-scoped
projection onto linear slots. Relating these slots to the checker's stable
levels and integrating this model with `Has` are open obligations.

After building No, run `python3 tests/usage.py target/release/no` from
the repository root. [UsageCases.lean](UsageCases.lean) enumerates 2,862
well-scoped expressions with up to three internal operations under an
outer linear binder. It emits each as No source with the model's verdict.
The [test](../tests/usage.py) compares ordinary checking and untrusted
certificate replay. A parse error or unrelated rejection fails the test.
For a separate Rattle host, run `lake build Usage` and
`lake env lean --run UsageCases.lean` in this directory and supply the
second command's output to `python3 tests/usage.py bazel-bin/no --stdin`.

| Theorem | Statement | Implementation to compare |
| --- | --- | --- |
| [No.Kernel.target_sort](Kernel.lean) | A result is an object type or comes from application of a kinded product. | [Checker](../src/lf.rs) and [generated products](../src/data.rs) |
| [No.Kernel.no_large_elimination](Kernel.lean) | In either phase, no modeled rule other than application can return `type` itself. | [Replay tests](../tests/replay.py) |
| [No.Core.Has.substTy](Core.lean) | Simultaneous type substitution preserves typing under impredicative binders. | [Type parameters](../LF.md#eliminator-result-sorts) |
| [No.Core.Has.weaken and Has.subst](Core.lean) | Term weakening and capture-avoiding substitution preserve typing. | [Kernel rewriting](../src/lf.rs) |
| [No.Core.unpack_hide](Core.lean) | With the typing premises of a hidden package and handler, the unpack and its principal reduct have the same outer result type. | [Small projection](../tests/lf.py) |
| [No.Core.Has.sound](Core.lean) | Every derivation in a valid context has a true interpretation. In particular there are no closed inhabitants of `Void` or `LT 1 0`. | [Negative tests](../tests/consistency.py) and [positive examples](../tests/lf.py) |
| [No.Usage.balance, binder_once and agree](Usage.lean) | All paths of an accepted flow have the same counts, with one use per discharged linear binder. | [Residual checking](../src/lf.rs) |
| [No.Projection.residual_bound](Projection.lean) | Bounded unsigned wires give signed equality, sum and product residuals of the stated sizes. | [Projection bounds](../SOUNDNESS.md) |
| [No.Projection.no_nat_count](Projection.lean) | At most ⌊(B−1)/253⌋ pairwise coprime divisors of a positive integer below 2^B can each be at least 2^253. | [Prime selection](../proof/src/variable.rs) |
| [No.column_link](Link.lean) | Low-bit-first multilinear folding, scaled by the product of the denominators, equals the Horner fingerprint of the first 2^depth values. The challenge lies outside the subgroup. | [Column link](../proof/src/link.rs) |
| [No.incremental](Replay.lean) | Reuse of previously checked gates is valid if every read, including the recorded output, agrees and all other gates are checked. | [Revision checking](../proof/src/record.rs) |
| [No.independent](Replay.lean) | For one immutable assignment, checking two gate lists separately is equivalent to checking their concatenation. | [Parallel scheduler](../proof/src/record.rs) |
| [No.glue](Replay.lean) | A cover by valid tiles yields a global assignment if all observations of each wire agree with its owner. | [Public boundaries](../proof/src/tiles.rs) |
| [No.project](Replay.lean) | Exact gate satisfaction implies projected satisfaction under operations preserving addition and multiplication. Order and disequality remain exact. | [Runtime field](../proof/src/variable.rs) |
| [No.agrees_on_trace](Mask.lean) | A vanishing-polynomial mask preserves every point where the vanishing factor is zero. | Alternative masking design |
| [No.mask_translation](Mask.lean) | If a fixed linear observation map on masks is onto and all observed vanishing factors are nonzero, a bijection of mask choices makes any two data vectors agree on those observations. | Conditional hiding lemma |
| [No.fold_pair](Mask.lean) | The even/odd fold at a nonzero point agrees with the two-point formula in odd characteristic. | [Full fold audit](../proof/src/fold.rs) |

The masking lemma assumes surjectivity. It does not establish that assumption
for the actual set of STARK queries, prove adaptive transcript hiding or
cover the digest of the initial integer record. Its vanishing-polynomial
construction is distinct from reserving random trace rows.

These statements concern abstract values, gate lists and fields. A concrete
refinement proof would also have to account for parsing, finite word widths,
constant binding, wire allocation, partition coverage, the Montgomery
implementation and evaluation of the actual machine code. The cryptographic
claims about commitments, linkage, Fiat–Shamir, masking and FRI are separate.
No theorem here infers integer equality from equality in one field.
