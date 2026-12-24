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

| Theorem | Statement | Implementation to compare |
| --- | --- | --- |
| [No.Kernel.target_sort](Kernel.lean) | A result is an object type or comes from application of a kinded product. | [Checker](../src/lf.rs) and [generated products](../src/data.rs) |
| [No.Kernel.no_large_elimination](Kernel.lean) | In either phase, no modeled rule other than application can return `type` itself. | [Replay tests](../tests/replay.py) |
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
