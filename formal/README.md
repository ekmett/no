# Checked specifications

Use Lean 4.24.0 with its standard library. From this directory run

```sh
lean -DwarningAsError=true Link.lean
lean -DwarningAsError=true Replay.lean
```

Each file prints the axioms for its principal theorems. With the pinned
toolchain these are `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement | Implementation to compare |
| --- | --- | --- |
| [No.column_link](Link.lean) | Low-bit-first multilinear folding, scaled by the product of the denominators, equals the Horner fingerprint of the first 2^depth values. The challenge lies outside the subgroup. | [Column link](../proof/src/link.rs) |
| [No.incremental](Replay.lean) | Reuse of previously checked gates is valid if every read, including the recorded output, agrees and all other gates are checked. | [Revision checking](../proof/src/record.rs) |
| [No.independent](Replay.lean) | For one immutable assignment, checking two gate lists separately is equivalent to checking their concatenation. | [Parallel scheduler](../proof/src/record.rs) |
| [No.glue](Replay.lean) | A cover by valid tiles yields a global assignment if all observations of each wire agree with its owner. | [Public boundaries](../proof/src/tiles.rs) |
| [No.project](Replay.lean) | Exact gate satisfaction implies projected satisfaction under operations preserving addition and multiplication. Order and disequality remain exact. | [Runtime field](../proof/src/variable.rs) |

These statements concern abstract values, gate lists and fields. A concrete
refinement proof would also have to account for parsing, finite word widths,
constant binding, wire allocation, partition coverage, the Montgomery
implementation and evaluation of the actual machine code. The cryptographic
claims about commitments, linkage, Fiat–Shamir, masking and FRI are separate.
No theorem here infers integer equality from equality in one field.
