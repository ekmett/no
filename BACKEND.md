# A general proof checker for No

This is a design for the next backend. [PROOFS.md](PROOFS.md) lists the
statements the current executable accepts.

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

## Fixed-width events

The [term AIR](proof/src/search/term.rs) has a column per atom and arrow,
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
   evaluate constraints, commit and run the low-degree protocol. Masking
   and private witness handling require an additional design.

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
`transpose.no` is the first larger target once dependent conversion works.

[Measurements](PERFORMANCE.md) separate arithmetic replay from the field
transforms. Neither microbenchmark is a proof of general LF checking.
