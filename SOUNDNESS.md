# Soundness of late integer projection

**Claim under study.** Fix a public statement and one bounded integer
assignment before drawing the characteristic. If that assignment violates
an integer equation, how often can *all* its reductions hold?

## What each verifier checks

Pin the root independently and, for either FRI check, also pin the
statement. The [`no-replay` commands](proof/src/replay.rs) check different
claims. Linking the plan to an LF source judgment is a separate step.

| Command | What acceptance establishes |
| --- | --- |
| `--verify-exact` | The disclosed opening matches the pin and satisfies every bounded integer gate. |
| `--verify-fri` | The sampled composition, folds and terminal value pass. The pin seeds the transcript. The command reads no plan or integer opening. |
| `--verify-projection` | The FRI checks pass, the opening matches the pin and all five outside evaluations agree with the projected plan rows. |

For linked projection with `$values`, the verifier checks side comparisons
and omitted definitions exactly. Retained ring gates rely on sampled
field checks. With `$boundary`, reconstruction also checks every integer
gate exactly. Both opening formats disclose the assignment.

**For Gold proofs, fix the original statement and mode.** The
[plan selector](#selecting-the-effective-plan) determines the arithmetic
plan the packet reader checks. For a false claim, the
[raw observer bound](#raw-byte-observers) covers acceptance of **any
file** submitted by a finite adaptive byte observer in the ideal
stream model. The proofs apply to the Lean programs. Rust agreement
is tested separately.

[GoldAdmission.verify_iff](formal/GoldAdmissionSound.lean) relates the original
plan and any unmarked [natural](formal/GoldRelation.lean) or
[signed](formal/GoldSigned.lean) query to the effective reader. [PublicAdmission](formal/PublicAdmissionSound.lean)
covers a supplied public case. These are existence claims.

To check a **particular answer**, `--verify-exact-relation` and
`--verify-exact-signed` [derive the ground judgment](formal/NativeExact.lean)
from disclosed integers checked against the pin.

The [native projection experiment](#finite-ideal-experiment-for-every-driver)
covers adaptive submissions with disclosed integer openings.

## What has to be fixed

1. The verifier fixes the version, plan bytes, wiring, constants, widths,
   public inputs, relation and limits. The prover commits to a canonical,
   in-range vector of integers, including intermediate outputs, branch
   selectors and any integer slack. A typed reconstruction rule can fix
   omitted values if the public plan and committed inputs uniquely
   determine every bounded wire.
2. Derive a prime `q` from that commitment. Reject if sampling exhausts its
   budget. Prove that the trace checked over this field is the reduction
   of the committed integers in the prescribed order.
3. Bind the field column before drawing the column challenge. Enforce the
   gate equations on those same cells and enforce the range and non-ring
   obligations. Include all auxiliary challenges in the transcript in
   dependency order.

For the counting argument, the statement and integer vector must be fixed
**before the first relevant sampler query**. A proof using commitments
needs an extraction or prior-fixing argument for this step. A digest
alone gives no such theorem. Choosing the characteristic after computing a
witness privately is insufficient if the prover can still change the record.

[Encoding.lean](formal/Encoding.lean) proves that for a fixed plan,
32-byte nonce length and bounded prepared records, equality of the
preimage bytes implies identical nonces, wire vectors and input
assignments. This excludes ambiguity from decimal spelling or wire
boundaries. It concerns the bytes before hashing. Binding an actual
digest and establishing prior knowledge of an opening are separate.

[The opening commands](PROOFS.md#commit-project-and-verify-one-revision)
use the same commitment input for a full record and its
[compact encoding](PROOFS.md#compact-integer-openings). For a fixed plan
the verifier derives the omitted destinations, replays their definitions
in dependency order, checks every bound and equation, and hashes the
recovered wires in their original order. The compact line contains no
prover-selected addresses. [AffineTape.lean](formal/AffineTape.lean)
establishes uniqueness of replay for an ordered region, and
[BoundaryPlan.lean](formal/BoundaryPlan.lean) proves the order for the
public selection algorithm. The opening reconstructs fresh products
of two witness values as well as affine definitions. `No.Boundary.products`
proves that every such multiplication stays in the residual trace.
[`No.Boundary.roundtrip`](formal/BoundaryText.lean)
shows that packing and reconstructing an accepted assignment recovers
its original inputs. This verifier still processes every wire. The
[Goldilocks verifier](#linked-goldilocks-trial) checks sampled openings
from both stages of a separate assignment proof.

### Prior fixation for a disclosed opening

[No.PriorFixation.bound](formal/PriorFixation.lean) uses a classical
ideal oracle log. The verifier fixes both the plan and its 32-byte
digest in advance. Include all adaptive reads, even discarded attempts
and verifier reads.
Let `D` and `C` bound the numbers of distinct digest inputs and distinct
candidate addresses on each path. An address includes the pin and the
32-bit counter. Repeated reads return the logged answer. An edit or
nonce change counts again whenever it produces unseen message bytes.

At every fresh digest read, assume each possible answer has conditional
probability at most `2^-256`. Charge a hit on any earlier digest output
or any pin already used in a candidate request. The probability of a
fixation failure is at most `(D*C + D*(D−1)/2) / 2^256`. This term needs
only consistency of the candidate answers.

Outside that exception, suppose the verifier recomputes a bounded
opening's digest and it matches a pin used for sampling. The unique
queried message for that pin already appears in the log strictly before
its first candidate request, at any counter. `Run.disclosed` recovers
the same nonce, wire values and inputs from that prefix and the public
plan, plan digest and pin. Recovery uses classical choice over the log.
It establishes neither efficient extraction nor prover knowledge.
Applying this to Rust still requires justifying the concrete hashes,
plan identity and coverage of every relevant read. The other stages
retain their own sampling assumptions.

### Field tables fixed by earlier Merkle queries

[No.MerklePrefix.bound](formal/MerklePrefix.lean) considers a classical
log of whole hash inputs, 32-byte answers and root declarations. Count
every distinct input, including arbitrary bytes, discarded work and
verifier calls. Replays copy the same answer. With at most `D` fresh
inputs and `R` declarations on any path, assume each answer has mass
at most `2^-256` conditional on the history at a fresh input. The
probability of an unsafe log is at most

```
(D*R + 3*D*(D−1)/2) / 2^256.
```

Charge each fresh answer for hitting a declared root, an earlier output
or either of the last two 32-byte blocks of an earlier input. Those
blocks cover the ordered children of a Merkle node and the raw root in
a residual trace commitment. Outside this event a digest required at
a declaration or by an earlier parent can only open to a message
already queried by then.

Fix the field, domain, layout and width. At the first declaration of
each root, follow logged parent inputs down to indexed leaves. Complete
unknown rows with zeros. This defines one table even if its completed
tree would hash differently. [NativeMerkle.observed](formal/NativeMerkle.lean)
proves that a successful [native Lean check](formal/NativeFri.lean)
gives the path observations on those tables. It uses the decoded claims,
fold roots, challenges and terminal scalar. The log must contain the
actual indexed leaf calls, ordered parent calls and any residual wrapper
call, with the verifier's 32-byte hash replies. `stable` shows later
log entries cannot change the tables.

The application must record the trace root before the first relevant
outside query and each scalar root before its fold query, including
earlier queries outside the verifier. The log theorem does not infer
this timing from proof order. [Integer fixation](#prior-fixation-for-a-disclosed-opening)
separately concerns the prepared assignment before prime sampling.
A joint application needs consistent histories and conditional laws
for both bounds, including shared hash reads and XOF prefixes. Once
both apply to the same experiment their error terms add by a union
bound. Concrete hash security and Rust correspondence remain external.

## Public bound for one assignment

Let `R_i` be signed integer residuals. Compute `B` from the statement
so that every permitted assignment has `|R_i| < 2^B`. For
[`NO-NAT-1`](proof/src/plan.rs) the header enforces a common wire width
`w` in multiples of 16 from 16 through 512. Each wire including a gate
output must be in `[0, 2^w)`. Take the maximum of the following exponents.

| Obligation | Residual | Exponent |
| --- | --- | ---: |
| Equality | `x - y` | `w` |
| Addition | `x + y - z` | `w + 1` |
| Multiplication | `x y - z` | `2w` |
| Order and disequality | Checked exactly in replay | 0 |

Run `no-replay --bounds PLAN T` to evaluate this bound from the public
plan for a positive root budget `T`. A plan with no ring equations has zero projection error. A deeper circuit
still has local bounds if each checkpoint has its own range proof. For
inlined expressions, propagate magnitude bounds through the actual
expression DAG. Recompute them after rewrites, including quantifier
expansion. A bit length reported by the prover cannot supply this premise.

Pick **one** nonzero residual `R` before sampling. Every prime accepting
the complete false assignment divides `|R|`. For `d` distinct such primes
at least `2^253`, their product divides `|R|`, hence

```
2^(253 d) ≤ product ≤ |R| < 2^B
d ≤ D(B) = floor((B - 1) / 253)       for B > 0
D(0) = 0
```

The [Lean proof](formal/Projection.lean) proves the local bounds and this
count for pairwise coprime divisors. There is no factor for the number of
gates. This reasoning needs all equations to hold together. Random
batching, spot checks or choosing between alternative witnesses after
sampling introduce separate obligations.

## From a full arithmetic trace to the bound

[Bridge.lean](formal/Bridge.lean) computes the maximum exponent over the
public gate list. It proves completeness and the converse counting result
for a column linked on every read, including outputs. In particular,
`No.Bridge.enough` establishes a deterministic sufficient condition.
More than `D(B)` pairwise coprime characteristics above the lower bound
that pass on the same record force the integer equations to hold. For
512-bit multiplication five suffice under these premises. This is an
alternative theorem. Linked projection uses one characteristic and the
[checks above](#what-each-verifier-checks).

[Air.lean](formal/Air.lean) composes that result with the five-column
trace. With n rows and each column of degree at most n−1, the expression

```
A(X) (x(X) + y(X) − z(X)) + M(X) (x(X) y(X) − z(X))
```

has degree at most 3(n−1). So does `(X^n − 1) Q(X)` when the quotient
has degree at most 2n−3. If the two agree at more than 3(n−1) distinct
points, [synthetic division](formal/Polynomial.lean) yields agreement
everywhere, hence zero constraint on the trace roots.

The full audit checks this tight quotient bound. The FRI component rounds
the exclusive bound up to `2n` so each round halves it exactly. In this
case the product has degree at most `3n−1` and agreement at `3n` distinct
points still suffices. The composed Lean theorem uses this second version.
It assumes a degree bound and does not infer one from a sampled FRI proof.
`No.Air.false_trace_count` uses the public lowering, including exact
side comparisons and padding with both selectors zero. It assumes
that the polynomial trace covers the prescribed rows, degrees are
established, the input is linked and the field implements the required
operations. The current full-data experiment evaluates all 4n points.
A sampled verifier must justify the replacement of that exhaustive check.

## Which probability is bounded?

For a prime set `P` and a sampler with maximum per-prime mass `μ`, a
single fixed bad assignment survives projection with probability at most
`min(1, D(B) μ)`. Uniform sampling gives `μ = 1/|P|`. For example,
a hypothetical uniform set of `2^117` primes with `B = 1024` gives
`4 / 2^117 = 2^-115`. Neither the size nor uniformity is established here.

The [implemented sampler](proof/src/field.rs) uses separate SHAKE256
inputs for counter values 0 through 99,999. Each 256-bit output supplies
an odd 126-bit `k` with its high bit set and an independent 128-bit
candidate witness `a`. There are exactly `2^124` equiprobable choices
of `k` in the classical random-oracle model. The map
`k ↦ q = k 2^128 + 1` is injective, and `2^253 < q < 2^254`.
The first `a ≥ 2` satisfying `a^((q-1)/2) = -1 mod q` wins. This is
[Proth's criterion](https://mathworld.wolfram.com/ProthPrime.html) since
`k < 2^128`. Reducing the exponent to 40 while keeping a 254-bit
modulus would invalidate that premise and require a different certificate.

[The Lean criterion](formal/Proth.lean) proves why acceptance suffices.
Every nontrivial divisor inherits a root of exact order 2^128. Its
distinct powers require at least that many residues. Two such factors
would make the candidate at least 2^256, contradicting its size.
[The executable model](formal/PrimeCheck.lean) verifies this condition
through the Montgomery arithmetic. [Candidate selection](formal/Candidates.lean)
proves that the reported pair is the first accepted pair of the supplied
stream. It assumes the external generation of that stream.

[The bit-mask proof](formal/CandidateMask.lean) splits each first word
into a 124-bit index and four discarded bits. Every combination has a
unique preimage. The modulus depends injectively on the index alone.
This accounts for the pre-test cardinality under the stated uniform-word
assumption. The [integration test](tests/late.py) supplies the entire
digest stream to the Lean checker and varies all four discarded bits.

The sampler draws **pairs**. Conditional on success, a prime's probability
is proportional to its count of passing witnesses in that short interval.
The count need not be exactly half. We can avoid both this distribution
question and a prime-density assumption by counting fresh candidate queries.

For at most `T` distinct queried commitment roots, each with at
most `A = 100000` candidate draws, a union bound gives

```
Pr[false assignment survives projection] ≤ min(1, T A D(B) / 2^124).
```

More precisely, use `Q D(B) / 2^124` for a bound `Q` on fresh candidate
queries including the verifier's draws. Count attempted roots, changes of
salt and discarded trials. A repeated query adds no draw. An adaptive
choice of the next fixed record is fine under the same conditional bound
for each fresh query. Use the maximum public `B` if statements vary.
This bounds acceptance **including the possibility of rejection**.
It does not condition on finding a prime. The number of attempts reported
by one lucky run cannot replace a prior query budget.

[No.FreshDraw.candidates](formal/FreshDraw.lean) checks this accounting
for the projection term of the sampled theorem below. It counts equally
likely random tapes. At each fresh query fix a prepared, rejected record
and assume each masked index occurs on at most a `1/2^124` fraction of
the tapes still possible at that history. A trial charges every
[certifiable](formal/Candidates.lean) modulus that is frequent for that
record, even if the particular witness would fail. The mask and the
distinct-modulus count give the local bound. For any event covered by
these trials, Lean proves
`2^124 · failing tapes ≤ Q · D · total tapes`, with the same caps Q and D
on every branch. This ideal law concerns the next index before testing.
It says nothing about the distribution conditioned on success.

| Example | D | Upper bound for one root |
| --- | ---: | ---: |
| 112-bit multiply | 0 | 0 |
| 256-bit multiply | 2 | `200000 / 2^124` |
| 512-bit multiply | 4 | `400000 / 2^124 < 2^-105` |
| `B = 2^25` | 132626 | approximately `2^-90.4` |

At `T = 2^20`, the 512-bit example gives about `2^-85.4`. A target of
100 bits for one root permits at most 167 bad primes, hence `B ≤ 42251`
with this cap. These are conservative bounds for the projection term.
Prime density still matters to runtime and the chance of honest rejection.

### Prospective repeated projection

The current command selects one characteristic. [MultiProjection.lean](formal/MultiProjection.lean)
studies a possible extension. Fix the whole bounded record and its pin
before the first relevant query. Fix k positive slots and a cap of A
candidate pairs per slot in advance. Use disjoint addresses
`(pin, slot, counter)` and determine all k characteristics before
committing any field trace. Each slot takes its first passing candidate
and rejects on exhaustion. Every slot must pass the linked modular
checks on the same integers, with exact omitted definitions in the
residual layout.

At each new pin, assume that each masked index has conditional mass at
most `1/2^124` after any history of earlier labelled replies, including
the witness words. The ideal table includes unused counters. Distinct
labels alone do not establish this law. With D given by the
[public first-failure bound](formal/FirstFailure.lean), the proof
charges at most `A D / 2^124` for the next slot on the tapes that passed
every earlier slot. It never conditions on finding a prime.

For at most T pins across the entire adaptive search,

```
Pr[any false record survives all k projections] ≤ min(1, T (A D / 2^124)^k).
```

Count each pin at first use, including retries with new nonces and
abandoned attempts. Reusing a pin reuses its fixed record and replies.
Choosing a favorable subset of slots after the draws falls outside this
bound. The product allows equal moduli in different slots. With the
additional rule that duplicates reject, k greater than D rules out
survival deterministically by the [distinct divisor argument](#public-bound-for-one-assignment).
Resampling duplicates would change the selection rule and needs separate
accounting. Only the projection term is amplified here. Commitment,
opening, low-degree and transcript errors retain their own obligations.

## Linking the arithmetic table

Choose the trace layout independently of the witness. The
[residual layout](PROOFS.md#standalone-fri-openings) removes exactly the
first-use affine definitions chosen by the public plan. The verifier
checks the omitted equations over the original bounded integers. It
also checks all original side comparisons. Each retained ring occurrence
keeps its order, including a later copy of a defining equation.

[Residual.lean](formal/Residual.lean) proves the split. Given the
omitted equations and a linked reduction on every original read, the
original modular checks hold exactly when the residual table is valid
and the side comparisons hold. An empty residual table uses two idle
rows. In that case all arithmetic obligations rest on the integer
checks. A planless `--verify-fri` call cannot establish this link.

For the reduced layout, take `n` below from the **residual** rows
after padding. Form new interpolants on that domain. The public table
commitment binds the layout, active count, integer root and raw Merkle
root before deriving the outside point. Changing the layout changes the
transcript even when both row counts round to the same size.

The [combined verifier](PROOFS.md#checking-the-link-to-the-plan) uses
an outside evaluation of each interpolated trace column. This differs
from the separate Horner diagnostic on the flat wire vector below.
Let `w_i` range over all n trace roots. For a column with expected
values `t_i`, the verifier obtains its value at `u` as

```
Σ t_i (u^n − 1) w_i / (n (u − w_i)).
```

[Opening.lean](formal/Opening.lean) proves this formula using geometric
sums. If a fixed trace polynomial of degree below n disagrees with even
one expected value, fewer than n outside points can satisfy the exact
divided-difference test on the extended domain. Assuming uniform
sampling and disjoint domains, excluding zero, n trace roots and 4n
extension points gives an upper bound of `(n−1)/(q−1−5n)` per draw.
One fixed incorrect column suffices. This argument requires binding the
polynomials before the outside challenge, which is stronger than merely
fixing a possibly corrupted evaluation vector. Extending this statement
to nearby codewords selected after seeing challenges requires further
analysis. The [combined argument](#composing-the-counts) handles the
change of nearby polynomials by proving uniqueness in a small radius.

## Sampling paths through the folds

For a fixed authenticated transcript let m be the number of possible
first-layer opposite pairs, and let b count starting pairs whose path
fails at least one check. The [sampling proof](formal/Sampling.lean)
counts sequences of draws with replacement, before merging repeated
indices. Exactly `(m−b)^k` out of `m^k` ordered sequences pass all
k draws. Under independent uniform query sampling the conditional
acceptance probability is therefore `(1−b/m)^k`. In particular a bad
cell at a deeper layer excludes every path leading to it. Multiplicities
are retained when mapping the starting points through successive squares.
Merging repeated positions after the draw does not change acceptance.

### Many-round bound for inputs far from the code

Fix one representative x per opposite pair. Count one error when
either coordinate differs from its proposed polynomial value.
[Agreement.lean](formal/Agreement.lean) proves a small-radius form of
[correlated agreement over affine lines](https://www.math.toronto.edu/swastik/GS-FRI.pdf).
Its proof uses a three-way intersection and [double counting](formal/Distance.lean).
For m starting pairs and target folded degree d, require `d + 3r < m`.
If more than r pairs disagree with every degree-at-most-`2d+1`
polynomial, at most `r+1` distinct folding challenges give a fold within
r errors of degree d. The threshold is conservative.

[Proximity.lean](formal/Proximity.lean) also treats inputs already close
to a codeword. For a fixed close polynomial, a mismatching pair can
coincide with its fold at at most one challenge. In both cases the set
of exceptional challenges is fixed before seeing the next layer.
Assume no such challenge was drawn and that squaring the representatives
enumerates the next layer in opposite halves. Then, if at most r paths
fail, a polynomial of the prescribed degree agrees with both input
values on **every passing path**. The proof follows failures to the next
layer, where two preimages permit the error budget to halve. Polynomial
uniqueness and exclusion of the exceptional challenge lift agreement
back up the tree.

At rate one half, `m = 2(d+1)` and `r = floor(m/6)` work throughout.
[Coset.lean](formal/Coset.lean) derives the required order from the
half-power certificate `g^m = −1` and a nonzero shift outside the extension
subgroup. It also proves that reducing each original index modulo the
current half length implements the same path as successive squaring.
The sum of the per-round exceptional counts is at most the initial m.
For independent uniform field challenges drawn after binding each
layer, this gives a union bound of `m/q` on a single transcript. The
[integer counting theorem](formal/Proximity.lean) proves that for an
initial vector farther than r pairs from every allowed polynomial,
the fraction of accepting 512-draw sequences outside those exceptional
rounds is at most `2^-134`. No independence between layers is needed
for the count of paths. We still need a reduction from transcript
hashes to these idealized draws, including retries.

## Composing the counts

The [sampled theorem](formal/SampledTrace.lean) concerns an idealized
oracle verifier. The three counts are nested. They concern progressively
later choices by the prover and verifier.

- A fixed false record of width w permits at most D(B) pairwise coprime
  characteristics above the specified lower bound that are *frequent*.
- A characteristic is frequent if the prover can fix an extended table
  before the outside draw and obtain *heavy* transcripts for n or more
  distinct eligible outside points. The prescribed rows come from the
  linked wire vector, public selectors, order of the plan and padding.
- A transcript is heavy if more than a 2⁻¹³⁴ fraction of 512-draw sequences
  pass the sampled checks, with no exceptional mixing or fold choices.
  The later commitments and challenges may vary with the outside point.

Here the verifier tests the composition for both members of each
opposite pair on the initial layer. For `m = 2n` starting pairs use
`r = floor(m/6)`. More than the above fraction of passing sequences
forces at most r failed pairs. [The shared-set argument](formal/Combined.lean)
then gives at most `2r` bad individual points for the mixed column.
Each of the [fifteen mixing steps](formal/Batch.lean) has at most
`2r+1` exceptional weights because `(2n−1) + 3(2r) < 4n`. Undoing
nonexceptional weights preserves a **common** set of at least
`4n−2r ≥ 3n` good points for the quotient and all fifteen components.

On that set, the two degree tests recover each trace column at degree
below n. The divided differences force the outside evaluations and
the quotient identity implies every trace-root constraint.
[Stability](formal/Extraction.lean) shows that different successful
outside challenges recover the same low-degree table. The common
set may change. Agreement of the recovered and prescribed columns at
n distinct outside points forces their equality. Therefore a frequent
characteristic passes the modular checks on this fixed record.
The public divisor bound applies.

For a compiled comparison plan,
[`No.Residual.frequent_evidence`](formal/Residual.lean) supplies the
corresponding LF link under these sampling hypotheses for the residual
rows, exact checks of omitted definitions and the original preparation
and source premises. The bound on bad characteristics can use the
residual gate list. The CLI's `--bounds` still uses the whole plan.

### One full-layout oracle interaction

[No.SingleRun.uniform](formal/SingleRun.lean) bounds acceptance of a
fixed prepared record rejected by the exact integer check. It covers
one ideal interaction on the full gate list with a prior cap A on
candidate attempts. Let `L = 2^253`, `d = L−1−5n > 0` and `r = floor(2n/6)`.
On a nonempty finite list of equally likely tapes the bound is

```
Pr[accept] ≤ A D(B)/2^124 + (n−1)/d + 15(2r+1)/L + 2n/L + 2^-134.
```

Lean proves the integer inequality after multiplying by the number of
tapes and by `L d`. Using L covers every possible selected characteristic
before the draw. `SingleRun.sound` also accepts other common denominators
with explicit upper bounds for each term.

The `Run` relation describes the verifier output on every tape. It
tests candidate pairs in order and rejects on exhaustion. On success
the verifier checks all side comparisons and the five opening values
against the linked rows. It draws one weight per prescribed component
and one challenge per committed fold layer. Once the terminal constant
is fixed, the verdict equals the conjunction of `Combined.Checked` over
512 ordered starting pairs. Each path tests both composition values
and the fold equations through the constant.

[FreshDraw.lean](formal/FreshDraw.lean) proves local bounds for the
individual terms under conditional bounds on each answer.

- Each tested candidate uses the [masked index bound](#which-probability-is-bounded)
  of `1/2^124` per index before the witness test.
- After excluding frequent characteristics, `outside` bounds eligible
  heavy points for a fixed linked table by `(n−1)/(q−1−5n)` if each
  point has mass at most `1/(q−1−5n)`.
- Each weight and fold challenge has mass at most `1/q` per value.
  `weight` and `fold` bound one exceptional choice each, using the
  current error radius and a column fixed before the draw. The displayed
  sum uses fifteen weight draws and the fold budget for one transcript.
- At an eligible point that is not heavy, `paths` bounds acceptance
  with regular weights, clean folds and authenticated checks. Each
  ordered sequence must have mass at most `1/m^512` at that history.

`SingleRun.sound` constructs the coverage argument for this game.
At each draw it charges the exceptional answers, then partitions the
remaining tapes by the answers revealed. The later oracle choices can
vary by history. Outside the charged events the proof derives
`Batch.regular` and `Proximity.Clean` by induction. On the last draw
every accepting tape is charged to the path bound. `Account.mixed`
adds these costs, including unsuccessful candidate attempts.

The game assumes prior fixation of the integer record, correct field
encoding and domains, linked ordered rows with idle padding, and
authenticated reads from the table and each layer fixed before its
challenge. The mass bounds must hold conditionally at every history.
Connecting [the Rust verifier](proof/src/field/fri.rs) to this game
still requires checking the implementation, authentication and binding,
and the challenge laws including rejection sampling. The theorem
excludes restarts at other commitments and standalone FRI. It establishes
no Fiat–Shamir reduction for the concrete hash transcript.

### One residual-layout oracle interaction

[No.ResidualRun.fixed](formal/ResidualCore.lean) proves the same
`SingleRun.Bound` with B computed on `Boundary.residuals p` and n taken
from the padded residual rows. `restrict` keeps all original slots and
bounds. Exact omitted equations make the reduced and original integer
verdicts equal. The residual run still checks comparisons. No retained
ring equation is assumed.

`prepared` extracts the fixed-record premises from successful
[resident preparation](formal/PreparedProjection.lean). Full inputs
require exact omissions and comparisons. Compact inputs already pass
the complete integer check. For a selected field and a valid domain,
`table` constructs the prescribed rows from the resident projection.
Its five expected openings agree with `ForwardSweep.evaluate` for
every eligible outside point, even when the prover supplies an
incorrect extension table.

The same one-run assumptions apply. The identified integer record must
be fixed before the first candidate query. A matching pin after
disclosure does not establish that timing or authenticate later reads.

### Adaptive retries across commitments

[No.Retry.sound](formal/Retry.lean) fixes one public plan and padded
row count n. The prover can interleave attempts, reuse replies and
abandon a branch after seeing a challenge. Set five limits **before**
the search. Each bounds the total fresh addresses of its kind on
every execution, including discarded work and verifier queries.

| Limit | One new address | Charge per address |
| --- | --- | --- |
| C | Candidate pair | `D(B)/2^124` |
| O | Outside-point draw for a fixed table | `(n−1)/d` |
| W | Mixing prefix, all fifteen weights | `15(2r+1)/L` |
| F | Fold challenge for a fixed layer | `(r+1)/L` |
| P | Vector of 512 starting pairs | `2^-134` |

With `L = 2^253`, `d = L−1−5n > 0` and `r = floor(2n/6)`, the probability
that the cache contains **any** complete acceptance for a false
prepared record is at most

```
C D(B)/2^124 + O (n−1)/d + W 15(2r+1)/L + F (r+1)/L + P/2^134.
```

The fold charge uses the initial radius even on smaller layers.
`Retry.residual` uses the residual gate list with the original bounds
and exact omitted checks. Both results count equally likely tapes.
They require the conditional mass bounds at each fresh address, with
the fixed lower bounds L and d for field and outside draws.

`Retry.coverage` derives an exceptional issued answer from an accepting
chain selected even after the search ends. The chain must use the same
prepared values, linked table, expected openings and authenticated
layers throughout. It may use any successful candidate test in the
cache. `Retry.first` proves that this includes the selector's first
success on an issued stream. `unique` and `counts` prove address
uniqueness and the five limits on every tape.

The [mixing inputs](proof/src/field/composition.rs) share a prefix
and differ by index. At the first request for **any** index, the ideal
experiment samples the entire vector in proof order. Each accumulated
column is fixed before the next internal draw. The search may see the
whole vector immediately and consult it in any order thereafter.
Applying this model requires consistent prefixes and conditionally
independent ideal answers at distinct indices, or a proof of the same
conditional mass bounds in proof order.

A repeated address must preserve the original typed request and reply,
including every input to its exceptional predicate. A concrete reduction
must identify the actual input bytes for every address, separate the
query domains and account for collisions. It must establish that each
commitment fixes all earlier data needed to interpret its challenge,
including data referenced through other digests. It must also justify
the sampling and authentication hypotheses under the complete adaptive
history. The cache theorem does not supply that hash reduction.

### False acceptance by the native Lean verifier

[No.NativeRetry.sound](formal/NativeRetry.lean) counts a concrete
event. Fix the plan text and either the expanded or residual layout.
On each tape consider the entire list of attempted files, allowing
the files to vary with the replies. A failure occurs if at least one
attempt returns `true` from [NativeProjection.verify](formal/NativeProjection.lean)
on a full opening whose inputs return `false` from `Record.check`.
The count includes attempts abandoned after a successful check.

For equally likely tapes, add the five retry terms above to
`(D·R + 3·D·(D−1)/2) / 2^256`, where D counts fresh digest inputs and
R counts root declarations. Both histories must concern the same tapes
and hash suites. The proof uses a union bound. The verifier's layout
check ensures a positive outside denominator on any accepting file.

On a safe Merkle history the reader supplies authenticated rows from
the earlier root declarations. The proof recovers the first successful
candidate from the SHAKE bytes, checks the outside point against the
coset, and identifies the five claims with the linked integer rows.
It derives the fifteen weighted columns and all fold checks through
the constant. Masking the actual 512 words gives an ordered sequence
whose paths pass, including both signs at each initial pair. These
facts yield a complete accepting chain in the retry cache.

The theorem assumes a 32-byte digest interface, the conditional laws
of both histories, and `Recorded` on safe Merkle histories. This last
premise connects the reader's hash calls and derived replies to the
logged commitments, integer assignment and typed requests, including
all candidate counters through the selected one. Justifying those
connections for real hash inputs, prior fixation and shared XOF
prefixes remains separate. The result concerns the Lean verifier.
Equivalence with Rust and security of the concrete hashes remain open.

### Recovering the integer record before candidate sampling

[No.NativePrior.sound](formal/NativePrior.lean) removes the assumption
that candidate replies were recorded against the integer record later
disclosed by a file. For each pin, take the history **before its first
candidate request at any counter**. The plan and this prefix determine
a bounded opening if one can be recovered. The earlier message also
determines its plan digest. An unresolved pin still consumes a candidate
address. Outside the [fixation exception](#prior-fixation-for-a-disclosed-opening)
it cannot acquire a matching opening later.

`Candidates` ties each raw SHAKE reply to the typed entry at the
[serialized address](formal/NativeAddress.lean) for its pin and counter.
The choice of integer inputs and words uses only the prefix. For a
disclosed opening on a fixed history, `scan` proves that the recovered
record is the one checked by the verifier. The two 16-byte little-endian
halves give the masked key and candidate witness. Their tests agree with
the scan through its first success, including earlier rejected counters.

Add `(I·C + I·(I−1)/2) / 2^256` to the retry and Merkle terms above,
where I and C bound distinct digest and candidate inputs in the integer
history. The result covers either layout and both opening formats.
An accepted compact opening reconstructs an exactly accepted integer
record, so compact inputs contribute no further false-acceptance event.

This bound requires all three histories on the same tapes and hash
suites. It assumes complete logging of the relevant integer reads,
the prefix-based candidate mapping, Merkle calls and later typed
challenges, with the stated conditional sampling laws. Proving these
premises for a concrete adaptive hash transcript remains open.

### Deriving cache entries from grouped requests

[No.NativeExposure.sound](formal/NativeExposure.lean) derives the
typed cache for attempts with a common field-sampler fuel limit.
A schedule records the first exposure of each serialized address group.
Each event carries the integer prefix before the pin’s first candidate
and a Merkle prefix containing the relevant root declarations. The
interpreter uses the selected field, public scope and those prefixes.
It has no file or verdict parameter. `stable` proves that later Merkle
reads cannot change an entry. `same_group` proves that the first index
requested in an outside or mixing group does not change its meaning.

An out-of-order read may require earlier group exposures. Charge the
candidate scan before using its selected field, the outside group before
the mixing group and the mixing group before the terminal query. Fold
requests can appear in any order. Their serialized prefixes determine
their individual squared domains and remaining degrees. The terminal
prefix supplies the earlier roots, challenges and final constant.

The theorem assumes coverage of the relevant integer reads, candidate
addresses, Merkle calls, fold input bytes and terminal input bytes.
It derives the five typed replies from that coverage and the grouped
schedule. It still requires `Retry.Search` on the resulting cache.
The interpreter omits exhausted samplers, so this theorem alone does
not justify a conditional law after observing which requests completed.

### Adaptive search with raw replies and refusals

[No.NativeSearch.sound](formal/NativeSearch.lean) proves the bound for
the executable Lean verifier directly on the grouped exposure history.
Fix the decoded plan, layout, field-sampler fuel and budgets before the
search. Count any false file accepted across all attempts, in either
opening format. Write `L = 2^253`, `d = L−1−5n > 0` and
`r = floor(2n/6)`. The [five group limits](#adaptive-retries-across-commitments)
are C, O, W, F and P. With I integer digest inputs, C candidate
addresses, D Merkle digest inputs and R root declarations, the bound is

```
Pr[any false file accepted] ≤
    C D(B)/2^124 + O (n−1)/d + W 15(2r+1)/L + F (r+1)/L + P/2^134
  + (D·R + 3·D·(D−1)/2 + I·C + I·(I−1)/2) / 2^256.
```

Here C can be any common upper bound for the candidate limits of
the integer and grouped histories. The Lean statement permits separate
limits. D counts Merkle inputs and D(B) counts possible divisors.
All terms use the original tape count as denominator.

Each first group exposure spends one unit of its own budget before any
reply. `counts` proves the five limits on each tape. A repeat returns
the same bytes for the same group key. The search may branch, stop
or abandon a failed attempt. Exhausting a sampler yields no usable
entry but still spends the unit. On safe commitment histories,
`witness` derives an exceptional issued reply from any false acceptance.

At each fresh group the assumptions concern raw SHAKE256 answers,
reached 256-bit BLAKE3 blocks and the 2,048 bytes of the terminal
query. They apply before observing whether sampling succeeds.
The proof derives the local exceptional rates and composes them
without a `Retry.Search` premise.

[No.NativeHistory.sound](formal/NativeHistory.lean) derives the earlier
results needed by this calculation from the order and grouped replies.
If any tape at a field request selects a prime, the earlier counters
through its first success have identical answers on the whole branch.
The executable selector therefore returns that same choice everywhere.
If no tape succeeds, every selection returns `none`.

Likewise the earlier outside and mixing groups fix all indexed streams
used by later requests. Replaying those streams preserves rejection and
exhaustion as well as successful answers. A field or shift that disagrees
with the serialized scope gives no usable typed entry. The raw laws are
required on the whole current branch for an aligned selection. The
argument never restricts the denominator to tapes that won a retry.

The integer and Merkle histories must use the same tapes and hash
interfaces as the search. The grouped schedule must agree with the
earlier prefixes and root declarations, include prerequisite groups,
and cover the verifier's relevant byte requests. This leaves the
concrete hash laws, completeness and synchronization of those logs,
and Rust correspondence to justify separately.

### One chronological oracle history

[No.NativeJoint.sound](formal/NativeJoint.lean) bounds the same
false-file event from **one adaptive execution** on equally likely
tapes. `projections` derives the integer, Merkle and grouped challenge
histories, including the order of first exposures and coverage of the
candidate counters. These histories need no separate agreement premise.
Fix the public plan, layout, sampler fuel and budgets in advance.

Use the five [group costs](#adaptive-retries-across-commitments) above.
Let H bound all distinct BLAKE3 inputs in the normalized execution,
R bound root declarations and C bound distinct SHAKE256 candidate
addresses. Both commitment calculations now use H. Their combined
additional term is

```
(H·R + 3·H·(H−1)/2 + H·C + H·(H−1)/2) / 2^256.
```

[The journal](formal/NativeJournal.lean) records one shared 32-byte
prefix for each new BLAKE3 message. An ordinary digest consumes one
unit of H. An outside group reserves 128 distinct messages, a mixing
group reserves 15 and each fold or path group reserves one. Include
those reservations even when a sampler stops early. This counts the
whole group at its first exposure. A SHAKE256 candidate spends a
candidate unit and uses a separate address space. `budget` and
`counts` check the caps and uniqueness on every tape.

The execution permits observer reads at arbitrary output lengths.
Before returning a BLAKE3 prefix, reserve the digest or the entire
relevant challenge group. Before returning a SHAKE256 prefix at a
candidate address, issue that candidate. Subsequent reads use the same
stream. Under the explicit length and prefix laws, `repeat_read`
proves agreement at the shorter length, in either order of observation.
The checked example declares a root after one uniform 32-byte read,
then observes 48 bytes and finally 7 bytes at that same input.

The execution requires first-use normalization. A short observer read
at a message later used by a group must already count toward that group.
An earlier standalone digest at the same message cannot be charged
again as fresh. Issue prerequisites and declare the trace and relevant
fold roots before exposing the corresponding group. Evaluate its raw
sampling laws on the history before revealing any reply, and require
fresh 32-byte digest prefixes in the group's internal address order.
The permanence of prior replies follows from the history. The raw laws
remain assumptions.

[NativeNormalize.run](formal/NativeNormalize.lean) constructs the
deterministic journal on one suite with consistent XOF prefixes for
any adaptive [byte-call program](formal/NativeCalls.lean). The observer
receives the exact original replies and result. For a prior limit of Q
external requests, `bounds` gives at most `100000 Q` new candidates,
`144 Q` digest reservations, `17 Q` root declarations and Q issues of
each field stage, including discarded work. The expansion adds no
verifier rejection condition.

### From byte requests to a joint execution

[NativeLift.execution](formal/NativeLift.lean) proves the joint execution
for that program and those caps. Fix a finite list of engine and input
pairs in advance. `Covers` checks the list for every branch on responses
of the requested length. Include the candidate scan, all messages of
the triggered group and its prerequisites, and standalone BLAKE3 reads.
Other SHAKE256 reads can provide side information. The prior request
limit Q must cover every tape, including rejected submissions.

[NativeRaw.Laws](formal/NativeRaw.lean) assumes consistent XOF prefixes
and conditional uniformity of the initial 32 bytes per listed input.
For recognized BLAKE3 groups it also requires fresh 32-byte blocks
through the field sampler fuel. A listed path request requires a
uniform 2,048-byte prefix. The conditioning filter can depend on all
other streams and earlier blocks of this same input. This permits
rejection sampling without conditioning on a later success.

The proof partitions the original tapes by actual replies. A group
can reveal entire streams internally, but the observer receives just
its requested prefix. Later requests use the same streams. This
constructs the execution from byte laws without a prior schedule or
any successful-file premise. Concrete hash security and correspondence
with Rust remain separate.

### Completed native file checks

[No.NativeReplay.sound](formal/NativeReplay.lean) gives the same bound
for files actually checked using the [joint journal](#one-chronological-oracle-history).
It needs no separate assumptions about which calls those files made.
The [instrumented program](formal/NativeFile.lean) asks for each
reply as needed and stops at the verifier's early exits. Its ordinary
interpreter preserves the original Boolean verdict on all files under
the 32-byte digest interface.

The journal interpreter has no hash function. It reuses recorded
candidate and digest replies and looks up longer XOF observations
at the requested input and length. It also checks that each admitted
FRI frame has its group reservation. A missing reply or reservation
returns `none`. A completed rejection returns `some false`, and an
accepted check returns `some true`. No declaration is added by replay.

`completed` retains checks at the public fuel limit that return either
verdict. Accepted checks supply the integer, counter, FRI and Merkle
read facts needed above. The [source corollary](formal/NativeReplay.lean)
uses `NativeRelation.transfer` to bound false grounded answers on that
same set of checks. A file lacking a completed replay is outside these
two events. Both theorems still require the normalized execution and
its conditional oracle laws.

### Adaptive file submissions

[No.NativeDriver.sound](formal/NativeDriver.lean) runs one adaptive
program on each tape. The observer can request arbitrary bytes before,
between or after submissions and choose its next move using any earlier
response or verifier verdict. All submitted files use the public fuel
limit. The ordinary run records every file the program reaches, paired
with its Boolean result.

The compiler turns the driver into a single byte-call program.
Normalization gives one journal for the entire run. Under the XOF
interface laws, replay recovers the complete report and each individual
verdict. Earlier checks remain replayable after later calls. In
particular, the completion filter retains the whole submitted list,
including rejections. No separate per-file read or completion premise
is required.

`NativeDriver.relation` transfers the bound to false grounded answers
for the actual submissions. Both probability theorems require an ideal
joint execution for the normalized program with the stated prior
budgets and conditional laws. They make no claim about unsubmitted
files, concrete hash security or equivalence with Rust.

### Finite ideal experiment for every driver

[No.NativeIdeal.driver](formal/NativeIdeal.lean) takes a fixed adaptive
driver with a public sampler fuel, a layout and a decoded plan. It
bounds two events over the same nonempty finite experiment. One is
acceptance of any submitted false integer record. The other is a false
grounded answer for a supported scalar LF query.

Before sampling, [the manifest proof](formal/NativeManifest.lean)
considers all replies of each requested length. It bounds the call count,
the longest visible reply and all inputs, including forced requests.
`every_program` uses one [ideal table](formal/NativeWorld.lean) for this
whole set. Each distinct engine, input and block index has its own
independent uniform 256-bit word. The horizon covers every observable
byte. Repeated requests share their prefixes. The verifier never
enumerates this proof-only table.

For a prior bound Q on byte calls, use the [joint bound](#one-chronological-oracle-history)
with `H = 144Q`, `R = 17Q`, `C = 100000Q` and `O = W = F = P = Q`.
`sound` and `relation` accept any Q proved for all width-correct,
prefix-consistent suites. `driver` supplies an automatic cap which can
give a vacuous bound. The ideal-table proof derives the sampling and
history premises. Concrete hash security and equivalence with Rust
remain separate.

### Explicit call budget at fuel 256

[No.NativeCost.file_count](formal/NativeCost.lean) bounds every run
of the instrumented Lean verifier, including rejected files. At the
[driver's fuel limit](proof/lean/CheckProjection.lean) of 256, the
bound is **927,139 byte requests per file** under the 32-byte digest
interface. The components are

| Operation | Maximum requests |
| --- | ---: |
| Plan digest and integer pin | 2 |
| Candidate scan, including failures | 100,000 |
| 128 outside counters, 15 weights, 16 folds | 40,704 |
| Terminal query vector | 1 |
| Scalar Merkle layers | 524,288 |
| Trace Merkle batch including wrapper | 262,144 |

A longer XOF prefix counts as another request. The Merkle terms use
full binary tree bounds at the statement parser's size limit because
authentication precedes the layout check. This is a call count. It
gives no bound on elapsed time or total response bytes.

Let U and S bound observer requests and submissions on every branch.
`Certified` checks both outcomes of a submission and every possible
reply of the requested length. `byteCallCap U S = U + 927139 S`.
`driver_rate` proves that in the finite ideal experiment each of the
two false-acceptance probabilities is at most `byteCallCap U S / 2^105`
for either layout. With one submission and up to 121,436 additional
observer calls the cap is strictly below `2^20`, hence each probability
is **less than `2^-85`** by `below`. This estimate includes all retries
within those budgets. It does not predict concrete hash security.

### Consequences for arithmetic evidence

[No.ResidualRun.compiled](formal/ResidualRun.lean) covers a decoded,
certified scalar query with a false ground statement. It applies the
bound to the residual gates of the comparison compiler, including the
fixed scratch suffix. `triangle` specializes the bound to the absence
of an inhabitant of the normalized LF triangle judgment for the two
legs in the prepared record.

The [scalar certificate](formal/Scalar.lean) generalizes the logical
conclusion to annotated expressions over addition, multiplication,
comparisons, atomic refutations and conjunction. It requires the exact
wire coverage and address premises checked by `Scalar.validate`. This
is a theorem about a specified normalized formula and resolved graph.
[Source.lean](formal/Source.lean) also checks erasure of the annotations
against the indexed claim for `--relation`. The theorem starts with the
decoded expression and the positions of the public query arguments.

For [the triangle example](examples/pythagoras.no), the [ground LF
theorem](formal/Judgment.lean) puts these quantifiers in terms of a
logical judgment. At 256 bits, if three pairwise coprime characteristics
above the threshold are frequent for the same prepared record, the term
`decide` inhabits the normalized LF claim. This implication makes no
inference from one observed proof to a characteristic being frequent.
[Certification.lean](formal/Certification.lean) carries the same
implication through the executable quantitative checker for the scalar
fragment.

### Linear answers on the fixed bytes

[WireOpening.lean](formal/WireOpening.lean) specifies what a future
opening mechanism must establish for the residual layout. Fix one
canonical message for the verifier's plan before sampling. The
`Fixed` premises require all slot bounds, public constants and valid
addresses, exact omitted definitions and every order or disequality
check. These premises cover unused wires as well as wires in the
trace. No active multiplication is assumed to hold.

After choosing the field and outside point, `Answers` relates three
replies to public linear forms on that same message. The forms depend
on the characteristic, ordered domain and outside point. The verifier
adds the public offsets and computes the two selector sums. The theorem
`linked` constructs the canonical reductions, padded table and ordering
needed by `SampledTrace.FrequentAt` from those replies and the existing
nested sampling hypotheses. For a lowered signed plan, `signed` also
recovers the original signed bounds and equations. The integer encoding
bias applies only to the original signed codes.

The theorem `WireOpening.disclosed` gives agreement with the compact
reader for a supplied pin check after replay. [Prior fixation](#prior-fixation-for-a-disclosed-opening)
requires the additional oracle log and conditional law above. This
construction gives no way to authenticate remote replies against a
`no-replay` pin without reading the opening. The
[Goldilocks protocol](#linked-goldilocks-trial) uses a different
commitment to the retained payload.

## Remaining error terms

For distinct fixed columns of length `n` with the same zero extension to
`N`, the difference of their Horner fingerprints is a nonzero polynomial
of degree at most `n-1`. The [link challenge](proof/src/field/link.rs) excludes
zero and the subgroup of order `N`. Uniform rejection sampling gives
a collision bound of `(n-1)/(q-1-N)` per fresh column challenge.
The [collision theorem](formal/Fingerprint.lean) proves the cardinality
bound, including the implicit zero extension. The [folding identity](formal/Link.lean) explains the left side of this
check. Both openings must concern the same columns as the range proof
and gate proof. For a succinct argument, budget the following separately.

```
ε_total ≤ ε_fix + ε_range + ε_projection + ε_open
          + ε_fingerprint + ε_gate + ε_transcript
```

Each term needs a bound for the actual query and retry budget. The
candidate count addresses only the classical prime-selection step.
It gives no general Fiat–Shamir theorem for a multi-round opening or
low-degree proof. It assumes correct primality testing and arithmetic.

Strict order can use a committed nonnegative slack `y = x + 1 + s`.
A field inverse for `x-y` certifies disequality of linked integers when it
exists. Two unequal integers can coincide modulo `q`, so that rule may
reject an honest assignment. The exact comparison in replay avoids this
completeness loss. A prover-controlled retry changes the grinding budget.

**Privacy is separate.** The deterministic replay digest can reveal a
small witness by enumeration. A fresh secret nonce can randomize the
initial commitment. Either opening format discloses the entire witness.
A private protocol also needs hiding openings, a masked trace and a
simulation argument for the joint transcript.

### Retained masked openings

[RetainedRecord.reconstructWith_iff](formal/RetainedRecord.lean) gives
a mathematical payload for a fixed public [width policy](formal/AffineWidth.lean).
Retained variables appear in original slot order. The full profile uses
`width/8` little-endian bytes for each. The [short profile](formal/HonestWidths.lean)
rounds each honest bound up to whole bytes. A zero-byte word means zero.
A positive literal product bounds both natural factors on satisfying
assignments. This implication sizes their encoded slots. The residual
bound still uses the full byte capacities, including for the product
equation itself.
Literals and admitted affine results have no payload coordinate.
Nonlinear cuts and declined results retain their coordinates.
Only retained words must fit their assigned byte counts. Replay uses
the original plan width for every omitted result.
Every correctly sized payload for a valid plan fixes a bounded record
and satisfies the omitted equations, even when retained equations fail.
On a compiled ring plan the remaining equations also enforce the exact
comparison scratch. A masked verifier still needs to bind this payload
before selection, authenticate the openings against that same record,
and enforce the remaining equations. The decoder proves none of those
steps and defines no released proof format.

[OpeningRows](formal/OpeningRows.lean) uses the same public affine
partition for residual rows, selector order and the three masked requests.
The earlier [dense frame](formal/PublicMatrix.lean) uses `3h` reserve
coins and `4L` odd-lane coins. Each coin is an independent 64-byte draw.
Here `h` counts reserve rows and `L` is the least power of two covering
both the declaration count and `h`. The
[retained audit](proof/src/field/padding/masked/retained.rs) keeps all
three reserve columns. It supplies fresh odd-lane coins only for
positive-width retained slots and the three reserve prefixes. The
[public layout](formal/SupportFrame.lean) fixes those positions before
field selection, even for words whose value is zero.

[MatrixCheck](formal/MatrixCheck.lean) checks one combined terminal
in the selected field. Its bound assumes a key binding the plan, profile,
header, reserve count and private body before selection, and one
authenticator for the resulting matrix. The unmasked frequency premise
in [RetainedSound](formal/RetainedSound.lean) does not follow from a
masked opening. No commitment or hiding implementation is supplied.

[MaskedSound](formal/MaskedSound.lean) proves a separate conditional
result for the masked verifier. Fix one compact message before selection.
Within a certified field keep the same oracle, mask and matrix across
at least `n` distinct outside points. At each point the same claims
must satisfy [MaskedMix.Heavy](formal/MaskedMix.lean) and pass the
matrix check more often than its wrong-reply bound on fresh causal
paths. These points describe alternative runs. Each run separately
respects the reserve limit. Under terminal binding this gives a full
modular pass. Above the [projection cap](formal/RetainedBound.lean)
the source assignment and comparison scratch are exact. A zero cap
removes the integer projection error only. One accepted transcript
does not prove either frequency condition.

### Selecting the effective plan

Let `P` be the public arithmetic plan and `E` the effective plan passed
to the packet reader. For LF proofs, `P` comes from the public source.
With `--public`, it is the residual after checking and propagating the
public inputs. [GoldAdmission.select](formal/GoldAdmission.lean) fixes
`E` before any proof read.

* `plain` uses `P`, including the [batch rule](#plain-proofs-over-several-primes).
* `padded` uses an eligible zero-cap `P` unchanged. For a positive cap,
  [limb compilation](formal/README.md#lowering-wide-arithmetic) rewrites
  the comparison-expanded equations over 117-bit digits in 240-bit words.
  Both `P` and `E` must pass comparison expansion and padded size checks.
  The selected `E` must have cap zero. A failed selection rejects.

[Target.total and Target.reflect](formal/LimbCompilerSound.lean) transfer
checked assignments in both directions. [Route.exact](formal/GoldAdmissionSound.lean)
proves that `P` has a satisfying assignment exactly when `E` does.
For lowered plans the [public suffix](formal/LimbSuffix.lean) recovers
the exact input plan text, including whitespace. [Route.injective](formal/GoldAdmissionSound.lean)
therefore distinguishes two different inputs that both require lowering.

The packet binds the effective plan under the hash assumptions.
For an arithmetic statement or a linked unmarked query, [read_target](formal/GoldAdmissionRelease.lean)
gives the same padded verdict as a bare arithmetic check on the exact
bytes of `E`. The packet alone cannot establish which interface issued
it. Source and case checks require the verifier to fix those inputs
independently.

The packet results below use `E` for the transcript, dimensions,
comparison lowering, oracle support, stream lengths and budgets.
Zero cap removes the integer projection term. The sampling and
binding assumptions still apply.

### Linked Goldilocks trial

The [agreement check](formal/GoldOpening.lean) replaces the earlier
odd lanes and sumcheck with a second sampled proof. Both proofs use
the same three replies. [LinkedTrial.Run](formal/LinkedTrial.lean)
fixes the order within a packet.

1. Fix the source plan, comparison lowering, mode, dimensions and nonce.
   Commit to eight Goldilocks bit columns before selecting the late
   prime `q`. They encode the retained payload and, for `padded`, three
   64-byte reserve keys. Fix the early padding at the same time.
   The first successful candidate ends selection. Exhaustion rejects.
2. Fix the late trace, mask and any auxiliary columns before drawing
   the outside point `u`. Fix the claims and corresponding replies
   before either batch of weights. Complete the late FRI check.
3. Commit to the request-specific helpers, running sums and any early
   composition mask before the early weights. The original bit columns
   stay fixed.

In v3 the [late transcript](formal/GoldRotatedLate.lean) binds the trace
and auxiliary roots, claims, folds, terminal value and corrected replies
before the early weights. The early helper and mask roots also enter
that draw. The verifier checks the [salted openings](formal/SaltedMerkle.lean)
against the roots. The draw omits the opening salts and sibling paths.

In `padded` mode a public scale `λ` separates the [two cosets](formal/TwoCoset.lean)
used for trace and reserve samples. The outside point must avoid both.
Alongside the five trace claims at `u`, the late batch checks three
rotated columns `R(λx)` at `u/λ`. Only the early agreement check subtracts
`Z(u)R(u)` from each wire claim, where `Z` vanishes on the active roots.
This keeps one key per wire column even as the late reserve grows.

[GoldComplete.complete](formal/GoldComplete.lean) and
[ScaledComplete.complete](formal/ScaledComplete.lean) cover the arithmetic
constructions. For the executable Lean writers,
[GoldPlainReceipt.raw_verified](formal/GoldPlainReceipt.lean) and
[GoldPaddedWriter.sound](formal/GoldPaddedReceipt.lean) prove that
successful generation checks the assignment and produces bytes accepted
by the public reader, assuming coherent XOF replies.
[GoldPaddedStream.exact](formal/GoldPaddedStream.lean) also covers
refusal when reading the tape in stages. Generation can fail even for
a valid assignment if a sampler exhausts its budget.

[GoldSample.accepted](formal/GoldSample.lean) for `plain` and
[ScalarSound.accepted](formal/ScalarSound.lean) for `padded` recover a
valid source assignment and exact comparison witnesses when the number
of qualifying primes exceeds the retained projection cap.
At zero cap one qualifying prime suffices. Qualification requires frequent
success at enough distinct outside points across alternative runs.
One successful file cannot establish those frequencies.

[GoldTrial.sound](formal/GoldTrial.lean) and
[ReserveTrial.sound](formal/ReserveTrial.lean) bound false acceptance in
one ideal trial. Each bound adds the candidate and outside-point errors
to the larger of the two sampled proof bounds. Both checks concern the same
acceptance event. The bound assumes authenticated oracles and the
specified conditional sampling laws at each stage, including the FRI
paths, given all prior replies.

At zero cap with at most `2^15` late rows, `2^18` early rows and up to
188 early weights, [GoldRate.cubic](formal/GoldRate.lean) and
[ReserveTrial.cubic](formal/ReserveTrial.lean) both give at most
`2^-134 + 2^-167` per ideal trial. Each early scalar challenge must have
conditional point mass at most `1/p³` for the Goldilocks prime `p`.
[GoldCubic.fresh](formal/GoldCubicDraws.lean) transfers that law from
an ideal uniform index.

[GoldRetry.sound](formal/GoldRetry.lean) covers adaptive reuse in `plain`.
[ReserveRetry.sound](formal/ReserveRetry.lean) accounts for both cosets and
the additional late weights in `padded`. [LinkedRetry.total_eq](formal/LinkedRetry.lean)
charges first requests across both proofs, including abandoned attempts.
Outside the charged events, one record explains every passing early
check for a pin with a linked acceptance.

For retries, sum the early and late budgets for fresh
[512-path batches](formal/GoldPathDecode.lean). Reusing an identical
request adds no path charge. For a sum `P` the path term alone is
`P/2^134`. That gives `2^-94` for `2^40` total or `2^-93` for `2^40` per
side. Even at zero cap, add the outside-point, weight, fold and Merkle
terms. The single-trial bound gives no security rating for the CLI.

[GoldLink.sound](formal/GoldLink.lean) applies to the
[single-packet verifier](formal/GoldVerifier.lean) for a fixed decoded plan,
mode and sampler fuel. It bounds the chance that **any** submitted file
passes without the canonical frame, recomputed pin, first passing prime
and common assignment above. It adds the
[Merkle history bound](#field-tables-fixed-by-earlier-merkle-queries)
to the retry bound on the same population of tapes. This assumes 32-byte
digests and shared histories covering the root declarations, Merkle
reads and [challenge requests](formal/GoldIssued.lean), including the
[rotated openings](formal/GoldRotation.lean) in padded mode.

[GoldReaders.sound](formal/GoldReaders.lean) derives the histories and
sampling laws for scripts using the specified readers on finite ideal
streams long enough for both samplers. Every branch, including refusals,
must respect the allowed addresses, geometry, request order and budgets.
Replaying each submitted file must recover the recorded keys, oracle
interpretations and answers.

### Shared ideal oracle for Gold proofs

[GoldShared.correct](formal/GoldEndToEnd.lean) uses one finite ideal
oracle for both readers, each enabled Lean writer and the padded
privacy experiment at fuel 256. Fix the decoded plan and observer
programs before sampling. The theorem holds on every uniform product
containing the required addresses and enough blocks per stream.

For each mode, [one event](formal/GoldClaim.lean) covers any submitted
file accepted for a false signed or unsigned query on that plan. The
[raw observer bound](#raw-byte-observers) applies without a factor for
the number of query interpretations. A true linked query has a checked
assignment. The [plain](formal/GoldPlainRate.lean) and
[padded](formal/GoldPaddedRate.lean) availability bounds apply to
each checked assignment within the respective writer limits.

For a true query with padded support, the chance that the
[on-demand simulator](formal/SimulationDemand.lean) fails to supply
an accepted file is at most the honest
padded failure bound plus the [single-stream privacy error](#one-sequential-byte-stream).
This [combined estimate](formal/GoldSharedPadded.lean) charges
verification and audit calls to the continuation. It includes both
refusals and rejected files and keeps the prime selector term symbolic.

[GoldWire.correct](formal/GoldBytes.lean) carries these results through
the Lean byte interfaces, including the full assignment parser and proof
transport. A checked assignment always has a [canonical record](formal/GoldValues.lean)
of at most 638,984 bytes, within the 1 MiB limit. Linked verification
also requires the public source file to fit 256 KiB. The result covers
the pure read transitions. It assumes that file operations supply the
requested bytes or report end of file faithfully.

[PublicGold.correct](formal/PublicGold.lean) covers displayed arguments
and named natural values on the original residual plan.
[PublicAdmission.exact and sound](formal/PublicAdmissionSound.lean)
transfer the case and false-acceptance bound through selection. Fix the
original public plan, source and claims before sampling. The verifier
[derives the specialized plan](formal/PublicStatement.lean) from those
inputs. Charge the effective plan selected from that residual.
The bound applies to the fixed case without summing over public values.
The verifier propagates
public values and [checks fully determined gates](formal/PublicReduce.lean)
before sampling. Any gate that still reads a variable remains in the
proof obligation. If no equation remains, the exact check suffices and
the proof reader refuses, even when some variables are unconstrained.

[PublicDisclosure.correct](formal/PublicDisclosure.lean) lets the case
file come from `--publish` on a private record. It compares records
for the same source and plan that publish **identical case bytes**.
The case must be fixed before the first oracle call and before any
proof randomness. The public values themselves can reveal information.

For a residual directly admitted by the padded writer, the probability of any event
on the visible case, residual plan, logs, results, optional proof
and verifier decision differs between two such records by at most
`2·(3·2^254/2^512 + (Q + N + 23,212,055 + h + 3)/2^256)`.
Here `Q` bounds prelude calls, `N` bounds later probe calls before
the reader and audit, and `h` counts prior nonces. Fix the same
programs and history in both experiments. Use the same ideal suite
distribution and independent uniform writer bytes. The bound includes
refusals without conditioning on success. It excludes private files,
timing, repeated attempts and concrete hash or operating-system
guarantees.

### LF typing for a public graph

For `--verify-gold-events (plain|padded) DAG SOURCE PROOF`, fix the graph,
source including syntax choice, mode and observer before sampling the
ideal oracle. The [reader](formal/GoldEvents.lean) regenerates the
[event plan](formal/LFRelativeJoint.lean). The extracted LF source
alone selects the event format. A recognized schedule with several
bindings, a typed query or a fixed source `%check` uses `NO-EVENTS-3`.
So does a schedule with one final binding and no queries if any
declaration, including
the goal or an unused declaration, contains one of these binders.

* An implicit object parameter, except an erased `nat`.
* A named, explicit, erased object parameter with a function type.
* An object parameter other than `nat` in a family ending in `type`,
  as in `p : a -> type` for a declared `a : type`.

The test visits nested binders and treats a domain ending syntactically
in `type` as a kind. The sequence plan binds the graph and the complete
extracted LF source as separate length-delimited fields. The remaining
sources go to the `NO-EVENTS-2` reader, whose plan binds the graph and,
for reached case operators, the declaration manifest. Failure on the
selected route ends the request. Different files can give the same
statement, for example when only literate prose changes.

[`GoldEvents.sound`](formal/GoldEventsSound.lean) bounds acceptance
without a valid quantitative reading of this graph under the supplied
declarations. It uses the [same observer bound](formal/GoldSpineSound.lean)
on the effective plan. Assignment existence reflects through any
padded lowering. A canonical full record then satisfies the integer
link. On the `NO-EVENTS-2` route, [`linked_manifest`](formal/EventProof.lean)
gives the graph reading, declaration checks and `Judgment.valid`.
An indexed judgment assumes valid interpretations of the globals
for its semantic conclusion.

On the `NO-EVENTS-3` route, `GoldEvents.joint_sound` uses that bound
for the whole schedule, including the single-binding case.
The [sequence certificate](formal/LFRelativeChainSound.lean)
authenticates the original graph roots. Lean checks each binding
under the preceding declarations and earlier bodies in this graph.
It checks every query in encounter order under the completed
signature. Query answers add no definitions.

A fixed `%check` supplies its own proof and goal in the source. It adds
no graph root, event row or definition.
[`GoldEvents.prepared_fixed`](formal/GoldEventsSound.lean) shows that
the reader checks every such assertion while regenerating
the plan, before reading the proof. It uses only the declarations
and submitted bindings preceding that assertion. Both the term and
its goal must be in scope, and the term must check with empty initial
and final linear resources. Even when two files give identical roots
and rows, `GoldEvents.joint_same` shows that identical event plans
require identical extracted code and public graphs.

For an open query the graph supplies a closed goal and its proof.
The [pattern check](formal/LFRelativePattern.lean) assigns variables
separately in each query. Repeated variables must agree with the first
occurrence up to checked conversion of both the domain and the
operand. The integer plan checks the usage flows of these derivations.
Each binding and each query answer starts and ends with an empty
linear context.
This claim is relative to the supplied assumptions. It does not certify
other bodies of the same types or guarantee that search will find them.

The writer's `prepared_rows` additionally proves direct replay of its
actual rows. A received proof does not attest to a particular event
serialization. The graph is public and its integer record is
reconstructible, so neither is secret.

### LF inhabitation from the source alone

For `--verify-gold-spine (plain|padded) SOURCE PROOF`, fix the public
source, mode and observer before sampling the ideal oracle. The
[shared dispatch](formal/GoldSpineDispatch.lean) derives the plan produced by
`--spine-plan` from the file or snapshot. [GoldAdmission](formal/GoldAdmission.lean) selects
the effective plan for that mode. No prover-supplied graph or assignment
enters verification. Compilation or selection failure stops the reader
before it requests proof bytes.

For a single file, the [sequence selector](formal/LFSequencePlan.lean)
takes priority for a recognized schedule with several bindings, any
typed query or a fixed source `%check`. A query can stand alone.
Failure to build this plan ends the request. For one final binding
without queries or fixed checks, the
[earlier single-file plans](formal/LFRelativeRoute.lean) keep priority.
The sequence route applies when all three earlier compilers decline
and `LFSequencePlan.publish` succeeds. A failed graph projection or
search on a selected plan cannot change the route.

The sequence plan retains the original UTF-8 source, including prose,
and a syntax marker. [`Sequence.same_source`](formal/GoldSequenceSound.lean)
recovers both from equality of the original plan texts.
[`Sequence.statement_injective`](formal/GoldSequenceSound.lean)
recovers them from equality of the effective texts for a fixed mode,
including when padding uses a limb plan.
Before seeing a graph or proof, the compiler checks declaration
formation and fixes the allowed terms for each goal. The
[comparison route](formal/LFSequenceDispatch.lean) uses markers 15 and
16 for ordinary and literate files. It represents natural bindings
by 256-bit values plus the choice of a literal or earlier alias.
A named comparison proof checks agreement with its declared type.
Only `decide` requires the arithmetic assertion itself to hold.

The [sequence bound](formal/GoldSequenceSound.lean) concerns simultaneous
inhabitation under the declared assumptions. One checked assignment
determines a term for each binding and a closed goal with its proof
term for each query. Each binding checks in its declaration prefix.
Every query uses the same completed signature. Its goal must realize
the source pattern, including repeated variables, and its proof must
check at that goal. For a [computed query](formal/LFRelativeArithmetic.lean),
the same assignment must evaluate every arithmetic operand to the
claimed numeral with all intermediate values below `2^256`. Query proofs
add no definitions. Every term starts
and ends with empty linear resources. The verdict leaves the chosen
instances and proofs open.

[`Sequence.accepted_fixed`](formal/GoldSequenceSound.lean) applies the
same observer bound to acceptance without a single choice of terms
supporting all those checks together. At each check, the stated proof
must establish its stated goal with only the declarations and chosen
bodies already in scope. The proof can name an earlier assumption,
so this claim remains relative to the declared globals. The bound
concerns existence and provides no extraction of the chosen terms
from a received packet.

If the plan has no satisfying assignment, the observer bound applies
to acceptance itself. An empty finite search space need not rule out
an LF term outside the plan.

Both modes use the original [finite choice plan](formal/ChoiceReady.lean)
when that route is selected. Its cap is zero. A 256-bit comparison plan
can have positive cap. Its [public preflight](formal/GoldSequenceAdmission.lean)
requires support in both modes, including successful lowering and decoding
when needed for padding. Otherwise selection retains the finite compiler.
The [observer bound](formal/GoldSequenceSound.lean) uses the actual plan
text selected for the mode. For a lowered plan, `GoldAdmission.Route.exact`
transfers existence of a checked assignment back to the original plan.
The [padded release proof](formal/GoldOpenLawRelease.lean) uses the same
selected route. An assignment failure cannot change it.

For issuance, a supplied graph must check in full. Its ordered goals and terms must
both match the selected candidates exactly. A repeated variable can
require earlier bindings to agree. [Conditional matching](formal/LFSequenceAliasSound.lean)
checks a common reduct for the selected operands in the actual history.
Different goals with the same proof require different records.
A convertible instance can pass public graph replay and still fail
projection. Failure never triggers search for a replacement.
Without a graph, the bounded solver must supply a checked assignment.
Exhausting its budget leaves feasibility open. When caller display
succeeds, [`Selected.displayed_answers`](formal/LFSequenceAssignment.lean)
shows that Lean reads back exactly the goals and terms decoded from
that record.

For imports, ordinary definitions or classes, fix the entire
[snapshot](formal/ModuleSnapshot.lean). It contains the entry and at
most 4,096 siblings, with at most 262,144 UTF-8 bytes of source in total.
The [public slots](formal/ModuleFrameRound.lean) recover the file order,
roles, stems, syntax tags and exact texts including literate prose.
The packed word count and [module tag](formal/ModuleTag.lean) distinguish
this plan from every ordinary LF plan. The [plan limits](formal/PlanText.lean)
of 262,144 bytes, 4,096 slots and 16,384 gates apply after tagging.

For independent open service equations, the
[source route](formal/OpenLawRouteSound.lean) requires a single file and
an absent earlier module target. The final frame marker is 7 for ordinary text or 8 for literate text. The frame
recovers the original file, including its stem and complete declaration
sequence. Each [accepted record](formal/OpenLawTapeSound.lean) yields
one well-typed caller satisfying every supported law under the original
open arguments. Unobserved branches can vary independently. The writer
can also project a supplied graph after the full clear checks.

Every catalog is nonempty. Taking its first term in each component
already constructs a caller from the public source. With no choices the
result is public and no Gold job is prepared. Otherwise
[the admission proof](formal/GoldOpenLawAdmission.lean) gives cap zero
and writer preparation in both modes for the first assignment and
each successfully projected graph. Sampling may still refuse.
[The verdict](formal/GoldSpineDispatchSound.lean) asserts only existence,
without identifying a caller or proving knowledge, previous use or
prior commitment. Experimental proofs can disclose data.

For equations [comparing service outputs](formal/OpenLawRelated.lean)
the [comparison frame](formal/OpenLawComparisonSound.lean) uses tags 9
and 10. The selector for a result component is shared across all tests
of that component, including different argument orders. The same
component can be observed twice in one equation. Every accepted record
therefore supplies one well-typed caller satisfying all the equations.

The [reader bound](formal/GoldComparisonSound.lean) depends on the
source-selected plan and holds even when the equations have no joint
solution. In that case it bounds acceptance itself. The reader never
runs the solver. Both modes use the original arithmetic statement.
For issuance, a supplied graph must pass the full checks and project
exactly. Without a graph, the bounded solver must return a checked
tuple. An inconsistency certificate concerns this finite family of
callers. Unsupported search or exhausted work establishes no such result.

The [snapshot compiler](formal/ModuleApplications.lean) selects the
class route when the entry or a resolved sibling contains a `%class`
or `%instance` token. Comments and literate prose affect the public
bytes but cannot select the route. The class route rejects overlap with
ordinary assembly. Within this route, a leading `%use` after the entry's
imports and opens requires a supported [foundation goal](formal/RefineSource.lean).
Failure to read the refinement stops compilation.
For other snapshots every atom, family, object and
generated projection must be visible at the entry, even if unused.
A transitive import alone gives no such access. Without imports the
snapshot must contain just one file with definitions or classes outside
the ordinary header grammar. Ordinary sources keep their original plans.

The [source determines the claim](formal/GoldModules.lean) before the
reader requests proof bytes.

* **Relative.** For an ordinary signature or a declaration-only
  snapshot, declarations are assumptions. Core evidence must pass
  quantitative checking and its erasure must have the target type.
  Mixed evidence must pass indexed checking with empty final usage and
  establish truth in every valid interpretation of the selected profile.
  For an ordinary single file where `Applications.compile` returns
  `some (.mixed p)`, [`mixed_inhabited`](formal/ApplicationAssignment.lean)
  shows that compilation alone suffices to construct a checked assignment
  whose decoded evidence meets these conditions. A separate existence
  verdict cannot select an operand ordering.
  When the [single-file selector](formal/LFRelativeRoute.lean) finds no
  ordinary plan, it can instead compile a [relative LF application](formal/README.md#plans-for-relative-lf-proofs).
  The [claim](formal/GoldRelativeSound.lean) then requires a derivation
  at the decoded goal with empty final usage under those assumptions.
  The verdict leaves the term open. It does not guarantee that a
  graph fits the separate replay limits. Under the same observer bound,
  [`relative_models`](formal/GoldRelativeMeaning.lean) uses one checked
  record and its decoded term for all choices of tracked declarations.
  For each choice `m` passing [`uniformSortedWith`](formal/LFRelativeTapeMeaning.lean),
  the goal holds in every valid model satisfying the
  [specified actions](formal/README.md#what-follows-in-a-model) of those
  declarations. If `uniformSorted` holds, no additional action premise
  is needed. The verifier neither runs these extra checks nor establishes
  that such a model exists.
* **Derived.** A nonempty definition list requires the mixed planner.
  [Declaration checking](formal/ModuleDeclarations.lean) accounts for
  every object by generated data followed by definitions in source order.
  Every public body, including an unused one, must check against the
  declarations strictly before its slot. Failure rejects the source.
  [Validity in declaration order](formal/ModuleDefinitionValidity.lean)
  supplies the context for the indexed goal evidence. Final usage is
  empty, the goal holds in every permitted interpretation and
  `IndexPositive.blocked` returns false.
* **Checked class dispatch.** The [declaration certificate](formal/ModuleClassDeclarations.lean)
  checks the generated class layout and unpacker and verifies every
  accessor, helper and instance in its strict prefix. This includes
  unused instances from indirect imports. The [class evidence](formal/GoldModulesSound.lean)
  passes indexed checking with empty final usage. Its goal holds in
  every permitted interpretation and is unblocked. The term refers
  to a method directly or through a helper. This condition concerns
  syntax alone. A helper may discard the result of a subcall.
  Each [specialized call](formal/ModuleClassHeads.lean) uses a visible
  name and carrier and the unique registered dictionary for that
  carrier. Its provider must be the entry or a direct import.
* **Ordered dictionary dispatch.** [Eligibility](formal/ModuleApplications.lean)
  requires that the single-class assembly does not apply or that its
  declarations check and neither search builds a candidate. In the
  latter case an input graph must pass both the original closed checker
  and ordered dispatch. [The grouped certificate](formal/ModuleClassValidity.lean)
  checks every body and unpacker, including unused providers. The
  [caller](formal/ModuleGroupedEvidence.lean) passes indexed checking
  with empty final usage. Its goal holds in every permitted interpretation
  and is unblocked. At least one visible method or forwarding helper
  occurs. Each specialization uses a visible carrier and the exact
  ordered evidence for that carrier. [GroupedAdmissible.dispatch](formal/GoldModulesSound.lean)
  ties each dictionary to the entry or a direct import. This is an
  existence claim. It specifies no computed output.
* **Class function on the listed inputs.** For the supported
  [refinement](formal/RefineSource.lean),
  [refined_evidence](formal/GoldModulesSound.lean) gives the same class
  evidence for one linear function on a finite data type. It follows one
  nonempty sequence of calls with one dictionary. At every listed input
  this function reduces to the required output in the
  [source environment](formal/ClassEvaluation.lean). These reductions
  discharge the erased equalities in their original
  [additive grouping](formal/FoundationSamplesSound.lean).
  [Holds.refinement](formal/GoldRefinementTyping.lean) derives the
  [mixed LF judgments](formal/README.md#typing-the-complete-refinement-package)
  for the goal and the complete package, both with empty final usage.
  The predicate specifies no output for unlisted inputs.
* **One linear function satisfying every observation.** For an
  [ordered class refinement](formal/MixedSource.lean), the input and
  output types can differ. [MixedEvidence](formal/GoldModulesSound.lean)
  gives one typed caller and a shared nonempty sequence of authorized
  specializations. Each observation retains its own constructor slots.
  [Prepared.typing](formal/MixedPayload.lean) derives the LF judgments
  for the goal and package with empty final usage, including the
  reductions needed for each equality. [Projection.mixed](formal/GoldModulesProducer.lean)
  recovers the actual submitted payload. [issue_mixed](formal/GoldLFRelease.lean)
  implies acceptance by the direct checker for a supplied graph.

[GoldLFAdmission.claim_sound](formal/GoldLFAdmissionSound.lean)
gives the [raw observer bound](#raw-byte-observers) on accepting any
submission for a false LF claim. The bound uses the effective plan.
On the producer side, [origin](formal/GoldLFRelease.lean) retains the
original graph projection before any limb conversion.
For an ordinary plan, [`bridge_meaning`](formal/GoldLFSearchSound.lean)
ties a successful source-only proposal to checked words for that
same program. The verifier keeps its original Core or mixed claim.
The [source writer's `origin`](formal/GoldLFSearchSound.lean) relates
those words to the actual encoding selected by Gold admission.

For ordinary single-file indexed applications, [compilation suffices](formal/IndexedAdmission.lean)
to prepare the plain writer from source. A supplied graph must project.
These plans use only ring gates and have cap at most two. Padded
preparation succeeds exactly at cap zero or when the lowered layout
survives serialization and decoding. The [native width proof](formal/IndexedWidths.lean)
allows 120 addresses per permutation block and up to `2^248` choices
per row. At 121 interchangeable addresses each factor can require
16 bytes. A product of those two input cells can then need 256 bits
before its equation has been checked. The intended product alone
cannot bound those inputs.

The single-file example with `f` and the goal both taking 121 linear
arguments of type `p 0` to a result `o` needs lowering. Even after
trimming unused trailing literals, the original three-digit layout
exceeds the slot limit. [Width selection](formal/LimbWidthChoice.lean)
shows that 128 bits suffice for every checked word in the retained
ring. The two-digit layout fits and enforces that bound with its own
equations. The native cap and the checks on incoming bytes stay
unchanged. Preparation leaves sampling open.

Every published class dispatch plan has a checked assignment, including
the one choosing ordinal zero throughout. The source-only producer
[selects a caller of minimum size](formal/ClassAssignmentSound.lean)
among assignments accepted by that plan. [ModuleSearch](formal/ModuleSearchSound.lean)
ties the selected record to the original typed evidence.
For either ordinary class dispatch route, [plain writer preparation](formal/ClassAdmission.lean)
always succeeds from the source alone. With a supplied graph, it succeeds
exactly when the graph projects. [Each nontrivial choice](formal/ChoiceAdmission.lean)
emits a row whose ordinal and slack sum to the largest valid ordinal.
Forced choices emit no row. The original plan has cap zero and
[`padded` keeps it unchanged](formal/ClassAdmission.lean) exactly when
every row has at most `2^248` alternatives. Both inputs then fit in
31 bytes. A wider row gives cap one and requires successful limb
lowering for padded preparation. Sampling can still refuse in either mode.
[Projection.classes](formal/GoldModulesProducer.lean) and
[Projection.grouped](formal/GoldModulesProducer.lean) identify the
term recovered from the assignment with the checked caller in the
supplied graph. For a single-class endomorphism,
[Projection.introduction](formal/GoldModulesProducer.lean)
ties the assignment for this snapshot to the graph's exact function
and package, including the choice of introduction at each proof leaf.
It preserves the distinction between a bare method or helper and a
lambda. The public verdict leaves those choices open.

For a compiled behavioral refinement, [`refined_route` and
`mixed_route`](formal/GoldLFAdmissionSound.lean) keep the selected plan
in both modes. The [mixed width proof](formal/MixedAdmission.lean)
covers the full table and the smaller layout selected from the source.
Both meet the padded limits with cap zero. [Writer preparation](formal/GoldLFSearchSound.lean)
for a mixed request succeeds exactly when a nonempty sequence of calls
meets every observation on that table, or, for a submitted graph, when
the graph projects successfully. Sampling can still fail.

For `plain`, the [ordinary application](formal/GoldSpineProducer.lean) and
[module](formal/GoldModulesProducer.lean) `plain_rate` bounds still
apply within the writer's limits. For `padded`,
[GoldLFAdmission.release](formal/GoldLFRelease.lean) covers one
attempt on a selected plan. One simulator covers all successfully
projected graphs for the fixed source, observer and nonce history.
Refusal is included. Failed search, projection or selection leaves
inhabitation open. This finite ideal result gives no concrete
zero-knowledge guarantee.

For binding sequences and independent or related open equations, the
[prepared-job proof](formal/GoldOpenLawRelease.lean) connects the actual
padded reader and writer to the selected arithmetic statement. Fix the
public source, compiled plan, observer and nonce history. The
[stream theorem](formal/GoldAdmissionStream.lean) supplies one simulator
before the request and before either handle's read boundaries are chosen.
It applies to successful source search and to every successfully
projected graph. The observation includes sampling refusals and the
verifier's response, with the same bound as for the arithmetic writer.
A sequence or comparison plan can have no eligible requests.

The theorem uses the existing finite ideal model and reliable handles.
Invalid graphs and unsuccessful searches fail before sampling. The
theorem covers neither those diagnostics nor timing, filesystem failures
or other effects outside the proof interface. The source, catalogs and
observation constraints remain public.

### Raw byte observers

[GoldCorrect.raw](formal/GoldCorrect.lean) assumes a fixed decoded
plan for which `Record.check` rejects every assignment. The low-level
[GoldCRTReader](formal/GoldCRTReader.lean) rejects `padded` directly
on a positive-cap `P`. The [selecting reader](formal/GoldAdmission.lean)
runs that same primitive on `E`. [GoldAdmission.sound](formal/GoldAdmissionSound.lean)
uses one bound across all linked unmarked queries on the fixed plan.
Charge the [single packet](formal/GoldRawRate.lean) or [plain batch](formal/GoldCRTRaw.lean)
on `E` for every submission. In a finite ideal suite covering the
effective verifier and observer at fuel 256, the probability of any
accepted false claim is at most

```
Q / 2^134 + (Q·G + 3·Q·(Q−1)/2) / 2^256
```

* `Q` bounds all BLAKE3 and SHAKE calls, including repeats and the
  [verification and audit calls](formal/GoldFinish.lean) for each copy.
  With at most `U` observer calls and `F` files, [GoldCorrect.counted](formal/GoldCorrect.lean)
  permits `Q = U + F·perSubmission`. At fuel 256, `perSubmission` is
  [23,212,055](formal/GoldFinishCost.lean) for a single packet. Multiply
  by `cap + 1` for a [positive-cap plain batch](formal/GoldCRTFinish.lean).
* `G` bounds the sum of [32-byte windows](formal/GoldRawWindows.lean)
  across all BLAKE3 inputs. Count `max(0, n − 31)` for each `n`-byte
  input, including repeats and short reads. SHAKE adds nothing to `G`.

Compute both budgets on the effective plan, including its public
suffix when present. Use worst-case totals across branches, including
failed attempts.
[GoldCorrect.every_observer](formal/GoldCorrect.lean) takes `Q` from the
finite manifest of the observer and verifier together. It uses `Q` times
the largest input window count for `G`. These automatic bounds can be
vacuous. Concrete hash security and equivalence with Rust remain open.

### Padded proof observations

[SingleRelease.finite](formal/ReleaseSupport.lean) covers **one** serialized
`padded` proof or refusal for a decoded, supported zero-cap plan within
the [row limits](formal/ProtectedSetup.lean). Fix the plan bytes and sampler
fuel. For every assignment passing `Record.check`, the Lean producer shares
one finite ideal hash suite with adaptive byte observers before and after
release. Every emitted proof passes `GoldCRTReader.verify` on that suite.
[GoldHonest.honest](formal/GoldHonest.lean) characterizes emission after
field and outside-point selection on a consistent honest branch.

The [continuation](formal/RawPrivacy.lean) sees the first observer's full
transcript and result plus the proof or refusal. For any event on this
view and the continuation's own transcript and result, the probability
differs from the witness-free model by at most

```
3·2^254 / 2^512 + (Qpre + Qpost + h) / 2^256
```

[The observer manifests](formal/RawManifest.lean) bound requests before
and after release by `Qpre` and `Qpost`, including repeats. The independent
uniform 32-byte nonce may overlap earlier queries or a fixed list of `h`
prior nonces. The bound includes these cases and all refusals.

The [finite experiment](formal/SingleRelease.lean) fixes the laws for
uniform ideal streams, independent salts and prover randomness before
the assignment. Alongside the five protected leaf families, the theorem
covers a finite set of public stream prefixes sufficient for honest
issuance and both observers. It derives this set and the observer query
budgets without further input from the caller.

Fix the assignment, nonce, prover coins, salts and protected leaf table.
Any coherent completion of the public streams that agrees on those
finite prefixes preserves the exact proof bytes or refusal and both
observers' logs and results. This [stability](formal/ReleaseSupport.lean)
says nothing about internal call traces or running time.

#### One sequential byte stream

[GoldWriterRelease.finite](formal/GoldWriterPrivacy.lean) connects
the [Lean v3 writer](formal/GoldPaddedWriter.lean) to the
[witness-free simulator](formal/SimulationRelease.lean) for one
attempt. Both observers and the writer share the same finite ideal
suite. The writer gets one independent, uniformly random byte tape
of length [GoldPaddedStream.limit](formal/GoldPaddedStream.lean).
With the same public observation and query budgets, the bound becomes

```
3·2^254 / 2^512 + (Qpre + Qpost + h + 3) / 2^256
```

The extra `3/2^256` covers exhaustion of the three
[rejection scans](formal/GoldWriterLaw.lean). Rejected words consume
bytes. A refusal stays in the observation and the continuation still
runs. The observer has no access to timing, the cursor or unused
bytes. The theorem assumes the uniform tape law.

[SimulationVerify.complete](formal/SimulationVerify.lean) appends the
public reader to the adaptive probe in the typed experiment.
`GoldWriterRelease.audit` does the same for the streaming writer.
Include [verification and audit](formal/GoldFinishCost.lean) calls in
`Qpost`. The corresponding bound also limits the joint probability
that the simulator emits a file and the reader rejects it.

For a fixed padded selection, [crossing](formal/GoldAdmissionRelease.lean)
sends every checked original assignment to a checked effective record.
For each random tape the original interface and the primitive writer
on the converted assignment give identical bytes or both refuse.
[release](formal/GoldAdmissionRelease.lean) uses one simulator for
the fixed effective plan across valid input records and
linked unmarked queries. It charges verification and audit to the
later budget. The refusal bound uses [GoldPaddedRate](formal/GoldPaddedRate.lean)
on the effective plan. Successful delivery still depends on the draws.

[GoldAdmissionBytes.release](formal/GoldAdmissionBytes.lean) compares
one padded attempt with the executable byte simulator. Fix the public
statement and observer programs first. On each sufficiently large
finite ideal XOF allocation, one simulator distribution covers every
eligible original record or LF graph, including cases lowered to digits.
The view includes the fixed public data and effective plan, both query
logs, the probe result, the optional proof and the outer reader's
verdict. Refusal leaves the proof absent and the verdict false.

With independent uniform byte tapes the event bound is
`3·2^254 / 2^512 + (Qpre + Qpost + h + 5) / 2^256`.
Here `Qpost` includes the reader allowance. Two simulator scans add
`2/2^256` to the streaming writer bound. The same error bounds the
joint event that the simulator emits a proof and the reader rejects
it. Bounding all false verdicts adds the writer's refusal bound.
The theorem requires successful admission and a checked input. It
excludes the direct public check with no proof file.

[GoldAdmissionStream.release](formal/GoldAdmissionStream.lean) carries
the same bound to the entropy and proof read loops in
[CheckProjection](proof/lean/CheckProjection.lean). It covers one
admitted `padded` attempt on arithmetic files, a fixed marked case,
or a fixed LF source with a [checked graph or successful search](formal/GoldSourceStream.lean).
Each primitive read must succeed, return a prefix within its request,
advance by that length and report zero only at EOF. The entropy
handle supplies an independent uniform prefix of the effective
allowance. Both handles may split reads arbitrarily.

The writer then finishes on every draw. On refusal the caller sees
no proof. On emission the reader must receive the exact output bytes.
These assumptions exclude short entropy, file errors and partial writes.
The view omits timing, read sizes, command diagnostics and internal
call traces. The result assumes the same finite ideal suite and proves
no guarantee about
[RuntimeHash](proof/lean/RuntimeHash.lean) or the OS randomness source.

[GoldWriterReads.trace](formal/GoldWriterReads.lean) separately
accounts for the writer's entropy requests. Given the same effective
plan, hash suite, tape and reliable handle state, checked inputs share
the initial draws. The first commitment can affect field selection,
and the native checks can stop the writer before the final Gold scan.
Matching these decisions suffices for identical request sizes, even
on refusal. Admission alone does not ensure a match.

On emission, [issued_requests](formal/GoldWriterReads.lean) recovers
the schedule from the public effective plan and proof under the same
XOF law. The reader identifies the selected field and emission implies
that the final scan ran. Replaying the actual request sizes still
requires the same tape and reliable handle state. Refusal supplies no
proof for this replay. The release bound covers the observers' hash
queries and the optional proof. It gives no joint simulation of that
view with the entropy log.

#### Repeated attempts on one plan

[BatchRelease.batch](formal/BatchRelease.lean) uses the typed prover
draws of `SingleRelease` for `r` attempts on the same plan. Fix the list
of checked assignments before sampling. They may differ or repeat.
All attempts share the observers' oracle and use independent nonce,
salt and prover draws. The continuation sees every proof and refusal in order. The
corresponding event bound is

```
3r·2^254 / 2^512 + (r·(Qpre + Qpost + h) + r·(r−1)/2) / 2^256
```

[The nonce bound](formal/BatchNonce.lean) charges collisions even for
failed attempts. The [real writers](formal/BatchRows.lean) agree on
the table at any repeated nonce. Every emitted proof verifies.

[BatchAdaptive.adaptive](formal/BatchAdaptive.lean) permits interleaved
oracle reads and early stopping under the same bound. Use the attempt
cap for `r` and count every read after the prelude against `Qpost`.
[BatchPolicy.adaptive](formal/BatchPolicyBound.lean) also permits a
private choice of the next checked assignment from the public history
on the same plan. The policy has no additional oracle access. Its
choice is hidden from the observer. The corresponding bound is

```
3r·2^254 / 2^512 + r·(Qpre + 2·Qpost + h + (r−1)) / 2^256
```

[The replay proof](formal/BatchPolicyReplay.lean) counts the reads
between attempts both for possible earlier nonce exposure and for
observations after a release. It charges each nonce against all other
attempts, including those that would refuse.

[GoldWriterBatch.adaptive](formal/GoldWriterBatch.lean) allows the
same history-dependent policy. The writer receives an independent
uniform byte tape of length `GoldPaddedStream.limit P` per attempt.
On the shared finite ideal suite, the event bound becomes

```
3r·2^254 / 2^512 + r·(Qpre + 2·Qpost + h + (r−1) + 3) / 2^256
```

The extra `3r/2^256` covers scan exhaustion. The same caller may read,
request an attempt or stop. A refusal consumes an attempt and remains
visible. Every emitted proof verifies on the suite answering the reads.

[LinkedBatch.adaptive](formal/LinkedBatch.lean) applies this bound
to three padded interfaces. Fix the public inputs, effective plan,
caller and attempt cap before the prelude and draws. At least one
eligible writer input must exist. On each reached request a policy
may choose another eligible input from the public history, including
earlier refusals.

* [Arithmetic files](formal/GoldAdmissionBatch.lean) fix the plan
  and any unmarked natural or signed query. The chosen record must
  satisfy the original plan. The writer uses the checked assignment
  for the effective plan.
* [Arithmetic publication](formal/GoldAdmissionAdaptive.lean) fixes
  the relation, original plan and exact published case bytes. Every
  selected record must publish that same case. Restoring the residual
  assignment recovers the original record before limb conversion.
* [LF issuance](formal/GoldLFAdaptive.lean) fixes the source path and
  bytes or the entire module snapshot, and hence the LF claim.
  Every chosen graph must pass projection for that source. The
  verifier rebuilds the plan from the public source alone.
  [Mixed LF policies](formal/GoldLFSearchPrivacy.lean) can switch
  between a supplied graph and source-only search for a relative
  application, class dispatch or refinement under the same ideal assumptions.
  The observer sees releases and verifier traffic. The interface
  omits input choices and search time. Each reached request must
  prepare a job. Search failure or budget exhaustion is ineligible.
  Once a job is ready, a sampler refusal stays visible and consumes
  an attempt.

Each transfer preserves the writer's actual proof or refusal on each
tape and the reader's verdict. The same bound applies whether the
selected plan uses digits or keeps the original representation.

One simulator for each fixed statement and caller covers all such
policies. The caller can inspect the proof and branch on its verified
result. A refusal reports false and consumes an attempt. Going over cap
stops before choosing another input or running another check. Count all
reader and audit calls in `Qpost`. With at most `M` other calls after the
prelude, [audited](formal/LinkedBatch.lean) allows
`Qpost = M + r·23,212,055`.
Twice the displayed bound compares two policies including ordered logs,
optional files and verdicts. Changing the statement or concealing its
public data is outside the claim.

[SimulationBatchPrivacy.adaptive](formal/SimulationBatchPrivacy.lean)
compares those same visible events with one byte simulator for all
allowed policies. On a sufficiently large common finite ideal suite,
the simulator takes an independent uniform tape. It
[prepares all slots](formal/SimulationBatchBytes.lean) up to the
attempt cap and draws background answers on demand. At scan allowance
`L = 256`, the two simulator scans per slot add `2r/2^256` to the
writer bound, giving

```
3r·2^254 / 2^512 + r·(Qpre + 2·Qpost + h + (r−1) + 5) / 2^256
```

This also bounds the chance that the simulator's verdicts disagree
with the pattern of emitted files. A refusal paired with a false
verdict counts as agreement. The comparison includes early stops
and refusals without conditioning on success. The two-policy bound
above is unchanged.

[GoldBatchStream.observations_eq](formal/GoldBatchStream.lean)
preserves these bounds for repeated calls to the Lean writer and
reader loops. This covers arithmetic records, a fixed marked case
and mixed graph or search requests on one LF statement. Each
attempt gets its own full tape. A refusal records no file and a
false verdict, consumes one tape and skips verification. The next
choice sees all preceding events, including the modeled audit reads.
An early stop requires no preparation for unused slots.

The same [handle assumptions](#one-sequential-byte-stream) apply
at every request. This is a replay of separate calls with independent
uniform tapes on the shared finite ideal suite. It excludes actual
system call traces, CLI diagnostics, timing and failed delivery.

[Packed replay](formal/SimulationBatchStream.lean) preserves this
experiment. Under the same observer profile and ideal XOF law,
`replay_iff` characterizes success by agreement with a full tape on
all `r` slot blocks and the background prefix actually drawn. Only the
unused background suffix may be omitted. Projecting independent uniform
tapes into these callbacks gives exactly the same distribution of views
after removing the counters (`uniform`). This adds no error. The proof
does not certify a concrete random source, hash implementation or
memory bound.

For one release, [SimulationRun.observation](formal/SimulationRun.lean)
shows that erasing the counters returns exactly the observation of
[SimulationBytes.run](formal/SimulationBytes.lean) on the same inputs.
For a fixed observer profile, every observation in the
[byte distribution](formal/SimulationByteLaw.lean) has a bounded run,
including refusals. The accounting adds no probability error.
The [finite sampling error](formal/SimulationBytePrivacy.lean)
relative to ideal draws still applies.

These [resource bounds](formal/SimulationRun.lean) cover selected work
and observer traffic. They exclude the observer's own computation
and give no end-to-end running time for an adaptive batch. Internal
prover observations, concrete hash security, OS randomness and
equivalence to the full Rust prover remain outside the claim.
**Use public data.**

#### Different statements on one suite

[Series.audited](formal/SeriesAudit.lean) compares two eligible private
input lists for the same ordered list of `r` public padded statements.
For example, a caller can check an LF proof that a ticket yields a
receipt for the same station, then request an arithmetic proof that
five seating blocks total 600 seats. The plans can have different
table heights. Each writer gets an independent uniform byte tape sized
for its effective plan. All writers, readers and caller queries share
one sufficiently large finite ideal suite.

Fix both lists before the prelude, including inputs for positions the
caller may skip by stopping early. The caller can interleave queries
and branch on files, refusals and verdicts. A refusal consumes the
position. For any event on this transcript, including verifier traffic
and the disclosed public statements, the probability difference is at most

```
2·(3r·2^254 / 2^512 + (r·(Qpre + Qpost + h + 3) + r·(r−1)/2) / 2^256)
```

Here `h` counts prior nonces. With at most `Qpre` prelude calls and
`M` other caller queries afterwards, use `Qpost = M + r·23,212,055`
including the readers.

[SeriesSimulator.Release.audited](formal/SeriesRelease.lean) compares
each eligible list with one byte simulator for that public schedule
and caller. It uses a fresh uniform tape and the same finite ideal
suite model. At scan allowance 256, the event bound is

```
3r·2^254 / 2^512 + (r·(Qpre + Qpost + h + 5) + r·(r−1)/2) / 2^256
```

When an eligible list exists, this also bounds the probability that
the simulated verdicts disagree with which requests returned files.
A refusal paired with false counts as agreement. The two extra scans
per position affect only the simulator comparison. The statement order
and all private inputs remain fixed before the prelude.

#### Choosing each private input from the public history

[Series.Adaptive.audited](formal/SeriesAdaptiveRelease.lean) lets the
writer choose each input after observing the prelude, earlier files
or refusals, and intervening calls and replies including reader traffic.
Fix the public statement order and the caller in advance.
For example, after a receipt is issued the writer can choose a seating
assignment based on that file. A refusal can select a different assignment
if the caller continues. Stopping or asking beyond the list triggers no
further private choice.

Each link must have an eligible input. The policy need only supply one
at actual requests. Under the same ideal-suite and independent-tape
assumptions, define

```
D = 3r·2^254 / 2^512 + (r·(Qpre + 2·Qpost + h + 3) + r·(r−1)/2) / 2^256
```

The event bound is `2·D` between any two eligible policies and
`D + 2r/2^256` against the same public byte simulator at scan allowance
256. Choosing an input may depend on prior queries, so the proof
charges `Qpost` both for that history and for the observed continuation.
[Fixed inputs](formal/SeriesAssignment.lean) keep the smaller bounds
above. The comparison includes the disclosed public data and effective
plan bytes. Timing, private computation and concrete hash security
remain outside this model.

The same bounds apply to the [prepared handle loops](formal/SeriesStream.lean)
for these [commands](formal/SeriesCommands.lean). Every requested
writer has its full plan-sized tape available. It can stop reading
early. A submitted graph or source-only search must prepare successfully
before the draw. Each reader receives exactly the emitted file.
[SeriesSample.handles](proof/lean/SeriesSample.lean) specializes this
comparison to a receipt followed by a seating record. The proof assumes
reliable reads. It makes no claim about filesystem failures or privacy
of the read schedule.

[`Series.Adaptive.Stream.Dispatch.release_of_job`](formal/SeriesSequence.lean)
applies the same comparison to `r` padded attempts on one public LF
source. Fix the original file and path or the complete module snapshot,
the caller and the prior nonce history. A single successful writer
preparation identifies the unique [dispatch case](formal/SeriesDispatch.lean)
for that source. This includes ordinary LF files and modules, binding
sequences, open equations, related observations and permutation plans
admitted for padded issuance. The public view retains the effective
plan bytes, including any limb lowering.

After seeing the public history the writer can supply a graph or
request source-only search. Each request actually reached must
prepare successfully. Public callers, conflicts and unsupported
plans offer no job. A rejected graph or failed search is a preparation
error. A sampling refusal consumes its position and contributes a
false verdict.

For each fixed finite ideal suite and tape population,
[`Dispatch.allowed_iff`](formal/SeriesSequence.lean) makes this
eligibility condition equivalent to every prepared handle run
returning a transcript. The comparison checks this condition over
the entire population, without removing failed runs or conditioning
on success. A sampler refusal remains in the transcript. Stopping
or reaching the attempt cap requires no further job.

The reader checks the same source-only claim as `--verify-gold-spine`.
The comparison concerns the private requests, including the choice
of graph or search. It uses the adaptive bounds above with `Qpre`
prelude calls and `Qpost = M + r · GoldFinish.perFile 256` for `M`
later caller queries plus the readers. It assumes reliable handles,
a fresh independent uniform tape for each padded attempt and a
sufficiently large shared finite ideal suite. It gives no concrete
privacy guarantee. The public graph of `--verify-gold-events` is
outside this comparison.

### Plain proofs over several primes

For a positive retained divisor cap `C`,
[GoldCRTReader.exact_count](formal/GoldCRTReader.lean) requires `C + 1`
distinct certified primes for the same eight input columns.
[GoldCRTPlain.counted](formal/GoldCRTPlain.lean) shows this suffices for
the [Chinese remainder bound](formal/GoldCRT.lean). A fixed false
assignment cannot pass all the full modular checks. Prime selection
therefore contributes no error term. The sampled checks still matter.

[GoldCRTPlain.sound](formal/GoldCRTPlain.lean) bounds the chance that
any submitted batch passes without one valid assignment behind its shared
root. Different files may use different roots and assignments. The bound
requires a shared Merkle history, coverage of each accepted packet and
the first-request laws for outside points, weights, folds and path
batches across all packets and attempts. The single-trial rate alone
cannot certify a whole batch.

### Earlier matrix opening experiment

For the prospective [sixteen-weight composition](formal/MaskedMix.lean),
[MaskedView.uniform](formal/MaskedView.lean) simulates the mixed vector,
ordered rows, masked tape replies and opened mask values together.
It fixes the public field, outside point and weights, uses sufficient
reserve rows and samples an independent uniform low-degree mask.
[JointOpening.uniform](formal/JointOpening.lean) adds one sumcheck path
using the same reserve cells and first masked reply. Fix the batching
scalars, a nonzero lane challenge and the remaining coordinates.
The independent lane must be uniform for each reserve and mask choice.
The joint view includes the five claims, all round polynomials and one
combined terminal scalar. It excludes commitments, authentication paths
and the proof of the terminal evaluation. These results give no privacy
guarantee for the current verifier.

[FrameView.selected](formal/FrameView.lean) considers one honest
[byte matrix](formal/PublicMatrix.lean) fixed before selection.
Put `K = 3h + 4L`. Under [LateMask.Joint](formal/LateMask.lean), fix a
selector outcome of positive probability, including its counter and
witness. Draw the polynomial mask independently in that field. With
the public challenges fixed as above, every event in the encoded joint
view differs from its simulated probability by at most `K*q/2^512`.
This excludes adaptive searches over commitments and gives no joint
privacy bound when the same coins are reused across multiple primes.

[SupportFrame.selected_retained](formal/SupportFrame.lean) gives the
same conditional bound for the shorter frame with `K = m + 6h`, where
`m` counts positive-width retained slots. The selector assumption must
hold for that exact input.

### Checking the masked rounds

[WordOpening](formal/WordOpening.lean) uses one coordinate per retained
bit and one field element per suffix coin. Authentication must still bind
the [weighted evaluation](formal/WordWeights.lean) to the prefix bits
and every byte of each coin on the requested path. With fresh draws and
causal round messages, an acceptance rate above the error bound forces
a Boolean prefix and the three correct masked replies. Recovering the
same integer prefix across fields also requires a prior bounded encoding
linked to those bits.

The [packet reader](formal/CombinedPacketBytes.lean) checks four field
scalars per quartic round and one terminal matrix scalar. The
[masked audit](proof/src/field/padding/masked/retained/prefix/rounds.rs)
draws four fresh mask scalars per round after field selection and fixes
the whole tape before batching. It appends one terminal correction
scalar. [RoundTransfer](formal/RoundTransfer.lean) requires a separate
opening of that correction on the same path against one fixed tape.
The audit discloses both the frame and the tape.

[JointRounds](formal/JointRounds.lean) simulates the masked coefficients
and both terminal scalars jointly with a prior view on one fixed path. The
prior view must leave the last supported lane unused and its weight
must be nonzero. The selected-field result assumes the joint sampling
law and independent uniform round masks. It excludes commitments and
opening evidence. Privacy across adaptive retries remains open.

## From a linked formula to explicit evidence

[`No.ArithmeticLink.frequent_link`](formal/ArithmeticLink.lean) instantiates
the complete ground formula at the same prepared integer vector as the
sampled-trace theorem. Under that theorem's hypotheses the source, plan,
record and canonical decision graph satisfy the executable link check.
The [textual check](formal/ArithmeticText.lean) can also be run directly
on disclosed values. It checks that the syntax of the formula agrees
before evaluating the ground arithmetic. For a compiled comparison plan,
[`No.Compare.text_evidence`](formal/ArithmeticText.lean) connects either
accepted opening format to the same full-record LF link. The theorem
concerns exact checking. Agreement with the Rust decoder is tested
separately and supplies no extra estimate of sampling error.
