# A succinct link between the integer record and the late field

**Status.** This is a design proposal with a prototype, written by Claude Code.
It is not taken from a paper. The prototype is
[`field/bridge.rs`](proof/src/field/bridge.rs). It proves the bridge
statement below for arbitrary request vectors. The existing late-prime
prover is not yet rewired to use it. See [What is not done](#what-is-not-done).

## The problem

[SOUNDNESS.md](SOUNDNESS.md#linear-answers-on-the-fixed-bytes) reduces the
link to one requirement. Fix the integer message `m` (the committed bytes)
before `q` is drawn. Afterwards the verifier forms three request vectors
`c_1, c_2, c_3` over `F_q`, one per data column. It needs the values
`⟨c_k, m⟩ mod q`, authenticated without reading `m`.
[WireOpening.lean](formal/WireOpening.lean) proves that these three
answers, the public offsets and the selector sums give the five outside
openings.

Today the verifier gets the answers by reading the whole record. The
difficulty is that `m` must be committed in a way that does not depend on
`q`, while the requests have coefficients in `F_q`.

## The bridge

Commit `m` over a **fixed** prime field `F_P` instead of hashing its bytes.
`P` is a 254-bit Proth prime selected once from a constant seed, so neither
party chooses it. Then answer each request with an **exact integer**.

1. **Commit before `q`.** Write each byte as 8 bit columns `b_0 … b_7` over
   a subgroup `H` of `F_P`. Commit their low-degree extensions on a coset of
   size `4|H|` with one Merkle root `R`. The message is `m_i = Σ_j 2^j b_j(ω^i)`.
2. **Draw `q` from `R`.** The plan digest and `|H|` go into the same draw.
3. **The verifier forms requests.** Each request has canonical integer
   coefficients `c_i ∈ [0, q)`. Split each one as `c_i = lo_i + 2^127 hi_i`
   with both halves below `2^127`.
4. **The prover sends exact answers.** For each request it sends the
   integers `Y_lo = Σ lo_i m_i` and `Y_hi = Σ hi_i m_i`. Each is below
   `2^(135 + log₂|H|) < P`. The verifier reduces
   `Y = Y_lo + 2^127 Y_hi` mod `q` itself.
5. **Prove the answers in `F_P`.** Batch all `2K` claims with random
   `γ ∈ F_P`, giving one public column `g` and one value `Y*`. Then prove
   - booleanity, `b_j² − b_j = 0` on `H`, and
   - a cyclic running sum, `a(ωx) − a(x) − m(x) g(x) + Y*/|H| = 0` on `H`.

   The running sum telescopes to zero around `H` exactly when
   `Σ m_i g_i = Y*`. One quotient by `x^|H| − 1` covers both constraints.
   The verifier evaluates `g` at the out-of-domain point with one
   barycentric sum. DEEP and FRI over `F_P` finish the proof.

## Why it is sound

Let `ε` be the soundness error of the `F_P` argument: Merkle binding,
DEEP-ALI, FRI and the batching weights.

- **The record is fixed before `q`.** `R` fixes a word on the extension
  domain. If FRI accepts, that word is close to a unique codeword, whose
  message `m` is fixed by `R` alone. `q` is a function of `R`, so `m` is
  fixed before the sampler is queried. This is the premise of the
  [counting argument](SOUNDNESS.md#public-bound-for-one-assignment). It
  rests on extraction from the Merkle root in the random-oracle model.
- **Bytes are bytes.** Booleanity holds in `F_P`, so every `b_j` is 0 or 1
  and `0 ≤ m_i < 256` holds exactly. Every wire is a nonnegative integer
  below `2^w`, so the public bound `B` is unchanged. No new bad primes
  appear.
- **Answers are exact.** True values and claims are both below `P`. Agreement
  mod `P` is therefore equality over `ℤ`, and reducing mod `q` gives
  `⟨c, m⟩ mod q`. The two moduli never interact, so the bridge needs no
  prime-counting argument of its own.
- **Order.** The requests depend on `q` and the late outside point, so the
  `F_P` challenges must be drawn after them: `R → q → F_q trace root → u →
  requests → answers → γ → accumulator root → α → composition root → ζ → δ
  → FRI`. The prototype takes the requests as input and absorbs their
  digest before `γ`.

The total error adds `ε` to the existing terms in
[Remaining error terms](SOUNDNESS.md#remaining-error-terms). `ε_fix` becomes
the extraction error of the `F_P` commitment, and `ε_open` becomes `ε`.

### Error terms of the `F_P` argument

With `n = |H|`, a rate ¼ code of length `N = 4n` and `t` queries:

| Step | Bound |
| --- | --- |
| Batching `2K` claims with independent `γ` | `1/P` |
| Combining the constraints with powers of `α` | `9/P` |
| Out-of-domain point `ζ` | `2n/(P − 5n)` |
| DEEP combination weights `δ` | `11 N / P` |
| FRI folding | `N/P` per round, about `N log N / P` |
| FRI queries, unique decoding radius `(1 − ¼)/2` | `(5/8)^t` |

With `P ≈ 2^253` every term except the last is negligible for any feasible
`n`. The prototype uses `t = 192`, so `(5/8)^192 ≈ 2^-130`. These are the
usual unique-decoding bounds. They have not been checked in Lean.

## What it costs

- **Prover.** Eight bit columns for each message byte. One extension and
  Merkle tree for them, one for the running sum and one for the quotient.
  This is linear in the record, against the linear tape the late field
  already needs.
- **Verifier.** It computes the requests, which it already does for the
  current openings. It reads `O(t log n)` field elements and never reads
  the record. The barycentric evaluation of `g` is linear in the plan, but
  the verifier already reads the plan.
- **Proof.** `2K + 11` field elements, three Merkle openings per query and
  the FRI layers.

### Measurements

Single-threaded on an Apple M2 Max, three random requests over
`F_q`, measured by the ignored `bridge_cost` test.

```sh
cargo test --release --locked --manifest-path proof/Cargo.toml --lib \
  bridge_cost -- --ignored --nocapture
```

| Message bytes | Commit | Prove | Verify | Proof bytes |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | 23 ms | 78 ms | 32 ms | 302,624 |
| 4,096 | 68 ms | 306 ms | 42 ms | 474,208 |
| 16,384 | 302 ms | 1,241 ms | 58 ms | 703,520 |
| 65,536 | 1,323 ms | 5,019 ms | 96 ms | 978,848 |

**At these sizes the proof is larger than the message.** It grows with
`log n` and the message grows with `n`, so the crossover is near a few
megabytes. Most of the bytes are eight 32-byte bit cells and their Merkle
paths at each of 192 query pairs. Committing one byte column with a lookup
range check would cut the opened cells per row from 10 to 3. A larger
blowup would reduce the number of queries.

`linear_bytes_match_horner_openings` now also bridges the three real
requests from [the request sweep](BACKEND.md#three-requests-on-the-integer-opening)
for every plan in that test, including the 512-bit one, and checks that
the bridged answers equal the replies computed from the disclosed record.
In that test `q` still comes from the BLAKE3 root, so it checks the
answers, not the order of commitments.

## Why not a ring of integers

Two alternatives were considered and rejected.

- **Commit the bytes with a hash and spot-check.** A spot check cannot fix
  the message. A prover could change one wire after seeing `q`.
- **Ligero over `ℤ`.** Encode the integer matrix with a code that has small
  integer entries, so that its distance holds mod every large prime. It
  works, but the entries grow with the code length (an integer Reed–Solomon
  row of length 64 already needs about 530-bit symbols). Column openings
  then exceed the record for practical sizes.

The fixed field avoids both problems. Small bytes and the split of each
coefficient keep every answer below `P`.

## What is not done

1. **Rewiring the late prover.** `q` is still drawn from the BLAKE3 integer
   root, and the verifier still reads the record. The next step is to draw
   `q` from `R`, run [the request sweep](BACKEND.md#three-requests-on-the-integer-opening)
   and replace `Projection::Dense` with the three bridged answers.
2. **Order and range obligations.** Comparisons and omitted affine
   definitions are still checked exactly on the disclosed record. A
   succinct verifier needs them in a circuit, for example a slack
   `y = x + 1 + s` with `s` bridged as bytes.
3. **Zero knowledge.** Nothing is masked. Answers, openings and the
   accumulator all leak information. Hiding needs random rows in both
   fields and masked FRI batches.
4. **Fiat–Shamir.** The bounds above are for an interactive verifier.
   Retries at each commitment boundary add to the grinding budget as in
   [SOUNDNESS.md](SOUNDNESS.md#which-probability-is-bounded).
