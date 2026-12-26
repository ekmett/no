# Arithmetic replay and field transforms

For first-answer latency and paired solver measurements, see the
[solver benchmarks](benchmarks/README.md).

The choice depends on representation and the number of escaped values.
For the 254-bit runtime fields in this experiment, reuse the exact words
when they fit. Replay the arithmetic when reducing large integers dominates.
[Proof measurements](PROOFS.md#fixed-signature-scaling) include other costs.

## Committed rows and verifier work

The [trace cost harness](proof/examples/trace_cost.rs) times the actual
late-prime prover and verifier on generated plans. Run it on demand.
It creates everything in memory and writes CSV to stdout.

```sh
cargo run --quiet --release --locked --manifest-path proof/Cargo.toml --example trace_cost
```

Arguments after `--` are an odd repetition count (default 3), wire width
in bits (default 16, multiples of 16 through 512), then one or more
lengths (default 8, 64 and 1024, accepted range 1 through 1024). To repeat
the measurements below on Linux, choose an available CPU.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --example trace_cost
taskset -c 2 proof/target/release/examples/trace_cost 5 16 8 64 1024
taskset -c 2 proof/target/release/examples/trace_cost 3 512 1 64 1024
```

All six families compute the same sequence of multiples of a positive
input. Each result has an upper-bound check. The final equality supplies
one ring row except in `NoRows`, which drops it. `Chain` adds the original
input at every step, reading it twice in the first row. `Reverse` reverses
the wire declarations while preserving the dependency order. `Fanout`
multiplies the shared input by public constants. `Fresh` gives each
multiplication its own input of the same value. `Products` keeps the
shared input and supplies its multipliers as witnesses, so each product
remains a nonlinear cut. At 512 bits the input is 10¹⁴⁸ to exercise high limbs.

Each plan uses a fixed public **benchmark** nonce. Full and compact records
must reconstruct the same root. Within each layout both tape proofs must
match the Horner statement and proof byte for byte. The program alternates
the two input orders after a warmup. Each time column is a separate median
in nanoseconds, starting from a parsed plan.

The original `Record` API supplies the reference columns.

- `bind_ns` decodes a fresh record and computes the integer commitment.
- `prove_ns` decodes a fresh record, checks the root, builds the tape proof
  and runs the producer's self-check.
- `verify_ns` decodes the record again and verifies the proof with its
  projection link. `sampled_ns` only checks the sampled proof against the
  supplied statement and root. Both include field selection. Compare times
  within a plan since changing the plan can change `prime_attempts`.

The size columns distinguish plan, integer opening, statement and proof.
`extended_elements` counts the five committed columns after 4× extension.
`exact_gate_ops` and `word_projections` model verifier work from the observed
schedule. The full path checks omitted gates and projects each wire once.
In the reference procedure compact decoding checks all gates.
Commitment and row traversal each recompute all fresh definitions,
including products of two witness values.
`supplied_slots` counts the compact tokens after the header and `product_cuts`
counts the private products restored before the field sweeps. Projection then reads two words per
equality and three per arithmetic row, counting repeated operands. Both
paths hash every original wire. These counts omit field operations inside
interpolation, commitments and FRI.

The remaining storage columns come from the [tape statistics](PROOFS.md#affine-tape-experiment).
A compact verifier keeps the supplied limbs, tape and exact index plus
`exact_words × 8 × (bits / 16)` bytes of live integer scratch.
`forward_elements` and `adjoint_elements` describe different prover passes.
These capacities exclude the plan, transient compiler data and other proof
buffers. They do not estimate peak process memory.

For 1,024 steps on a pinned i9-12900K thread with rustc 1.91.0, portable
release, the observed medians include decoding the ASCII opening.

| Family | Bits | Layout | Active / padded | Proof bytes | Compact live derived words | Full verify ms | Compact verify ms |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Chain | 16 | Expanded | 1,025 / 2,048 | 528,288 | 2 | 7.26 | 7.42 |
| Chain | 16 | Residual | 1 / 2 | 1,888 | 2 | 0.60 | 0.60 |
| Chain | 512 | Residual | 1 / 2 | 1,888 | 2 | 2.94 | 1.15 |
| Reverse | 512 | Residual | 1 / 2 | 1,888 | 1,024 | 3.30 | 1.51 |
| Products | 512 | Residual | 1,025 / 2,048 | 528,416 | 1 | 9.10 | 8.63 |

The wide chain's opening fell from 155,726 to 160 bytes. The verifier still
hashed all 1,026 wires. Reversing declarations forced it to retain every
derived value until the first could be hashed.

### Reconstructing products

Compare `Products` with the previous affine-only compact format at
`0f3f0ca`. Both runs used `trace_cost 3 512 1024` on CPU 2. The public
plan, pinned root, 1,025 active rows and 528,416-byte residual proof
stay fixed. Times are independent medians in milliseconds.

| Compact opening | Private words sent | Opening bytes | Bind | Prove | Verify | First prepared check | Repeated prepared check |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Affine only | 2,049 | 159,744 | 2.41 | 41.73 | 9.73 | 9.65 | 6.98 |
| All fresh results | 1,025 | 4,176 | 1.04 | 40.53 | 8.63 | 7.81 | 6.93 |

Why does halving the word count save 97% of the bytes? The shared
input is 10¹⁴⁸ and each removed product has 149–152 decimal digits.
The remaining multipliers are just 2 through 1,025. The commitment
still hashes all 2,050 declarations, including the public limit.
Both formats disclose the entire assignment by reconstruction.

The reference compact verifier performs 4,097 exact gate operations,
up from 2,049, and still makes 3,074 field projections. The new
product results need one live scratch word here. Together with the
supplied words that is 1,026 words instead of 2,049. A late declaration
can require more scratch. Each word occupies 256 bytes in the unpacked
512-bit representation. The prover also allocates the 2,049-word tape
input buffer while collecting the cuts. Preparation checks 2,049 gates
once and projects the same 2,050 distinct wires in either format.

## Fresh opening costs

[One-use openings](PROOFS.md#checking-a-fresh-opening) share the exact
check and hash walk. For a compact record with G gates and D fresh
definitions, `fresh_bind_ns` and `fresh_prove_ns` measure the CLI paths.
Each does G exact operations instead of G + D. Every path hashes the
same complete integer vector. Full-input checks are unchanged.

| Compact verifier | Time column | Exact operations | Wire projections |
| --- | --- | ---: | --- |
| Separate record and hash | `verify_ns` | G + 2D | Per row operand |
| CLI digest first | `digest_first_ns` | G + D | Per row operand |
| Pinned stream | `pinned_stream_ns` | G | Per distinct active wire |
| Prepare and verify once | `cold_ns` | G | Per distinct active wire |

The CSV reports `digest_first_exact_gate_ops`, `pinned_projections`
and `projection_slot_bytes`. Pinned streaming adds a tagged field
element per live field slot. Preparation instead collects the distinct
active integers and their wiring before field selection. On the
1,024-product example the stream adds three 40-byte slots. Preparation
uses 524,800 temporary bytes of exact words, a 4,100-byte index and
10,250 bytes of row addresses. This excludes the common tape, compact
words, integer slot map and scratch. The streamed verifier releases
these buffers before the sampled path checks.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --example trace_cost
taskset -c 2 proof/target/release/examples/trace_cost 5 512 64 1024
```

Five-run medians in milliseconds for 512-bit compact openings, residual
layout, pinned i9-12900K thread and portable rustc 1.91.0 release.
Each column includes parsing the record. Compare methods within each
row because the number of candidate trials depends on the root.

| Family | Steps | Reference prove | CLI prove | Reference verify | Digest first | Pinned stream | Prepare and verify |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Chain | 1,024 | 1.35 | 1.26 | 1.25 | 1.16 | 1.06 | 1.07 |
| Reverse | 1,024 | 1.70 | 1.59 | 1.59 | 1.50 | 1.39 | 1.40 |
| Fanout | 1,024 | 4.94 | 4.53 | 5.00 | 4.58 | 4.18 | 4.20 |
| Products | 1,024 | 40.61 | 40.23 | 8.83 | 8.33 | 7.85 | 7.88 |
| Products | 64 | 7.82 | 7.78 | 5.76 | 5.74 | 5.67 | 5.69 |

The wrong-nonce control changes one byte of the nonce while leaving
the pin, record, statement and proof fixed. `reject_digest_ns` and
`reject_pinned_ns` time rejection. The 64-product case took 0.048 ms
digest first and 4.117 ms when projecting early, which also paid for
516 prime candidates. At 1,024 products the pin selected the tenth
candidate and rejection cost 0.667 and 1.318 ms respectively.
This is why the CLI checks the digest first. Both modes reject malformed
compact tokens before any candidate trials.

## Repeated projection checks

The CSV also measures the [prepared verifier](PROOFS.md#preparing-a-verifier-for-repeated-checks).
`prepare_ns` times setup through field selection and projection.
`cold_ns` includes this setup and the first linked verification.
`warm_ns` times another check of the same statement and proof on an
already prepared opening. All paths check the proof anew. Warm checks
reuse field selection as well as the integer work.

With G gates and D replayed definitions, the reference compact path
performs G + 2D exact gate operations. Preparation fuses checking and
hashing for G exact operations. For full input both methods check G − R
gates exactly, where R is the active row count. The prepared object
stores projections of the K distinct wires read by those rows. These
counts are `prepared_exact_gate_ops` and `projected_words`. Warm calls
perform no integer checks or projections and still interpolate R rows.

`retained_bytes` measures the object and both owned arrays, excluding
allocator overhead. On this build the total is 272 + 10R + 32K bytes,
including two literal values. Setup also uses a two-byte index per wire
and copies K blocks of bits / 8 bytes directly from the integer hash
input. This is one quarter of the old temporary digit payload. Both
layouts still hash every declaration and project only after the pin
matches. A blocked declaration prefix can still keep every derived
word live during compact replay.

Preparation checks the header before compiling the tape. For full
records the first supplied value must fit before one flat digit array
is allocated. The plan limits this array to 4,096 × 32 × 8 bytes.
A later truncation can cost the entire allocation. Compact input can
legally have no supplied words, so it needs the tape to decide whether
a bare `$boundary` is short. Neither parser counts tokens in advance.
On a 512-bit plan with 4,095 literals, one variable and a self-equality
per declaration, a bare `$values` allocated only its 12-byte error.
A bare `$boundary` peaked at 1,081,344 bytes including compiled literals.

A local comparison against `b276f12` used the Chain and Products
families below with 8 and 1,024 steps, 16 and 512 bits, both layouts
and both input forms. A counting allocator measured peak live requested
heap above the parsed plan and input. Independent release runs timed
preparation and drop with one job, alternating versions over six runs
of eleven samples each. For 1,024 residual products at 512 bits the
temporary blocks fell from 524,800 to 131,200 bytes. The prepared object
still occupied 76,122 bytes.

| Input | Peak bytes before → after | Setup µs before → after | Wrong pin µs before → after |
| --- | ---: | ---: | ---: |
| Full | 1,125,706 → 682,906 | 730 → 704 | 566 → 539 |
| Compact | 822,314 → 424,862 | 544 → 559 | 380 → 386 |

The wrong pin flips one bit of the root. Across all 32 cases the median
change in setup time was +0.2%, with a largest increase of 3.5%.
The median change on rejection was −4.4%. These small timing differences
can vary with machine load.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --example trace_cost
taskset -c 4 proof/target/release/examples/trace_cost 7 512 1024
```

One run on an i9-12900K, rustc 1.91.0 portable release. Times are
independent medians in milliseconds for 1,024 steps at 512 bits.
The Products row uses the three-run measurement above. Compare methods within each row. The machine was shared, and changing
the plan can change the number of prime candidates tested.

| Family | Layout | Input | K | Retained bytes | Direct | Setup | Cold | Warm |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Chain | Residual | Full | 2 | 346 | 4.40 | 4.10 | 4.33 | 0.21 |
| Chain | Residual | Compact | 2 | 346 | 1.76 | 1.34 | 1.56 | 0.20 |
| Reverse | Residual | Compact | 2 | 346 | 2.19 | 1.24 | 1.42 | 0.16 |
| NoRows | Residual | Compact | 0 | 272 | 0.69 | 0.36 | 0.54 | 0.14 |
| Products | Residual | Compact | 2,050 | 76,122 | 8.63 | 0.88 | 7.81 | 6.93 |
| Chain | Expanded | Compact | 1,026 | 43,354 | 11.55 | 1.49 | 11.09 | 9.49 |
| Fanout | Expanded | Compact | 2,050 | 76,122 | 36.12 | 10.18 | 28.27 | 19.06 |
| Fresh | Expanded | Compact | 3,073 | 108,858 | 21.18 | 6.65 | 21.67 | 13.06 |

For the compact chain, exact gate operations fell from 4,097 to 2,049
during setup. Expanded projection reads fell from 3,074 to 1,026.
Fresh used almost every address only once and its first check took
slightly longer. A residual product trace still requires interpolation
and sampled proof checks across the larger domain.

## Successive assignments

The following two historical measurements of successive assignments
and warm proposal growth use 64-bit cells for private digits. The
[current comparison](#private-revision-digits) measures 16-bit cells
on both sides of publication.

The [revision benchmark](proof/examples/revision_cost.rs) fixes the
target plan, assignment, nonce and residual proof while changing the
previous assignment. Each product `y = 3x` has an exact order check
`x < y`. The first product and a claimed complement must sum to a
public constant. With a public scale only this final equation stays in
the trace. Making the scale a witness retains all the products.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --example revision_cost
taskset -c 2 proof/target/release/examples/revision_cost
```

Each time includes reading the target opening, checking the supplied
root, choosing the field and producing the complete proof. All results
must match Horner byte for byte. Direct uses the ordinary tape prover.
Cold includes creating and dropping a new [session](PROOFS.md#proving-successive-assignments).
Each warm case first proves the indicated predecessor, submits the
target with a wrong pin, then retries with the correct pin. Only the
successful retry is timed here. Sparse changes the first product input,
dense changes every product input and unused changes one word absent
from all gates. Seven-run medians in milliseconds on Linux i9-12900K
CPU 2, portable release, Rust 1.87.0, `NO_JOBS=1`.

| Products | Scale | Opening | Direct | Cold | Same | Sparse | Dense | Unused | Retained bytes |
| ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | Public | Full | 6.46 | 6.42 | 5.42 | 5.44 | 6.38 | 5.41 | 869,009 |
| 1,024 | Public | Compact | 6.41 | 6.00 | 5.26 | 5.26 | 5.99 | 5.27 | 721,739 |
| 128 | Witness | Full | 7.37 | 7.36 | 7.20 | 7.21 | 7.33 | 7.20 | 109,629 |
| 128 | Witness | Compact | 7.35 | 7.28 | 7.18 | 7.19 | 7.27 | 7.19 | 91,344 |

The public-scale sparse update reuses 2,046 of 2,049 exact checks and
parses three full or two compact tokens. Changing only the unused word
reuses all checks but still changes the commitment. The target tests
585 prime candidates anew. The witness-scale target needs 199 candidates
and 129 active rows. The separately timed wrong-pin attempts stop after
exact checking and hashing. For a dense predecessor they cost 1.23 ms
full and 0.86 ms compact at 1,024 products.

To isolate the effects, running the original benchmark at `5e50345`
gave 9.21 ms for dense full and 7.45 ms for dense compact. Borrowing
the exact words and staging sparse edits primarily saved memory.
With the one-digit parser, this intermediate version took 11.02 and
8.40 ms. Reading decimal blocks brought those times to 6.46 and 6.01 ms
on the same driver. Unchanged full proofs stayed near 5.4 ms.

The following table gives additional peak live heap bytes for a
successful proof, relative to its already checked predecessor. A local
counting allocator tracked requested sizes through the returned proof,
subtracting freed buffers and counting resized allocations at their new
size. This includes field work and proof bytes. It excludes the borrowed
plan and opening, the retained predecessor, allocator metadata and
the stack.

| Products | Scale | Opening | Version | Same | Sparse | Dense | Unused |
| ---: | --- | --- | --- | ---: | ---: | ---: | ---: |
| 1,024 | Public | Full | `5e50345` | 332,260 | 333,451 | 1,151,116 | 332,517 |
| 1,024 | Public | Compact | `5e50345` | 332,260 | 333,310 | 1,003,846 | 332,517 |
| 1,024 | Public | Either | Borrowed | 5,824 | 11,016 | 568,072 | 11,016 |
| 128 | Witness | Full | `5e50345` | 583,534 | 584,725 | 686,001 | 583,791 |
| 128 | Witness | Compact | `5e50345` | 583,534 | 584,584 | 667,716 | 583,791 |
| 128 | Witness | Either | Borrowed | 574,954 | 576,562 | 646,194 | 576,562 |

At 1,024 products the old full session retained 897,721 bytes and the
compact one 750,451. Eliminating the packed tape copy alone removed
262,656 bytes from the proposal. With the sparse proposal, rejecting
an unchanged submission allocates just the 27-byte error string.
Rejecting a dense full submission takes 24 allocation or resize requests,
down from 4,102. That run requested 1,675,299 bytes
cumulatively for the growing replacement arrays versus 1,149,255
before. Their live peak falls because old buffers can be released.
Dense proposals may still hold two complete sets of limbs until the
proof succeeds.

### Growing warm proposals

A cold proof can hand its contiguous limb vector to the session.
Warm proposals only need whole-word reads. At the first growth whose
target covers at least half the words still eligible for numeric
edits, the prover keeps the current limb allocation and appends into
a second vector. Doubling then needs at most one further growth.
Each request after the split omits the frozen prefix. Both allocations
are local to one attempt.

A numeric edit and a spelling-only edit cannot name the same wire.
When either vector grows, the [request](formal/RevisionPressure.lean)
subtracts the other vector’s current length from the private count
before capping the growth. This can shorten only the final request on
each side. With at most 4,096 private wires each side needs at most 11
growth requests. The allocator can reserve additional capacity.

For example, with 4,096 private 512-bit words, consider a full update
with 2,047 spelling-only edits followed by 2,049 numeric edits. In a
local 64-bit Linux release build, the proposal vectors held 614,648
initialized bytes. The cap reduced their reserved capacity from
1,171,456 to 614,672 bytes on both a failed attempt and its retry.
Reversing the edit order can leave unused capacity in a vector that
grew earlier. The cap never shrinks a live allocation. The retained
assignment and its wire indices are unchanged on failure.

On the same 1,024-product full fixture, a dense change stages 2,049
of 2,050 private words. The last two targets are 2,048 and 2,050
words. Each omits 1,024 already staged words of 256 bytes, saving
524,288 cumulative requested bytes. The following wrong-pin calls
compare the private-word growth policy at `9c9efe4` with the split.
The peak column is identical in both runs and includes the 27-byte
error string. Spare capacity counts unused proposal slots in bytes.

| Products | Products changed | Requests | Cumulative before | Cumulative split | Peak live | Spare capacity |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | 1 | 4 | 5,219 | 5,219 | 5,219 | 272 |
| 1,024 | 512 | 22 | 1,117,155 | 855,011 | 561,187 | 278,256 |
| 1,024 | 1,024 | 24 | 1,674,755 | 1,150,467 | 561,731 | 272 |
| 1,000 | 501 | 20 | 560,003 | 428,931 | 282,563 | 5,712 |
| 768 | 385 | 20 | 559,075 | 428,003 | 281,635 | 68,816 |

A local counting allocator summed the new requested size on each
allocation or resize and tracked the live difference from call entry.
The dense successful retry requested 1,698,184 bytes before and
1,173,896 after, with the same 567,528-byte peak. The checked full
session retained 869,009 bytes in both runs. The cold retry requested
1,991,645 bytes in both. Allocator rounding is separate. Summing
`malloc_usable_size` on glibc 2.35 gave dense wrong-pin peaks of
561,760 and 561,768 bytes. These measurements exclude allocator
metadata, internal resize temporaries and the stack, including the
additional local vector header.

The comparison covered 164 wrong-pin calls and their successful
retries across full and compact openings, with public scales at 640,
768, 1,000, 1,023, 1,024 and 1,152 products and a private scale at
128. It included unchanged, sparse, partial, dense and spelling-only
changes. Cumulative requests fell on 91 pairs and stayed equal on the
rest. All 98 malformed cold prefixes had equal totals. Request counts,
requested peaks and session sizes matched throughout. Successful proof
bytes matched fresh Horner proofs. On Linux CPU 2, Rust 1.91.0 release
with `NO_JOBS=1`, the median of three alternating benchmark runs was
5.92 versus 5.93 ms for the dense full retry. The saving is in requested
bytes. Latency was essentially unchanged.

### Private revision digits

A 512-bit private value occupies 32 base-65536 digits. Storing each
digit in two bytes reduces the initialized limb payload from 256 to
64 bytes in both the saved assignment and the pending proposal.
In the [revision benchmark](proof/examples/revision_cost.rs) with
1,024 public-scale products, the session reports 475,409 bytes for
full and 328,139 for compact openings, down from 869,009 and 721,739
respectively. The difference is `2,050 × 32 × 6` bytes in either case.

A local counting allocator compared the change against `1528582` on
Linux CPU 11 with Rust 1.91.0, release optimization and `NO_JOBS=1`.
Saved counts live heap requests owned by the compiled session and
its accepted assignment. Extra counts the maximum increase during
the next successful proof, including the proposal, proof work and
returned bytes. Both columns count allocated capacity. They exclude
the caller's plan and opening, allocator overhead, internal resize
temporaries and stack storage, including the 64-byte narrowing buffer.

| Compact edit | Saved bytes before → after | Extra peak bytes before → after | Proof ms before → after |
| --- | ---: | ---: | ---: |
| 8 adds, 16 bits | 305 → 251 | 6,060 → 6,006 | 3.101 → 3.110 |
| 8 adds, 64 bits | 545 → 329 | 6,276 → 6,060 | 0.873 → 0.873 |
| 4,094 adds, 512 bits | 1,146,865 → 360,625 | 1,127,856 → 341,616 | 2.158 → 2.188 |
| Cancel at first gate, 512 bits | 1,146,865 → 360,625 | 15,104 → 14,336 | 0.783 → 0.774 |
| One of 16 chains, 512 bits | 291,642 → 91,962 | 42,722 → 18,146 | 1.226 → 1.230 |
| 128 private products, 512 bits | 36,402 → 11,442 | 375,756 → 350,796 | 4.883 → 4.888 |

The add chains increment by public one. Changing the input from
2 to 3 changes every result. Replacing the constant by zero and the
first add by a multiply leaves all results unchanged. The private
products use a supplied multiplier of one. These cases end with a
check that the scale is at most the last result. In the mixed case
each chain has 64 additions. Changing the first source from
`2^512 − 70` to `2^512 − 65` gives the largest representable last
result. The other 15 chains reuse all 960 checks.

Each timing is the median of five alternating runs of nine measured
proofs after a warmup, with the residual layout and a nonce of 32
bytes equal to 13. Each cycle rejected a wrong pin, retried the
predecessor, proved the edit and restored the predecessor. Successful
retries and edits matched fresh Horner proofs. For the long add
chain, saved plus extra fell from 2,274,721 to 702,241 bytes.
The wrong-pin attempt, which ends after exact checking and hashing,
slowed from 0.588 to 0.652 ms. The short 16-bit chain saved only
108 bytes in total. Proof work dominates its peak.

### Batching revision bytes

The session reads every wire for each commitment, even when every
exact check can be reused. The [revision reader](proof/src/tape/revisions.rs)
now emits whole words through one 8 KiB stack buffer. This scratch
belongs to the emitting call and leaves scope before the field work.
The heap measurements above and the initialized vector bound in
[RevisionPressure](formal/RevisionPressure.lean) exclude stack storage.

The following local measurements compare `7b0b908` with batched
emission on Linux i9-12900K CPU 11, Rust 1.91.0 release optimization,
`NO_JOBS=1`. Each entry is the median of five alternating runs of
seven measured calls after warmup. The target compact assignment,
nonce (32 bytes equal to 13) and residual proof stayed fixed within
each comparison. The measured proof includes exact checking, the
integer commitment, fresh field work and publication.

| 512-bit compact opening | Before (ms) | 8 KiB (ms) |
| --- | ---: | ---: |
| Same input | 1.918 | 1.762 |
| One edited source | 1.909 | 1.787 |
| Edit cancelled at the first multiply | 1.925 | 1.782 |
| All sources edited | 2.318 | 2.178 |
| One edited source, rejected pin | 0.254 | 0.133 |
| One edited source, seven-wire control | 1.543 | 1.542 |

The large plan has 64 independent chains of 62 increments by one,
with public constants 1, 0 and 100. The last chain starts with a
multiply by zero in place of its first increment. Each final result
must be at most 100. The target has all inputs equal to 2. The prior
changes the penultimate input, last input or all inputs to 3.
The single edit reuses 3,969 of 4,032 checks. The seven-wire control
uses two chains of one step. Each successful edit follows a rejected
pin for the same target. Statements and proof bytes matched the
original build and fresh Horner proofs.

The single edit took 1.858 ms with 4 KiB of scratch and 1.767 ms
with a 16 KiB buffer for large inputs. Doubling the 8 KiB budget
saved another 0.020 ms in this comparison. The seven-wire control
shows little benefit from batching.

### Sparse edits and full records

On the [revision benchmark](proof/examples/revision_cost.rs), changing
one product and the complement reuses 2,046 of 2,049 exact checks.
In a separately instrumented run of `d8b3626`, the entire integer
gate walk, including the three required checks, took 2.3 µs for full
input and 2.5 µs for compact input. Reading the full record took
162 µs. A separate trial building a list of gate positions for each
private wire needed 12,302 bytes of indices and 11 µs of setup on top
of 16 µs for the tape. Even eliminating the whole walk would save
less than 0.05% of a successful proof here. The session keeps the
original walk.

The [full reader](proof/src/record.rs) can advance across a block of
graphic ASCII without a whitespace test on each Unicode scalar. Every
skipped byte is a complete non-separator. The remaining suffix uses
the ordinary Unicode whitespace predicate, including vertical tabs.
An invalid field still stops reading before the next field is parsed.

| Products | Opening | Prior | Proof ms before → after | Rejected pin µs before → after |
| ---: | --- | --- | ---: | ---: |
| 1,024 | Full | Same | 5.357 → 5.242 | 234.8 → 126.9 |
| 1,024 | Full | Sparse | 5.358 → 5.246 | 234.1 → 125.3 |
| 1,024 | Full | Dense | 6.017 → 5.891 | 877.8 → 752.2 |
| 1,024 | Compact | Sparse | 5.204 → 5.210 | 84.9 → 84.3 |
| 128 | Full | Sparse | 7.241 → 7.219 | 33.2 → 21.0 |

These are medians of three alternating runs of `revision_cost` against
`d8b3626` on Linux i9-12900K CPU 2, Rust 1.91.0 release optimization
and `NO_JOBS=1`. Each run times seven calls after warmup. The long
decimal tokens make scanning visible. The compact grammar has its own
reader. Every successful retry matched the fresh Horner statement
and proof bytes.

## Late 254-bit projection

```sh
cargo run --release --locked --manifest-path proof/Cargo.toml --example replay
```

Each fixture first evaluates exact integers. A digest of the fixed
operation sequence, shape and two independent input columns then selects
a 254-bit prime. The benchmark graph is deterministic. Its two inputs
determine every intermediate. The [application runner](proof/src/record.rs)
also binds the recorded values at nondeterministic cuts.

The benchmark compares four handoffs. A conversion pass reduces all ten
columns into Montgomery representation. Replay reduces two inputs and runs
the eight arithmetic gates again. A fused loop computes both representations
at once, which requires the field to be known earlier. The in-place handoff
keeps ordinary canonical words and reduces only exceptions. It requires
retaining the integer columns and consuming or separately preserving them.
All strategies check their output against the original exact values.

Median milliseconds on one pinned i9-12900K hardware thread. The workload
has 65,536 rows and 524,288 scalar operations. Handoff, conversion and
replay are incremental costs. Fused is a total.

| Input bits | Escaped results | Exact | In-place handoff | Full conversion | Field replay | Exact + replay | Fused |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 0 | 3.270 | 0.889 | 9.596 | 7.707 | 10.982 | 10.020 |
| 13 | 0 | 3.284 | 0.889 | 10.017 | 7.611 | 10.902 | 10.055 |
| 30 | 131,072 | 26.708 | 12.427 | 17.758 | 7.546 | 34.125 | 34.115 |
| 60 | 262,144 | 59.870 | 37.028 | 38.450 | 7.719 | 67.581 | 67.108 |

Committing the inputs took 1.33–1.41 ms. Prime selection took 0.42–1.18 ms
over these four fixtures. Those one-time measurements are separate from
the timed loops. The in-place measurement times a scan after restoring
the test buffer outside the interval. It excludes a copy and excludes
conversion to Montgomery form. Timings depend on cache state.

All selected moduli exceed 2^253. A nonnegative word below this threshold
is already canonical. Escape handles and large inline values take the slow
path. In an FFT, multiplying ordinary field data by a Montgomery twiddle
preserves the ordinary scale. A [round-trip test](proof/src/field.rs)
compares both representations coefficient by coefficient after each
transform. A product of two ordinary data elements needs separate handling.
The in-place handoff is a benchmark path. The production replay command
currently converts all recorded wires.

## Fixed 64-bit comparison

```sh
cargo run --release --locked --manifest-path proof/Cargo.toml --features comparison --example replay -- --fixed
```

[The benchmark](proof/examples/replay.rs) uses the actual No word, integer
pool and Winterfell Goldilocks field. Two input columns feed four multiplies
and four additions over 65,536 rows, or 524,288 scalar gates. The graph
forms `z = x*y+x`, `t = z*z+y`, `u = t*t+z`, `v = u*u+t`. Input bit
width is fixed per run. Every run checks all ten residue columns for equality.

- **Reduce** converts all ten materialized columns using the mathematical
  limbs of each value, including escaped integers.
- **Replay** converts only the two inputs and recomputes eight columns.
- **Fused** carries exact values and residues through the same gate loops.
  This requires knowing the field at the start.

Median milliseconds on one pinned i9-12900K hardware thread.

| Input bits | Interned results | Exact | Reduce only | Replay only | Exact + reduce | Exact + replay | Fused |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 0 | 3.361 | 1.225 | 0.553 | 4.578 | 3.912 | 4.137 |
| 13 | 0 | 3.401 | 2.279 | 0.569 | 5.667 | 3.967 | 4.001 |
| 30 | 131,072 | 23.305 | 6.073 | 0.651 | 29.457 | 23.835 | 27.037 |
| 60 | 262,144 | 50.236 | 13.908 | 0.663 | 64.523 | 50.163 | 50.676 |

The extra field pass cost 16.5–16.7% of the exact pass for inline values
and 1.3–2.8% when values spilled. On an arm64 Mac the corresponding
figures were 20.3–21.2% and 0.4–0.8%. The fused and two-pass totals were
close in several cases. Each total is measured directly. Independent
medians need not add. Timings interleave eleven measured runs per strategy
after warmup, reusing preallocated columns and creating a fresh integer pool
per run. They exclude input generation, pool destruction, search, reverse
accumulation, integer proof constraints and proof generation. A different
mix of input columns, gates, integer sizes and sharing can move the crossover.

## Retaining rows for batch openings

The [prover](proof/src/field/merkle.rs) keeps the exact ordered rows and
caches subtree roots starting at groups of four. At length N ≥ 4 this
retains N/2−1 hashes of the original 2N−1. For each requested row,
reconstructing missing siblings costs at most three leaf hashes and one
parent. A fully queried group needs no reconstruction. The same rule
applies to the five-column table and every one-column FRI layer. Opening
consumes each tree and releases the table before the prover's self-check.

The [CPU example](proof/examples/query_cost.rs) checks both layouts against
the full-record Horner proof and runs both linked and sampled verification.
It times fresh compact proving from a parsed plan, including the self-check,
and reports the two external verification times separately. Run on demand.

```sh
cargo build --locked --release --manifest-path proof/Cargo.toml --example query_cost
taskset -c 2 proof/target/release/examples/query_cost 5
```

Residual proof medians in milliseconds after one warmup on an i9-12900K,
portable rustc 1.91.0 release. Compare within a row because each plan
selects its own prime. The baseline is `415c7d0`.

| Active / extended | Baseline ms | Four-row ms | Baseline peak bytes | Four-row peak bytes |
| ---: | ---: | ---: | ---: | ---: |
| 0 / 8 | 7.12 | 6.99 | 7,448 | 5,592 |
| 1 / 8 | 0.68 | 0.66 | 7,448 | 5,592 |
| 25 / 128 | 1.17 | 1.15 | 122,030 | 93,198 |
| 1,024 / 4,096 | 18.52 | 19.25 | 1,909,412 | 1,277,176 |
| 4,096 / 16,384 | 66.81 | 68.65 | 7,107,648 | 4,748,024 |
| 9,216 / 65,536 | 268.58 | 269.95 | 27,565,872 | 18,127,592 |

Peak bytes came from a separate instrumented build counting live Rust
allocation sizes above the starting heap, from fresh compact parsing
through return of the proof. This includes Vec capacity and excludes
allocator overhead, stack and RSS. At 65,536 extended rows the live
increment at query selection fell from 27,269,440 to 17,831,160 bytes.
Peak occurred during the first opening. At 128 rows it occurred during
self-verification. Reusing two wires in 4,096 squarings gave a similar
drop from 7,106,352 to 4,746,728 peak bytes.

The largest case rebuilt 2,980 leaves and 992 parents for 1,012 queried
table rows. Another 7,300 FRI reads rebuilt 14,072 leaves and 4,400
parents. Keeping the field values avoids a new interpolation pass.

### Packing rows and parents for BLAKE3

The largest residual case commits 196,604 leaves before rebuilding any
opening paths. Packing each tagged input into a single slice lets BLAKE3
hash it in one call. A pass over a tree reuses one row buffer of
`72 + 32 × width` bytes, 232 for the table and 104 for FRI. Parent
inputs use 81 stack bytes. Allocation and prefix setup are included.

The table gives median proof times in milliseconds. The same CPU example
ran against `d36ef6c` and the packed library, alternating order over nine
repetitions after warmup on a shared i9-12900K with portable rustc 1.91.0.
To time either build use
`NO_JOBS=1 taskset -c 10 proof/target/release/examples/query_cost 9`.

| Product side | Residual baseline | Residual packed | Expanded baseline | Expanded packed |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.699 | 0.692 | 0.705 | 0.691 |
| 5 | 1.197 | 1.139 | 1.208 | 1.169 |
| 64 | 71.253 | 65.625 | 141.261 | 135.895 |
| 96 | 273.012 | 257.506 | 278.047 | 270.432 |

The smallest differences are within host noise. At side 96, linked
verification of the residual proof fell from 14.903 to 13.964 ms and
sampled verification from 10.716 to 9.866 ms. Both builds produced
identical statement and proof bytes across all 18 cases in the example.

## Residual proofs on CPU and GPU

The [standalone driver](proof/bench/residual.rs) compares three ways
to produce the same proof from a fresh compact opening. The CPU path
uses the ordinary tape prover. **Extension** moves interpolation,
coset shift and evaluation of the five columns to
[CUDA](proof/bench/residual.cu). **Resident** also keeps a device copy
of those columns through composition. Only this driver links CUDA.
The default prover and the verification paths remain on the CPU.

```sh
cargo test --locked --release --manifest-path proof/Cargo.toml --features bench --lib
CUDA_VISIBLE_DEVICES=1 NO_JOBS=1 taskset -c 2 bash proof/bench/residual.sh 5
```

Select one idle GPU by index or UUID. The script builds for `sm_89`
with `NVCC` or `/usr/local/cuda/bin/nvcc`. Before each host build's
run it checks five consecutive samples for zero compute and memory
utilization and stable free memory. After the odd repeat count, optional
arguments choose multiplication table sides from 1 to 96. Affine replay
recovers one axis from repeated addition. The other axis uses private
inputs and equal products share wires. A table of side *s* has *s*²
residual multiplications. Each plan fixes its own root and prime.

The order of work matters. Both GPU paths return the extended columns
to the CPU for the table commitment. The CPU derives the outside point
and runs the reverse tape to open those columns. These claims fix the
composition weights. The resident path then supplies those parameters
to CUDA without uploading the columns again. The CPU commits to the
returned composition column and runs FRI.

On a coset of size `4n`, the product of all `x − z` at the outside
point `z` is `z^(4n) − shift^(4n)`. The host inverts this product.
A tree in the retired FFT scratch combines the denominators, then
propagates the inverse to its leaves. For a parent product `ab`, the
two child inverses are `b/(ab)` and `a/(ab)`. Each GPU thread then
evaluates one [composition](PROOFS.md#checking-changes-across-products)
row. Both GPU paths reserve the same 17 MiB workspace at startup for
up to 16,384 padded rows. That count excludes the CUDA context.

Every proof must match the full-record Horner statement and proof bytes
and pass both linked and sampled CPU verification. The script also
compares binary output across host builds. The timer starts with a
parsed plan and includes compact decoding, integer commitment and
field selection, the whole extension, composition, FRI and the prover's
self-check. The two external verification timings are separate. Each
path runs once for warmup, then the starting path rotates.

Median total proof time in milliseconds over five repetitions with
Rust 1.91.0, CUDA 12.8 and an RTX 4090. One i9-12900K thread was pinned
to CPU 2. Native uses `-Ctarget-cpu=native`. The host was shared.
Two standby contexts held device memory. Every preflight sample reported
zero activity and 22,380 MiB free. Small differences include host noise.

| Active / padded | Portable CPU | Portable extension | Portable resident | Native CPU | Native extension | Native resident |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 / 2 | 0.682 | 0.714 | 0.781 | 0.679 | 0.708 | 0.785 |
| 4 / 4 | 0.475 | 0.512 | 0.565 | 0.478 | 0.508 | 0.567 |
| 9 / 16 | 2.372 | 2.884 | 2.132 | 2.101 | 2.113 | 2.148 |
| 16 / 16 | 1.248 | 1.273 | 1.321 | 1.667 | 1.301 | 1.403 |
| 25 / 32 | 1.208 | 1.140 | 1.150 | 1.236 | 1.163 | 1.178 |
| 36 / 64 | 2.009 | 1.832 | 1.783 | 2.053 | 1.965 | 1.897 |
| 64 / 64 | 3.678 | 3.514 | 3.452 | 3.722 | 3.545 | 3.477 |
| 256 / 256 | 6.270 | 5.229 | 4.762 | 6.400 | 5.359 | 4.878 |
| 1,024 / 1,024 | 19.367 | 13.885 | 11.927 | 20.071 | 14.258 | 12.106 |
| 4,096 / 4,096 | 68.961 | 42.276 | 33.816 | 70.546 | 43.008 | 33.797 |
| 9,216 / 16,384 | 268.045 | 135.564 | 100.552 | 283.510 | 147.014 | 107.318 |

On the largest native example, CUDA extension took 7.21 ms including
host work and transfers. Moving composition to the same device reduced
its time from 37.50 to 1.21 ms. CUDA events measured 0.887 ms for
2.5 MiB up, 0.056 ms for powers, 0.377 ms for transforms and
3.293 ms for 10 MiB down. Batch division and blending took 0.114 and
0.036 ms, with another 0.737 ms for the 2 MiB composition column back.
Transfer sizes exclude fixed-size kernel arguments. The resulting
1,135,680-byte proof took 17.29 ms for linked verification and 13.82 ms
for sampled verification. Each timing is an independent median.

At 32 padded rows extension alone was faster in both host builds.
At 64 rows and above the resident path was faster on every measured table.
CUDA setup and workspace allocation added 119–124 ms per process,
before the first resident proof at two padded rows took 1.14 ms.
Cold one-shot proofs can therefore favor the CPU even when the warm
GPU path is faster.

## Padded Gold helper columns on CUDA

On two public examples the [standalone benchmark](proof/bench/README.md)
saved **37–40 ms per warm proof** by extending all 27 helper columns
on CUDA. In the pilot, context creation and device setup together cost
82–104 ms per process, excluding host table generation. That exceeds the
saving on a single proof.

Pilot medians in milliseconds cover warm issuance from admission through
packet encoding. The timer excludes plan and record reads and external
verification.
The default release build used Rust 1.91.0 and CUDA 12.8 (`sm_89`) on a
shared i9-12900K and RTX 4090. The driver alternated which backend ran
first in each pair. The repeat reversed the workload order. One CUDA
schedule sample on CPU 5 took 596.991 ms.

| Public input | Pinned CPU | Pairs | CPU proof | CUDA proof | CPU helper | CUDA helper |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Seating | 5 | 7 | 251.120 | 213.550 | — | — |
| Schedule 26 | 5 | 7 | 327.367 | 289.905 | — | — |
| Schedule 26 | 2 | 9 | 339.809 | 301.329 | 46.828 | 4.910 |
| Seating | 2 | 9 | 252.675 | 212.829 | 46.701 | 4.806 |

Both inputs had 8,192 helper rows. The helper times include host work and
transfers. In the repeat, kernels took 0.117 ms for seating and 0.119 ms
for scheduling. Transfers took about 0.547 ms to the GPU and 2.10 ms back.
Each control matched every CPU evaluation, tape consumption and proof
byte. The CPU verified every timed proof. These measurements cover only
these two inputs on this host.

A separate smoke test of the final export driver on the same GPU ran
three pairs per input. Context creation alone took 218–225 ms, plus
about 4 ms for device setup. The CPU verifier `no-gold` accepted both
exported control packets against their public plans. Both also passed
`no-lean-projection --verify-gold-relation` with the original public
sources and plans. The table excludes these runs.

Use the benchmark recipe's exact positive seating record. For the
[schedule generator](benchmarks/gold.py), reuse `d` and `driver` from
that recipe and select one available GPU. **Use public data only.**

```sh
PYTHONPATH=benchmarks python3 -c 'from gold import schedule; print(schedule(26), end="")' > "$d/review26.no"
no=${CARGO_TARGET_DIR:-target}/release/no
(
  ulimit -s 65536
  "$no" --air 128 "$d/review26.no" > "$d/review26.plan"
  "$no" --air-witness 128 "$d/review26.no" > "$d/review26.values"
)
for name in seats review26; do
  CUDA_VISIBLE_DEVICES=0 taskset -c 5 "$driver" "$d/$name.plan" "$d/$name.values" 7
done
```

### Extending the eight bit columns

With [`--early`](proof/bench/README.md), the eight bit columns and the
27 helpers share one CUDA workspace and one table upload. The CPU still
commits to the bits before the later packet. Both public inputs used
8,192 rows on the same shared host and release toolchain as above.

The driver ran seating and scheduling with `--early`, then helpers alone
in reverse workload order. Each case used a fresh process and CUDA
context, pinned to CPU 2, with seven alternating CPU/CUDA pairs.
The table reports warm medians in milliseconds. Savings are the median
of CPU time minus CUDA time **within each pair**. The four columns on
the right are separate medians from the `--early` runs.

| Input | Saved, helpers only | Saved, both batches | CPU proof | CUDA proof | CPU bits | CUDA bits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Seating | 41.70 | 55.74 | 256.947 | 201.230 | 13.999 | 1.503 |
| Schedule 26 | 40.66 | 53.42 | 339.617 | 284.737 | 13.733 | 1.495 |

The bit extension includes host work and transfers. CUDA events measured
about 0.173 ms to the GPU, 0.075 ms in kernels and 0.628 ms back. Context
and device setup cost 106–117 ms per `--early` process, exceeding the
savings on a single proof. Every control matched all extended words,
tape consumption and packet bytes. The CPU verified every proof and Lean
checked each saved control against its original public source.

## SIMD and GPU

```sh
CUDA_VISIBLE_DEVICES=1 taskset -c 2 bash proof/bench/run.sh
```

This optional Linux benchmark uses AVX2, CUDA 12.8, one RTX 4090 and a
single i9-12900K hardware thread. Set `NVCC` to override the compiler path.
The script builds for `sm_89` and exercises the comparison prover's 64-bit field.
The benchmark checks every output against the installed Winterfell 0.13.1
implementation using the same Montgomery representation.

Median microseconds for [one batch of butterflies](proof/bench/butterfly.cu).
Each computes `(x+y*w, x-y*w)` with three input and two output arrays.

| Butterflies | Rust reference | AVX2 | GPU resident | GPU round trip |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 0.082 | 0.061 | 1.509 | 20.462 |
| 1,024 | 1.357 | 0.993 | 1.652 | 32.755 |
| 32,768 | 217.035 | 34.283 | 1.932 | 417.770 |
| 262,144 | 1,876.673 | 267.408 | 4.356 | 3,187.729 |
| 1,048,576 | 7,654.668 | 1,260.154 | 10.806 | 12,690.134 |

Median microseconds for [32× coset evaluation](proof/bench/lde.cu) of
four coefficient columns. The first column of timings uses Winterfell's
`evaluate_poly_with_offset`. The [table control](proof/examples/lde.rs)
uses the same precomputed powers, bit-reversed scatter and iterative
butterflies as the AVX2 and CUDA paths, with ordinary Rust field operations.

| Rows per column | Winterfell | Table control | AVX2 | GPU resident | GPU round trip |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 251.513 | 198.882 | 27.994 | 12.177 | 46.040 |
| 1,024 | 5,544.054 | 5,511.340 | 697.845 | 22.513 | 368.461 |
| 8,192 | 57,972.441 | 58,521.309 | 7,175.119 | 81.093 | 2,724.250 |

The GPU timings are warm. Resident measurements amortize launch and
synchronization over repeated calls on the same buffers, which can benefit
from device cache. Round trips copy all inputs and outputs through pinned
memory for each call. Allocation and reusable table setup are excluded.
This measures the forward transform after interpolation. It omits inverse
transforms, commitments, constraint evaluation, FRI and verification.

The small cases favor CPU execution when a transfer is required. For larger
traces, batch columns and keep evaluations on the device through subsequent
stages. Measure the full prover before choosing a dispatch threshold.

## Host-native control and complete proof

CPU code generation matters here. The Rust numbers above used Cargo's
portable release target. Rebuilding the same Rust code on the i9-12900K
with `RUSTFLAGS="-Ctarget-cpu=native"` brought the 1,048,576-butterfly
reference time to **1.203 ms**. The hand-written AVX2 loop took 1.260 ms.
On the 8,192-row extension, Winterfell's reference took 17.399 ms, the
table control 8.593 ms and AVX2 7.175 ms. The original portable comparison
substantially overstates the advantage of hand-written SIMD on this CPU.
The native build is intended for the machine on which it is compiled.

The native exact pass took 3.418, 3.455, 23.466 and 50.102 ms in increasing
input-width order. Replaying added 0.575, 0.598, 0.705 and 0.704 ms
respectively. The choice between fused and replay is close for inline
inputs. Replay keeps modulus selection independent of the exact pass.

The [stage profiler](proof/src/comparison/profile.rs) measures a real inhabitation
proof of 4,095 nested linear applications on a fixed simple signature.
The table shows the median prover run of five, in milliseconds, on the
same pinned hardware thread. The proof is verified after every run.
Trace generation and verification are timed separately from proving.
The other rows are selected inclusive Winterfell spans within proving.

| 8,192 rows | Portable release | Host-native release |
| --- | ---: | ---: |
| Construct term trace | 0.163 | 0.159 |
| **Prove and serialize** | **558.204** | **373.690** |
| Extend execution trace | 160.174 | 101.256 |
| Commit trace | 102.466 | 101.822 |
| Evaluate constraints | 15.929 | 16.171 |
| Evaluate composition columns | 139.850 | 48.865 |
| Commit composition evaluations | 52.757 | 51.978 |
| Evaluate DEEP composition | 36.718 | 9.415 |
| Compute FRI layers | 34.262 | 32.026 |
| **Verify** | **2.599** | **2.582** |

The two commitments take about 41% of native proving time. The two main
extension and evaluation spans take about 40%. A GPU implementation should
measure both together, including transfer and layout costs. Neither the
AVX2 nor GPU experiment is linked into the production prover.

```sh
# Run these commands from the project root on Linux.
taskset -c 2 cargo test --release --locked --manifest-path proof/Cargo.toml --features comparison \
  profile_stages -- --ignored --nocapture
RUSTFLAGS="-Ctarget-cpu=native" CARGO_TARGET_DIR=proof/target/host-profile \
  taskset -c 2 cargo test --release --locked --manifest-path proof/Cargo.toml --features comparison \
  profile_stages -- --ignored --nocapture
```

In a separate interoperability check the portable verifier accepted the
host-native proof of `examples/swap.no`. That proof was byte-identical to
the portable one on this machine.

## Running the tape on the GPU

The [compressed experiment](proof/bench/compressed.cu) consumes a real
52-byte instruction stream. Twelve shared linear operations update two
registers. The final multiplication defines a third column `z`. The
[reference](proof/examples/compressed.rs) generates the test data,
interpolates every column independently and checks all linear intermediates.
The GPU computes inverse FFTs, a 32× extension and the quotient

```
Q(X) = (a(X) b(X) - z(X)) / (X^n - 1)
```

where `a` and `b` are the final linear forms. An explicit four-point test
uses `a = b = X^3`, giving `z = X^2` and `Q = X^2`. Identity on the trace
domain alone does not make the product agree off-domain.

All four modes return the same quotient. The validation pass also reads
back the product extension and checks both arrays against Winterfell.
This extra diagnostic copy is outside the transfer timings. Fixed-domain
tables are loaded once. Warm medians on the second RTX 4090, 8,192 rows,
with 2,097,152 bytes of quotient data returned in every mode follow.

| Uploaded | Columns transformed | Upload bytes | Resident µs | Round trip µs |
| --- | ---: | ---: | ---: | ---: |
| All columns | 15 | 983,040 | 277.2 | 1,225.8 |
| Inputs, final linear forms and product | 5 | 327,680 | 126.3 | 880.6 |
| Inputs, product and tape | 3 | 196,660 | 99.6 | 818.0 |
| Inputs and tape | 3 | 131,124 | 102.2 | 798.2 |

With only inputs and tape, the GPU first constructs the product column
on the original domain. It replays the linear part in registers on the
extended domain and subtracts the separately extended product. The upload
falls by 86.7% relative to sending all columns. Including the identical
quotient download, total transfer falls by 27.7%. Against the three-column
baseline the upload saving is 33.3% and the time saving is smaller.

This experiment checks field arithmetic. It does not time device-side
commitments or FRI. The reference process builds all columns for comparison.
A production compiler must first establish which wires can be inlined
without increasing the degree or changing the statement.

## Parallel checking at public cuts

```sh
python3 proof/bench/tiles.py target/release/no proof/target/release/no-proof
```

The 256-bit [Pythagorean case](examples/pythagoras.no) uses ten tiles and
six public links. Peak width is 94 of 126 columns per tile. The ordinary
single-table prover exceeds its 254-column limit on this plan. Median
milliseconds of seven process invocations on the i9-12900K, including
command startup and file I/O, follow.

| Worker cap | Full-data replay | Prove and self-check | Verify |
| ---: | ---: | ---: | ---: |
| 1 | 2.219 | 35.975 | 17.293 |
| 2 | 2.391 | 29.768 | 11.643 |
| 4 | 2.429 | 21.134 | 7.404 |
| 8 | 1.686 | 16.242 | 5.787 |

The ten gates make five chunks at a cap of eight. The 1,344,422-byte
bundle for the `NO-NAT-1` plan was byte-identical across all four settings. Parallelism helped
the STARK operations. The plain replay job is too small to pay for thread
startup on this example. Verify time scales with the number of tiles.

## FRI draw count

A single process run for each measurement on Apple silicon used a
512-bit plan alternating `mul 0 1 2` and `add 0 1 2` with inputs
`2 2 4`. Both versions used the same root at each size. The comparison
includes process startup, full integer opening, and proof I/O. The
change of transcript version changes the sampled positions too.

| Ring rows | 64 draws, bytes | 512 draws, bytes | 64 draws, verify ms | 512 draws, verify ms |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 7,328 | 7,328 | 4.82 | 4.29 |
| 256 | 64,832 | 175,040 | 4.68 | 6.15 |
| 4,096 | 174,848 | 698,688 | 5.97 | 11.64 |
| 16,384 | 253,824 | 1,107,328 | 9.71 | 18.83 |

The batch opening shares repeated cells and siblings. The 512-draw
format is required by the current verifier. See [the sampling
bound](SOUNDNESS.md#many-round-bound-for-inputs-far-from-the-code)
for the distance assumptions behind this choice.

### Ordered domain positions

The [verifier](proof/src/field/deep.rs) keeps the powers
`g, g², g⁴, …, gᴺ` of the generator for the current N-point domain.
Each fold drops the first entry. At most 18 field elements (576 bytes)
are needed for the supported sizes. The table belongs to one verification
call, even when the same plan or [prepared opening](#repeated-projection-checks)
is used again.

For increasing exponents the cost of advancing is one multiplication
per set bit of the gap. Equal exponents cost none. The composition
check visits positions in ascending order. After authentication, the
fold check visits lower-half indices i in descending order, so the
inverse positions use increasing exponents `n − i` on a layer of size n.
The proof byte order, transcript and number of checked pairs stay fixed.

Compare with `3990fb2` using the same [trace harness](proof/examples/trace_cost.rs)
in each checkout.

```sh
cargo build --release --locked --manifest-path proof/Cargo.toml --example trace_cost
taskset -c 2 proof/target/release/examples/trace_cost 5 16 8 64 1024
```

Five-run medians in milliseconds for `Products,Expanded,compact` on a
shared i9-12900K with portable rustc 1.91.0. The digest-first column
includes integer validation and field selection. Warm checks reuse
the same prepared opening. Small domains showed little change.

| Products | Digest first, direct powers → ordered | Warm, direct powers → ordered |
| ---: | ---: | ---: |
| 8 | 1.175 → 1.176 | 0.311 → 0.283 |
| 64 | 1.795 → 1.541 | 1.601 → 1.360 |
| 1,024 | 8.501 → 7.341 | 7.056 → 5.935 |

## Repeated LF replay

The [entry benchmark](tests/bench/bench_statement.rs) compares three
places to begin checking a canonical `NO-LF-1` graph. The file snapshot
is already in memory. **Fresh** checks the imports and entry on each
attempt. **Imports** clones a checked import snapshot and checks the
entry. **Statement** reuses a [checked prefix](LF.md#replaying-one-statement-repeatedly)
and checks all remaining obligations. The last two columns exclude
one-time preparation.

```sh
cargo test --release --locked -p no --lib --features bench statement_cost -- --ignored --nocapture
```

Each source has 500 unrelated entry definitions and 500 more in a
private import. A public definition uses a numeral from that import.
The binding case supplies it directly, the query checks one ground
answer and the dependent case also checks a declaration and a query
that depend on the supplied binding.

The kernel keeps declarations in order of their syntax addresses. A
binary search recovers the spelling of a constant. Rewinding to a
statement removes only declarations appended since its mark, including
constructor and eliminator metadata. Earlier global names stay indexed.

Median microseconds per attempt on Linux CPU 15, i9-12900K, Rust 1.91.0.
Each cell compares the kernel at `92ca81f` with the ordered table.
Seven runs alternated the two builds, with nine batches per run.

| Obligations | Fresh | Imports | Statement |
| --- | ---: | ---: | ---: |
| Binding | 907 → 899 | 313 → 295 | 7.62 → 3.75 |
| Query | 902 → 879 | 327 → 303 | 10.01 → 6.27 |
| Binding then dependent query | 906 → 876 | 332 → 307 | 15.08 → 9.50 |

A separate control with only eight unrelated definitions per file saw
little change. With 2,000 per file, a failed dependent query dropped
from 16.43 to 3.82 µs and the next valid text retry from 10.70 to 3.61 µs.
The error and the next proof graph matched the original replay.

In a separate allocation count on the 500-definition inputs, the
binding case requested 1,895,854, 820,815 and 6,155 bytes per attempt
respectively. Additional live heap at peak was 567,826, 492,036 and
2,946 bytes.
These counts cover requested allocation sizes during replay, excluding
retained inputs, snapshots, allocator overhead and stack space. A new
entry revision requires preparing its own statement.

## LF conversion

Run the [benchmark](tests/bench/bench_nbe.rs) from the repository root.

```sh
cargo test --release --locked -p no --lib --features bench conversion_cost -- --ignored --nocapture
```

The kernel test parses and checks each fixture once, then repeatedly compares
the same two declarations. Each conversion starts with a fresh semantic
arena. The syntax arena retains capacity but drops temporary nodes.
The baseline uses the independent substitution check from `%norm`.

Median microseconds per successful equality comparison across nine batches
on macOS arm64 with Rust 1.87.0, optimizations and overflow checks enabled.

| Input | NbE | Substitution | Temporary syntax nodes from substitution |
| --- | ---: | ---: | ---: |
| Capture under 8 binders | 0.844 | 0.401 | 36 |
| Capture under 32 binders | 1.708 | 3.923 | 528 |
| Capture under 128 binders | 6.150 | 77.791 | 8,256 |
| Two normal lambdas, depth 128 | 5.509 | 1.329 | 0 |
| 8 nested doublings | 1.524 | 15.975 | 765 |
| 16 nested doublings | 2.701 | 3,994.166 | 196,605 |
| Two applications of `perm9` to digits 1…9 | 11.220 | 17.224 | 1,168 |

The closures keep a captured value at one stable level. Entering each
binder extends the environment. Direct substitution repeatedly rewrites
the remaining binders. In `twice x = add x x`, the two reads force
one shared argument. The substitution baseline recomputes the operand.
Already-normal lambdas need neither operation and favor the simpler walk.

NbE creates semantic values and environment nodes but no new syntax
nodes in these comparisons. The test measures the combined evaluator,
including memoization and direct comparison. It does not isolate the
choice of environment structure or estimate whole-program runtime.

### Checking a quoted call

For `%norm`, the substitution check independently reduces both terms.
Previously it restarted head reduction for every function prefix of a
neutral call. With 2,048 arguments and a common opaque head this spent
4,196,350 extra steps. Comparing the already reduced prefixes takes
2,047 steps. The minimum file budget fell from 4,245,519 to **51,216**.
At 51,215 the checker still reports exhaustion.

```sh
python3 -c 'print("f : " + "nat -> " * 2048 + "nat\n%norm f" + " 0" * 2048 + " : nat")' > call.no
target/release/no --steps 51216 call.no
```

Median end-to-end milliseconds, including startup and output, on Linux
CPU 8 of an i9-12900K. Rust 1.87.0 release builds ran in shuffled order
for nine rounds after a warmup, with ample fuel to compare the output.
The reference used the LF checker at `e9fa983`.

| Input | Restart each prefix | Reuse reduced prefixes |
| --- | ---: | ---: |
| Call above | 21.08 | 3.36 |
| Same arity with one grouped parameter declaration | 20.05 | 2.21 |
| Stuck two-way case followed by 256 arguments | 16.84 | 1.38 |
| `examples/isomorphism.no` | 14.70 | 14.62 |
| `examples/data.no` | 0.92 | 0.98 |

Only the walk over the retained prefixes has a linear step count.
Reductions inside arguments, substitution and type checking still
depend on the terms involved.

## Filtering a finite answer space

Can the first answer arrive before we know how many there are?
The [test-only control](src/solver/ambient.rs) uses the solver's
literal bounds on each original query variable. It sorts and merges
overlapping intervals across clauses, then ranks their Cartesian
product. A repeated variable has one coordinate. A sparse Fisher–Yates
shuffle stores only the positions changed by earlier removals.

For each proposed tuple the control grounds clause parameters, trying
private coordinates until one completion passes the LF checker or all
possibilities fail. It retains the pending rank, clause and private
offset across a yield. Missing bounds, unsupported goals and checking
errors cannot remove a key as absent. This experiment covers direct
scalar queries and projected arithmetic clauses whose finite domains
fit the solver's windows and whose products fit a machine index.
Exhausting those rows establishes no general LF completeness result.

Under fair bits and exact membership, the [prefix law](formal/README.md#filtering-a-uniform-permutation)
gives each remaining answer probability `1/r` when `r` remain. The Rust
test checks all 24 permutations of four candidates with 2, 1, 0 and
3 witnesses, both continuously and with one row per resumption.

```sh
cargo test --release --locked --bin no ambient
taskset -c 3 cargo test --release --locked --bin no --features bench ambient_cost -- --ignored --nocapture
```

The following historical measurements use `b6e5472`. Median microseconds
over three passes of seeds 0 through 30, alternating execution order on
a Linux i9-12900K, Rust 1.91.0. Both methods start with the projected
program. Times include planning, checking and collecting the requested
answers. **Census** runs the [`--draw-answers`](RELATIONS.md#drawing-distinct-scalar-answers)
implementation at that revision. The benchmark follows the dispatch
of the revision being built.
**Ranks** counts proposals before and including the first success.
**Peak** counts live swap entries over full enumeration, excluding
allocator capacity, solver state and output.

| Case | Keys / candidates | First census | First lazy | Ranks | All census | All lazy | Peak |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Dense | 256 / 256 | 1,259 | 9 | 1 | 1,288 | 384 | 68 |
| 16 witnesses per key | 32 / 32 | 3,437 | 7 | 1 | 3,438 | 92 | 8 |
| Signed projection | 14 / 28 | 4,592 | 40 | 2 | 4,581 | 318 | 8 |
| Pythagorean triples | 2 / 576 | 456 | 214 | 175 | 459 | 652 | 148 |
| Two points, enclosing interval | 2 / 4,096 | 5 | 321 | 1,159 | 5 | 1,152 | 1,031 |
| Two points, interval union | 2 / 2 | 5 | 2 | 1 | 5 | 3 | 0 |
| Diagonal | 64 / 4,096 | 317 | 17 | 28 | 335 | 1,590 | 1,031 |

The union skips all 4,094 integers between 0 and 4,095 in the two-point case.
It cannot express the diagonal constraint that two independent arguments
coincide. Full traversal there costs almost five times as much as the
census.

### Ranking correlated coordinates

The [affine experiment](src/solver/ambient.rs) asks each clause's
[forest](src/affine.rs) which query slots share a representative. It
groups slots only when all viable alternatives agree on their relative
signs. For example, `y = x + 1` and `y = x + 2` have the same sign
but different offsets. A clause with a fixed pair fits either sign.
Unrelated coordinates or conflicting signs retain separate axes.

Within a group, keep one original coordinate `x` and the offsets
`dᵢ = yᵢ − σᵢx`, where `σᵢ` is +1 or −1. Merge the intervals for
`x` separately for each offset vector. Every tuple determines its own
offset vector, so the groups of intervals are disjoint even when many
clauses can establish a tuple. The sampler recovers every original
coordinate before testing membership. It still checks hidden choices
and LF evidence. For [one correlated group](formal/README.md#ranking-one-correlated-group),
Lean derives the interval union, rank inversion and projection coverage
from the decoded scalar alternatives. The Rust planner's choice of
groups and extraction from LF remain outside the proof.

Historical medians in microseconds at `1723770` use the same trial
protocol, pinned to CPU 11.
Each pair compares independent interval unions with affine coordinates.
**Rows** counts ground membership attempts and integer pool rewinds over
full traversal. **Copied slots** counts heap entries copied for those
attempts. **Peak** counts live shuffle entries as above.

| Case | Keys | Ranks available | First | All | Rows | Copied slots | Peak |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Diagonal | 64 | 4,096 / 64 | 14 / 6 | 1,600 / 173 | 4,096 / 64 | 28,672 / 448 | 1,031 / 17 |
| Reflected sum | 64 | 4,096 / 64 | 39 / 6 | 2,939 / 165 | 4,096 / 64 | 61,440 / 960 | 1,031 / 17 |
| Signed shift | 57 | 4,096 / 57 | 157 / 12 | 6,474 / 347 | 4,096 / 57 | 90,112 / 1,254 | 1,031 / 15 |
| Translation then reflection | 13 | 4,096 / 13 | 282 / 7 | 4,351 / 58 | 4,096 / 13 | 106,496 / 338 | 1,031 / 4 |
| Overlapping clauses | 48 | 600 / 48 | 51 / 17 | 2,269 / 257 | 3,512 / 128 | 53,856 / 1,920 | 154 / 12 |
| Pythagorean triples | 2 | 576 / 576 | 223 / 219 | 681 / 652 | 576 / 576 | 16,128 / 16,128 | 148 / 148 |

The nonlinear triangle still explores every pair. Its census finished
in 482 µs in the affine comparison. Lazy rank filtering remains a test
control. The [independent scalar case](RELATIONS.md#independent-scalar-fields)
can establish complete support without walking every path.

### Probing the first answer

The [first-answer experiment](src/solver/first.rs) compares the
`--draw-answers` path with a lazy permutation of a finite cover of
the visible tuples. It checks one private assignment per resumption.
Each affine class uses an existing public coordinate if possible,
otherwise one private coordinate. Inverse views recover the other
clause parameters before checking all the original goals. The planner
also uses [sparse runs](src/scalar/projection.rs) for disjoint intervals,
holes and the solver's signed product gaps.

```sh
cargo test --release --locked --bin no --features bench solver::ambient::first
taskset -c 11 cargo test --release --locked --bin no --features bench first_answer_cost -- --ignored --nocapture
```

These measurements precede direct selection from independent domains.
Times in µs include fresh parsing and kernel setup, planning, search,
validation, answer construction and teardown. **Rows** counts attempted
clause assignments through the first hit or exhaustion. **LF checks**
and **LF µs** give census / probe costs from separate instrumented runs.
The census also reads back each typed key. Runs alternate which method
goes first over seeds 0 through 30. Values are medians of three such
medians on Linux, i9-12900K CPU 11, Rust 1.91.0.

| Query | Keys / ranks | Census | Probe | Rows | LF checks | LF µs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 witnesses per key | 32 / 32 | 1,508 | 45 | 1 | 512 / 1 | 863 / 2 |
| Only last private value works | 3 / 3 | 66 | 43 | 8 | 3 / 1 | 7 / 3 |
| Overlapping constructors | 12 / 12 | 18,243 | 95 | 17 | 416 / 1 | 837 / 3 |
| 12 private affine links | 12 / 12 | 1,802 | 271 | 15 | 24 / 1 | 556 / 27 |
| Signed × natural rectangle | 12 / 12 | 85 | 40 | 1 | 12 / 1 | 24 / 2 |
| Distant signed literals | 2 / 2 | 728 | 75 | 2 | 40 / 1 | 179 / 6 |
| Product with a wide gap | 6 / 6 | 205 | 82 | 1 | 6 / 1 | 22 / 4 |
| Mixed witness counts | 3 / 4 | 225 | 60 | 3 | 6 / 1 | 15 / 4 |
| One viable key | 1 / 24 | 210 | 388 | 625 | 48 / 1 | 95 / 3 |
| Empty support | 0 / 512 | 28 | 233 | 512 | 0 / 0 | 0 / 0 |

Early hits save repeated LF checks. When just one of 24 candidates
works, the median draw tries 14 candidates and the 90th percentile
reaches 961 private rows. An unresolved check leaves the current
rank pending. A failed private assignment alone cannot reject a key.

For one clause with independent unary bounds and exclusions, a
nonempty private product supplies a witness at every public rank.
The test checks each first rank of two such rectangles against the
census, in numeric tuple order. Rejections can change seed identity.
With witness counts 2, 1, 0 and 3, each live key comes first on eight
of the 24 slot transcripts, yet 10 of 31 seeds give different first
answers when drawing from four candidates instead of three live keys.

This remains a test-only path for direct typed scalar queries. It
declines unsupported covers. It does not reproduce the command's
random tape across multiple draws, trace masses or choice of evidence.
[The Lean probe](formal/AnswerProbe.lean) establishes the prefix and
resumption laws for a decoded statement. A proof connecting the Rust
planner and its LF checks to those laws remains open.

### Direct selection from independent fields

For [independent scalar fields](RELATIONS.md#independent-scalar-fields),
the solver can select a numerical rank and check at most two assignments.
The following cases need only one. These process times include startup,
parsing, the LF kernel, eligibility, selection and replay. The reference
is `e5a743d`. Use release builds
with Rust 1.91.0, `--draw-answers --seed N`, one fresh process per
source and seed, CPU 11 on a Linux i9-12900K. Alternate order for
seeds 0 through 6. The table reports median milliseconds and the
least passing `--steps` budget for seed zero. Outputs agreed at
all seven seeds.

| Source | Census ms | Direct ms | Census steps | Direct steps |
| --- | ---: | ---: | ---: | ---: |
| Natural below 2 | 1.57 | 1.64 | 18 | 8 |
| Natural below 4,096 | 8.25 | 1.63 | 20,488 | 8 |
| Two naturals below 64 | 10.54 | 1.61 | 20,941 | 14 |
| Same pair with second field private | 11.82 | 1.60 | 20,940 | 13 |
| Signed and natural fields, one hole | 15.66 | 1.45 | 24,778 | 20 |
| Negative interval, 271-bit magnitude | 10.97 | 1.43 | 6,156 | 12 |

For one coordinate use `p : nat -> type = n => lt n 4096` followed by
`%query p _`. For two use `p : nat -> nat -> type = x y => lt x 64 & lt y 64`
followed by `%query p _ _`. The private case is the constructor in the
[rank example](RELATIONS.md#independent-scalar-fields). The signed
pair uses `lt -65 x & lt x 0 & lt y 64 & ne y 1`. The wide interval
is `−2²⁷⁰−1024 < x < −2²⁷⁰+1` with decimal endpoints.

These measurements precede support for sign-changing intervals.
The solver now checks an additional assignment when a selected signed
coordinate is negative and has a legal nonnegative alternative.
Coupled products still use the ordinary traversal. A small support can
leave little time to save. The main gain comes from eliminating repeated
proof checks and traversal of the full product.

### First draw from a single affine class

The [signed sum example](RELATIONS.md#a-single-affine-class) has
4,095 keys and one witness per key. These process medians include
startup, parsing, projection, sign probes, all original arithmetic
goals, LF replay through the typed key read and output. With Rust
1.87.0 release builds on Linux i9-12900K CPU 10, alternate the order
of the two binaries for `--draw-answers --seed N`, N from 0 through 11.
The reference is `49dd1b6`. Steps are the minimum passing `--steps`
at seed zero. Every sampled key agreed.

| Signed sum | Keys | Census ms | Direct ms | Census steps | Direct steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Both fields visible | 4,095 | 20.96 | 0.97 | 40,972 | 111 |
| Second field private | 4,095 | 25.98 | 0.88 | 40,967 | 86 |
| Both visible, smaller interval | 63 | 1.16 | 0.87 | 652 | 99 |

The private case uses `p : int -> type` with
`c : 0 y x : int. lt -2049 x -> lt x 2048 -> not (ne (int_add x y) 8) -> ne y 2 -> p x`
and `%query p _`. The smaller interval uses `-33 < x < 32`.
When checking every sign pattern and the final choice would cost
at least one LF replay per key, the solver keeps the ordinary walk.

### Complete permutations by rank

For [plain complete draws](RELATIONS.md#complete-permutations-by-rank),
compare the checked key table at `ca2bcb7` with a sparse map of moved
ranks. Both replay LF evidence through the public key read. The ranked
path keeps the projection, output text and live swaps, reusing two key
buffers. In a rectangle it checks one private completion per key at the
most expensive legal signs.

The first table gives median microseconds **per output** for nine
alternating batches of the answer walk, including arithmetic, LF replay,
key extraction, shuffling and formatting. The program is already parsed.
Preparing a kernel and parsing the 4,096-key sources separately took
about 0.15–0.19 ms. Hosts, seeds and output order were shared across
the two release builds with Rust 1.87.0 on Linux i9-12900K CPU 9.

| Source | Keys | Table µs | Ranks µs |
| --- | ---: | ---: | ---: |
| Signed sum | 8 | 5.60 | 4.76 |
| Signed sum | 1,024 | 4.87 | 4.51 |
| Signed sum | 4,096 | 5.00 | 4.53 |
| Signed sum with second field private | 4,096 | 6.72 | 5.98 |
| Natural interval | 4,096 | 1.97 | 1.61 |
| Natural interval with eight private completions | 4,096 | 25.38 | 2.93 |

The second table includes process startup and parsing. Run each source
with `/usr/bin/time -f %M no --draw-answers --steps 5000000 --seed N FILE`,
alternating the builds at seeds 0 through 4. These are median wall times
and peak resident sizes. The two builds produced byte-identical output
at every seed. At eight keys the elapsed difference is small relative
to startup.

| Source | Keys | Table ms | Ranks ms | Table KiB | Ranks KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Signed sum | 8 | 2.64 | 2.54 | 4,032 | 4,032 |
| Signed sum | 65,536 | 310.88 | 271.56 | 18,604 | 5,760 |
| Signed sum with second field private | 65,536 | 438.78 | 390.60 | 17,628 | 5,504 |
| Natural interval | 65,536 | 129.78 | 99.62 | 13,708 | 5,184 |

For `n` keys use `-n/2-1 < x < n/2+1`, `x+y=8` and `y≠8` with the
two signed declarations above and `%query all`. The natural interval
uses `lt x n`, optionally with a private `h` and `lt h 8`. The sparse
map can still grow linearly in the number of keys. It starts empty even
when a large budget admits a very large Cartesian product.

### Computed arguments on one affine class

For [computed queries](RELATIONS.md#a-single-affine-class), these are
median times for a plain first draw and an entire shuffled output.
Compare the LF-checked table at `cde0ec6` with direct ranks in nine
alternating batches under Rust 1.87.0 release on Linux i9-12900K CPU 10.
Both walks include original arithmetic, witness reconstruction, LF key
reads and rendering. Initializing the kernel and parsing the larger
sources separately took 0.11–0.15 ms.

| Source | Keys | First table µs | First ranks µs | All table ms | All ranks ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Translation | 8 | 31.9 | 19.2 | 0.030 | 0.028 |
| Translation | 4,096 | 14,056 | 46 | 14.50 | 13.16 |
| Reflections with a hole | 4,095 | 27,170 | 101 | 27.78 | 26.37 |
| Two inputs | 4,096 | 26,385 | 142 | 26.80 | 25.50 |
| Wide shift | 4,096 | 39,598 | 41 | 39.65 | 35.74 |
| Private binder | 4,096 | 29,413 | 91 | 29.64 | 27.07 |

Use `int` fields with `−n/2 ≤ a < n/2` on the first field, taking
`n = 4096` before exclusions. The translations query `(int_add X 1)`
or `(sub X K)` with `K = 2²⁷⁰ + 29`. The reflected fields are
`(sub 11 X) (int_add X 3) (sub X 2)` with the last field unequal to
7. For two inputs constrain `a + b = 213` and query
`(int_add X 3) (sub Y 6)`. The constructor with a private `h`
requires `a + h = 12` and queries `(int_add X 12)`.

Startup dominates tiny draws. Across seven alternating processes at
seeds 0 through 6, the eight-key translation took 1.04 and 1.01 ms
for one draw, and 1.05 and 1.11 ms for all eight. For two inputs with
65,536 keys, five alternating runs of
`/usr/bin/time -f %M no --draw-answers --steps 5000000 --seed N FILE`
with `%query all` gave identical output at each seed 0 through 4.
Medians went from 471 to 447 ms and 16,988 to 5,952 KiB peak RSS.
Full draws still replay every key.

### Returning a checked proof by rank

For `--draw-answers --proof`, compare a full census with returning the
selected rank's [unique checked witness](RELATIONS.md#drawing-distinct-scalar-answers).
Each pair of releases produced byte-identical proofs, including private
inputs. The figures are median end-to-end milliseconds for seven
alternating fresh processes, Rust 1.87.0 on Linux i9-12900K CPU 10.
Use seeds 0 through 6 and `--steps 5000000`.

| Source | Keys | Prior ms | Ranked build ms |
| --- | ---: | ---: | ---: |
| Natural interval | 4,096 | 9.48 | 2.27 |
| Singleton private field | 1,024 | 9.64 | 2.33 |
| Four computed fields | 1,024 | 15.93 | 2.50 |
| Two private completions | 512 | 10.39 | 10.48 |

The interval is `x < 4096`. The private cases use a constructor
`c : 0 h : int, 0 x : nat. lt 0 h -> lt h 3 -> ne h 2 -> lt x 1024 -> p x`.
With `−1 < h` and `x < 512`, either 0 or 1 can fill the private field.
Both builds follow the original decoder in this last case. The four
computed fields use the [interleaved example](RELATIONS.md#independent-affine-classes)
with both pivots in `−17 < v < 16` and no exclusions.

### One visible root with quadratic guards

The [quadratic draw](RELATIONS.md#quadratic-guards-on-one-root) ranks
the legal intervals of the first public coordinate. Compare
`3043410` and the direct ranks in Rust 1.87.0 release on Linux i9-12900K
CPU 10. Nine alternating batches include projection, any profile
probes, checking the actual witness through the LF key and rendering.
Kernel setup and parsing cost another 0.10–0.17 ms for these sources.

| Integer guard | Keys | Prior first µs | Ranked first µs | Prior all ms | Ranked all ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| x² < 2²² | 4,095 | 10,607 | 16 | 11.00 | 8.83 |
| x·(x−3) < 2²² | 4,096 | 64,530 | 33 | 64.65 | 10.76 |
| 2²⁰ < x² < 2²² | 2,046 | 10,283 | 24 | 10.44 | 6.62 |
| Two distant bands | 397 | 5,104 | 265 | 5.26 | 4.80 |

Use `p : int -> type` with the guard as a decision and `%query p _`
or `%query all p _`. The third row also excludes `x² = 100` and
`x = 99`, both already outside the band. The last row takes
`H = 2²⁷⁰ + 1`, `−100·H < x·(x−H) < 100·H`, excluding product zero
and `x = 1`, and queries `(sub 0 X)` to reconstruct the hidden input.

For the shifted product in row two, medians including startup were
66.24 and 1.36 ms for one draw, 66.34 and 12.12 ms for the full
permutation. The distant bands took 6.57 and 6.39 ms for all keys.
Alternate the binaries at seeds 0 through 4 with
`/usr/bin/time -f %M no --draw-answers --steps 5000000 --seed N FILE`.
Each pair produced byte-identical output.

### Large translations of quadratic observations

For [quadratic origins](RELATIONS.md#choosing-a-quadratic-origin),
take `T = ±(2ᵏ + 10)` with `k` in 254, 270, 302, and
`H = 2^(k−13) + 3`. The guard `−1 < H·x·(x+u) < 30` gives
two roots for each `u` in `2, H, −H`. In one orientation query
`(int_add X T)` for `x`. In the reciprocal orientation let `x`
be the second field and query `(int_add X T) X` instead.

With one static basis, the prior representative and the first public
field each supported just one of the two orientations. Centering at
the midpoint of all affine zero offsets missed both. The shared
origin check admitted both orientations at the same coefficient cap.
For the previously supported orientation, median proof times were
1.34 ms before the change, 2.07 ms for full interval intersection
and 1.31 ms with the checked factor-zero trial. The other orientation
now takes 1.23 ms. These are 54 fresh processes per build and
orientation using `--draw-answers --proof --seed N`, seeds 0 through 2,
alternating Rust 1.87.0 release builds on Linux i9-12900K CPU 10.

Ordinary 4,096-key controls can move either way. In the quadratic
comparison above the shifted product's full permutation took 12.26
and 12.39 ms on the same two builds. The square with exclusions
took 14.09 and 13.95 ms. Both used five paired seeds.

### Independent affine classes

The [interleaved example](RELATIONS.md#independent-affine-classes)
has two independent roots, four public fields and four computed inputs.
Compare `375cd27` with mixed-radix ranks in Rust 1.87.0 release on
Linux i9-12900K CPU 10. Each entry is a median of nine alternating
batches after parsing, including projection, profile checks, actual
LF replay through key extraction, rank selection and formatting.

| Source | Keys | Prior first µs | New first µs | Prior all ms | New all ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Four computed fields | 16 | 209.4 | 79.2 | 0.211 | 0.148 |
| Four computed fields | 4,096 | 44,496.3 | 222.4 | 45.328 | 39.489 |
| Four direct fields | 4,096 | 33,773.4 | 70.2 | 34.628 | 27.978 |
| Two private fields | 4,096 | 48,600.4 | 100.6 | 49.120 | 42.629 |
| Rectangle | 4,096 | 10.9 | 9.3 | 17.293 | 14.556 |
| One affine class | 4,096 | 147.3 | 121.5 | 26.183 | 21.440 |

For 16 keys narrow the first two intervals to `−3 < a < 2`
and `−3 < b < 3`, keeping `b ≠ 1`. The direct variant queries four
underscores. The private variant makes `c,d` constructor arguments
and queries only `a,b`. The rectangle drops `c,d` and their equations.
The one-class case uses `−2049 < a < 2048`, `a + c = 9` and queries
`(sub 1 X) (int_add U 3)`.

For the larger computed example, fresh processes took 47.56 and
1.68 ms for a first draw, 48.55 and 42.49 ms for all keys, with peak
resident sizes of 5,184 and 4,416 KiB on full runs. These medians include
startup and parsing. Alternate the binaries for seeds 0 through 4 with
`/usr/bin/time -f %M no --draw-answers --steps 5000000 --seed N FILE`.
Outputs agreed at each seed. Reusing the checked row heap matters for
full draws. A prototype cloning the heap on each rank took 49.6 ms
after parsing on the same 4,096-key example. Startup can obscure
smaller differences. The one-class first draw took 1.25 and 1.34 ms
in fresh processes even though the walk itself became faster.

### Independent polynomial components

The [pinned product](RELATIONS.md#independent-polynomial-components)
has 35 keys. Raising both strict upper limits to 1,024 gives
65 × 65 keys. These are median milliseconds over seven alternating
fresh processes with Rust 1.87.0 release on Linux i9-12900K CPU 10.
Run `no --draw-answers --steps 5000000 --seed N FILE` for seeds
0 through 6. Use `%query all` for the permutation and `--proof`
with the single query for evidence.

| Keys | Output | Before (f7f4d3c) | Shared producer queue |
| ---: | --- | ---: | ---: |
| 35 | First | 2.13 | 0.99 |
| 35 | All | 2.21 | 1.36 |
| 35 | Proof | 2.27 | 1.09 |
| 4,225 | First | 184.85 | 1.48 |
| 4,225 | All | 182.18 | 47.62 |
| 4,225 | Proof | 185.10 | 1.43 |

Outputs agreed byte for byte with each other and with independent
integer enumeration and rank removal. The proof runs additionally
checked the four original inputs and replayed the evidence as both
text and a compiled graph.

Preparation has a separate cost. In seven alternating batches of
`census_plan` after parsing, 512 independent `(int_add X 1)` fields
with `−1 < a < 1` per field took 1.38 and 1.20 ms. Allowing four
values for each of the first three fields gave 1.32 and 1.19 ms.
Two values for every field overflowed the machine-sized rank on
both versions. Refusing that product cost 0.76 and 1.29 ms. The
shared pass now checks the original ports before counting digits.
Small affine plans can also cost more. The four computed fields
in the [affine example](RELATIONS.md#independent-affine-classes)
took 21.9 and 25.9 µs of preparation.

For the same 512 signed fields with `a² < 1` instead, the prior CLI
enumerated the singleton by search. Its first draw took 551 ms
against 23 ms with direct ranks in three alternating fresh processes.
Both runs reported LF budget exhaustion at 768 fields, without
publishing a partial answer.

### Computing live mass on demand

The [interval decoder](src/decoder.rs) samples a live prefix using
counts at each depth. An ancestor mass profile requires a separate
scan of every live block. A fresh root draw has no use for this
profile once it consumes the current restart allowance. Keeping a
prefix after a zero-bit draw still follows the previous schedule.

For example, this query has 4,095 paths and one visible key.

```
tag : type
t : tag
p : nat -> type
c : 0 h : nat. lt h 4095 -> tag -> p 0
%query all p _
```

With 1,023 in place of 4,095, the old `--draw-answers` walk made 1,023
unused profile calls visiting 3,941,815 live blocks. The new walk
made none. Adding `--trace-draws` still requested both profiles on
every path, making 2,046 calls and visiting 7,883,631 blocks in each
version. These counts come from a separate instrumented run.

Median milliseconds on Linux i9-12900K CPU 6, Rust 1.84.0-nightly
(`854980293`) release, including startup and output. Run
`no --draw-answers --steps 5000000 --seed N FILE` with the indicated
bound. After one warmup, alternate binary order for seeds 0 through
6 and compare stdout and stderr byte for byte.

| Hidden witnesses | Before | On demand |
| ---: | ---: | ---: |
| 255 | 17.29 | 10.96 |
| 1,023 | 125.62 | 37.78 |
| 2,047 | 423.19 | 77.98 |
| 4,095 | 1,052.33 | 103.40 |

Changing the conclusion to `p h` at 2,047 witnesses gave 2,047
different keys and took 347.15 and 58.18 ms. As a control, the
ranked query `%query all p _` for `p : int -> type = x => lt -1 x & lt x 2047`
already bypassed this scan and took 5.86 and 5.84 ms.

Local restarts can use [two ordered neighbors](formal/LivePrefix.lean)
to find the deepest live prefix without scanning the frontier. When
the witness could round to zero, [the implementation](src/frontier.rs)
checks which depth contributions survive rounding in the original
order. Adaptive draws and diagnostics still use the full scores.

Using the same timing protocol with `--luby 1` on the integer query
above, varying its upper bound, the neighbor lookup has the following
additional effect after removing unused profile calls.

| Paths | Full locality profile, ms | Neighbor lookup, ms |
| ---: | ---: | ---: |
| 255 | 9.27 | 7.71 |
| 1,023 | 45.58 | 25.00 |
| 2,047 | 126.88 | 48.13 |
| 4,095 | 382.75 | 94.08 |

At 255 paths, `--luby 1 --trace-draws` took 19.63 and 19.57 ms with
identical logs. At 1,023 paths, `--luby 4 --mutate` took 33.79 and
23.03 ms and replayed the same draws.

### Collecting checked support

For [bounded scalar decisions](RELATIONS.md#drawing-distinct-scalar-answers),
a depth-first walk can feed the same checked key table as the interval
decoder. It avoids restarting the decoder for each path. The solver still
uses constraints to reject candidates. The factor query below has
16,777,216 possible pairs and only 108 answers.

Median elapsed milliseconds per process on Linux, i9-12900K CPU 11,
Rust 1.91.0. Build release binaries at `2197633` and `0b46fb0`
with `cargo build --release --locked --bin no` in separate checkouts.
Run both with `--draw-answers --seed N` on the same `%query all` source.
After one warmup per binary, alternate which runs first for seeds 0
through 6. Capture stdout and require byte equality. These times include
startup, parsing, checking and output. For a same-binary comparison of
answers, add `--trace-draws` to invoke the interval decoder. Keep logging
out of the timings.

| Natural family and query | Keys | Interval decoder | `0b46fb0` |
| --- | ---: | ---: | ---: |
| `x < 4096` | 4,096 | 62.395 | 9.275 |
| `x,y < 4096`, `x*y = 720720` | 108 | 57.368 | 3.599 |
| `x,y < 64`, `x-y ≠ 1`, `x*y ≠ 1` | 4,032 | 78.780 | 20.260 |
| `x < 1` | 1 | 0.673 | 0.656 |
| `x < 4096`, `x ≠ x` | 0 | 0.701 | 0.725 |
| Constructor with 16 witnesses per key | 32 | 5.498 | 5.436 |

Use an underscore per argument. For example, the factor source is

```no
p : nat -> nat -> type = x y =>
  lt x 4096 & lt y 4096 & not (ne (mul x y) 720720)
%query all p _ _
```

The singleton and empty examples give little room to save search work.
The last row uses [the hidden witness example](src/solver/ambient.rs)
with `%query all`. Both revisions used the interval decoder for constructors.

The [extended check](src/solver/census.rs) admits bounded private
witnesses and computed arguments. The next comparison uses Rust 1.87.0
on the same CPU, with seeds 0 through 8 and otherwise the same protocol.
The direct argument control uses depth-first collection in both builds.
Repeating that control for 33 seeds gave 5.536 and 5.559 ms.

| Family and query | Keys | `46cc932` (ms) | Extended (ms) |
| --- | ---: | ---: | ---: |
| `nat`, `z < 2048`, `p _` | 2,048 | 6.583 | 7.397 |
| `nat`, `z < 48`, `p (X+Y)` | 48 | 133.866 | 4.923 |
| `nat`, `z < 1200`, `p (mul X 4)` | 300 | 120.566 | 1.907 |
| `int`, `0 ≤ z < 512`, `p (int_mul X X)` | 23 | 5.255 | 1.729 |
| Signed product with a shifted exclusion | 162 | 26.698 | 2.578 |
| Constructor with 32 witnesses per key | 64 | 22.517 | 7.320 |

The sum has 1,176 checked completions. Its 48 classes have sizes 1
through 48. The last two rows use the following separate sources.

```
p : int -> int -> type = a z =>
  lt -7 a & lt a 9 & ne a 1 & lt -16 z & lt z 16
%query all p (int_add X 1) (int_mul X Y)
```

```
p : nat -> type
c : 0 x : nat, 0 h : nat. lt x 64 -> lt h 32 -> p x
%query all p _
```

### Collecting shared coefficients

The [reverse pass](RELATIONS.md#collecting-signed-coefficients) combines
demands before visiting a shared producer. In the following experiment
a signed family exposes `x`, `y` and `t₀` through `tₙ`. Its guards set
`t₀ = x²+x`, constrain `tₙ+y² < 10`, and define each subsequent
`t` as either `t+t` or `(t+y)+(t−y)`. Both versions have 14 answers
at the depths below. The open control uses the latter recurrence,
`t₀ = x*y+x` and `0 < tₙ`.

| Shape | Depth | Passes | Rows visited | Edge contributions | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| Doubled | 32 | 1 | 36 | 35 | 14 |
| Doubled | 256 | 1 | 260 | 259 | 14 |
| Diamond | 32 | 3 | 292 | 383 | 14 |
| Diamond | 256 | 3 | 2,308 | 3,071 | 14 |
| Open | 32 | 1 | 97 | 128 | Unresolved |
| Open | 256 | 1 | 769 | 1,024 | Unresolved |

These counts sum over the whole `%query all` search with one underscore
per argument. A local instrumented build counted a row each time it
left the ready stack and a contribution on each outgoing edge. Every
pass visited each row and edge once in these examples. A later assignment
can trigger a new pass on a smaller graph. Coefficient size and sorting
also affect cost.

At depth 256 the uninstrumented release build took 49.88 ms for
doubling and 74.19 ms for the diamond. The open control took 5.01 ms
at `75ac84c` and 5.72 ms with the coefficient pass. That earlier
revision suspended on all three shapes. Times include parsing, checking
and output, with one warmup and nine alternating process runs per build
(medians, Rust 1.87.0, Linux i9-12900K CPU 11).

### Many products with a common factor

The [secant observer](RELATIONS.md#bounding-products-with-a-common-factor)
needs only the strongest slope from previous lower endpoints to each
upper endpoint. With increasing offsets, discarded points lie below a
segment joining two surviving points. A binary search on the upper
convex hull finds the tangent by integer cross multiplication. Repeating
the scan in reverse gives at most `2*(n−1)` divisions for `n` distinct
offsets. Sorting and tangent searches cost `O(n log n)` comparisons,
with `O(n)` storage. Costs of individual integer operations still depend
on the operand sizes.

For a stress case set `a = 2^200+1`, `b = 2^270+3`, `d = 2^128+1`.
For `i = 0,…,n−1` constrain `x*(y−i*d)` to the closed interval
centered at `a*(b−i*d)` with radius `2^120+i²`. The first two intervals
force `x = a` and then `y = b`. All lower endpoints survive on the
hull. A local instrumented build counted orientation tests, including
both insertions and tangent searches, and integer divisions.

| Offsets | Orientation tests | Hull divisions | Pairwise divisions |
| ---: | ---: | ---: | ---: |
| 8 | 40 | 14 | 56 |
| 32 | 308 | 62 | 992 |
| 128 | 1,776 | 254 | 16,256 |
| 512 | 9,196 | 1,022 | 261,632 |

The [unit test](src/affine/secants.rs) compares both endpoints against
all pairs on 4,096 small systems with missing and repeated observations.
The independent-peer control uses 256 products `x*(yᵢ−i)`, each greater
than 1 and each with its own free `yᵢ`. Both builds suspend. Median
solver time rose from 1,031 to 1,045 µs with observation enabled
(15 alternating release batches on Linux i9-12900K CPU 11,
Rust 1.87.0, parsing excluded).

A separate experiment [added signed targets](RELATIONS.md#bounding-products-with-a-common-factor)
to this scan. In the last family below, every product has the same
output and every comparison reads it. Expanding all combinations took
87 ms at 512 products in a trial build. Keeping that output as the
shared boundary uses space linear in the products and comparisons.
The table gives median solver time in milliseconds before and after the
change, excluding parsing, over eleven alternating release batches
on a Linux i9-12900K with Rust 1.87.0. All three families remain open.

| 512 products, indices 1 through 512 | Before | With signed targets |
| --- | ---: | ---: |
| `x*(yᵢ−i)>1` | 2.13 | 2.21 |
| `x*(y−i)>bᵢ` | 2.88 | 3.18 |
| `x*(y−i)=t` and `bᵢ<t` | 2.43 | 3.22 |

## Signed affine observers

The [experiment](src/affine/observers.rs) feeds the solver's signed
equations to three implementations. **Rebuild** collects a fresh projection
at each choice. **Find** trails the forest links but still looks up each
original coordinate for each read. **Relocate** also joins the listener
lists at each union. All three rebuild the representative bounds, then
materialize every listener's interval and exclusions.

If the representative changes by `new = d(old)`, a read `h(old)` becomes
`h(d⁻¹(new))`. The existing forest edge stores exactly `d⁻¹`. Tagging one
list before joining it to another records this change without rewriting
the individual reads. Reflection swaps endpoint roles. The [view
laws](formal/AffineView.lean) justify composition, and the tests compare
with eager reads across joins, late registrations and rollback. The
[inverse listener regressions in Guanxi](https://github.com/ekmett/guanxi/commit/156d3679a506143ea25cd70c94e7aa5f799f9dca)
motivated an independent signed arithmetic check of both union directions,
including a shifted observer, an exclusion and a one-sided interval.

```sh
cargo test --release --locked --bin no --features bench affine_cost -- --ignored --nocapture
```

Each run uses 256 coordinates. The 254 common equations either link one
new coordinate at a time (skew list, shallow forest) or join equal halves.
Sibling choices vary the final equation. The harness checks each result
against a fresh projection before timing. Median total milliseconds over
nine runs in rotating order on an i9-12900K, Linux CPU 6, Rust 1.91.0.

| Joins | Siblings | Reads per coordinate | Rebuild | Find | Relocate |
| --- | ---: | ---: | ---: | ---: | ---: |
| Skew | 1 | 1 | 0.128 | 0.144 | 0.177 |
| Skew | 16 | 1 | 1.871 | 0.909 | 0.988 |
| Balanced | 1 | 1 | 0.248 | 0.263 | 0.268 |
| Balanced | 16 | 1 | 4.001 | 2.980 | 2.217 |
| Balanced | 16 | 8 | 17.646 | 16.489 | 9.364 |

For the last row, registration and 270 trailed joins cost 0.064 and
0.136 ms. Forcing 32,768 reads through the lists cost 8.125 ms.
The CSV separates registration, linking, projection, reads and rollback
including integer arena rewind. Rebuild charges linking to projection.
Both single choices with one read per coordinate favored rebuilding.

### Selective reads during rebuilding

The [solver](src/affine.rs) rebuilds the signed links at each choice.
Only explicit endpoints and exclusions contribute to the image of a
[domain](src/integer_domain.rs). A wire carrying only a signed or
computed tag needs no pullback. Every representative still gets an
entry so that a reflected cycle can fix it even without a bound.
For the remaining reads, the forest walk starts with the slot already
in hand. The original equation ports, choice order and checkpoint
lifetimes stay unchanged.

The table compares uninstrumented release binaries before and after
this change, based on `2e0b0e7`. Each process reads one file containing
the indicated number of queries over the same rule. Inputs use the
[whole-search shapes](src/affine/search.rs). The percentage is the median
of five ratios of median process times, alternating binaries over 19
pairs per run on Linux, i9-12900K CPUs 6 and 11, Rust 1.91.0. Smaller
is faster. Before timing each input, the harness compared ordered
stdout byte for byte.

| Shape | Coordinates | Siblings | Queries | Selective / full |
| --- | ---: | ---: | ---: | ---: |
| Balanced | 8 | 1 | 100 | 98.1% |
| Balanced | 64 | 32 | 4 | 82.0% |
| Changing link first | 64 | 32 | 4 | 82.9% |
| Chain | 64 | 32 | 4 | 93.1% |
| Reflected cycle | 64 | 32 | 4 | 88.9% |
| Every offset changes | 64 | 32 | 4 | 99.2% |
| Endpoints on every coordinate | 64 | 32 | 3 | 99.0% |
| Exclusions on every coordinate | 64 | 32 | 3 | 98.6% |

The individual `bits`, `signed`, `integers`, `basics`, `structured` and
`sudoku` examples ranged from 99.5% to 100.5%. On these small workloads
the comparison shows little change. The dense reference remains in
[the tests](src/affine/observers.rs) to catch missing restrictions.

### Affine reuse during search

The [whole-search comparison](src/affine/search.rs) runs the ordinary
depth-first solver. **Trail** keeps the identical prefix of signed links
from the preceding projection and rolls back its suffix. **Relocate**
also uses the listener lists to pull current bounds back to each root.
**Defer** lets new links wait while matching the old prefix in order
among the active links. Every method recomputes the domains. A match
requires both endpoints, orientation and offset in the current pool.
The original goals, incidence graph and answer coordinates stay intact.

```sh
cargo test --release --locked --bin no --features bench affine::observers
taskset -c 6 cargo test --release --locked --bin no --features bench affine_search_cost -- --ignored --nocapture
```

Before timing, the harness checks projection failures, bounds and
exclusions in the original coordinates against a fresh forest. It also
compares each enumerated wire, ordered candidate values and lookup
identity, then checks ordered answers and multiplicities against direct
enumeration. Elapsed time includes parsing, setup, failed branches,
answer reconstruction, rollback and the final integer pool rewind.
The two typed cases also check each LF answer.

The following measurements used the full rebuild before selective
reads. The harness now uses the selective rebuild as its cold control.
Each column gives elapsed time as a percentage of cold rebuilding.
Lower is faster. Each run rotates method order over 17 trials and
compares medians. The table takes the median ratio over five runs
on Linux, i9-12900K CPUs 6 and 11 alternately, Rust 1.91.0.

| Active links across siblings | Coordinates | Siblings | Answers | Trail | Relocate | Defer |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Balanced, one choice | 8 | 1 | 4 | 102% | 103% | 105% |
| Balanced | 8 | 32 | 10 | 89% | 94% | 94% |
| Chain | 64 | 32 | 10 | 83% | 91% | 92% |
| Balanced | 64 | 32 | 10 | 74% | 65% | 65% |
| Changing link first | 64 | 32 | 10 | 109% | 130% | 63% |
| Reflected cycle | 64 | 32 | 16 | 74% | 70% | 69% |
| Wide offset | 64 | 32 | 10 | 76% | 68% | 67% |
| Every offset changes | 64 | 32 | 10 | 110% | 138% | 137% |
| Sum with exclusions | 16 | 8 | 105 | 96% | 97% | 97% |
| Variable product | 16 | 8 | 110 | 97% | 97% | 97% |
| Missing bound | 16 | 8 | unresolved | 88% | 90% | 89% |
| Typed sum | 4 | 8 | 64 | 100% | 101% | 101% |
| Typed sparse product | 4 | 8 | 48 | 100% | 100% | 100% |

In the 64-coordinate balanced case, 28 siblings fail. Deferring
one changing link saves 2,016 joins even when that link comes first.
The CSV reports a separate profile from the median of seven trials
by projection time. On CPU 11 the 2,144 root reads took 370 µs for
Trail and 177 µs for Relocate, with linking and registration costing
64 and 86 µs respectively. For the wide offset, 49 of 78 new pooled
integers came from projection. Rewinding cost about 2 µs.

When every offset changes the trail saves no joins and the listener
variants register 2,048 reads. Shallow chains also favor ordinary finds
over relocation. Production keeps cold rebuilding. The trial measures
one DFS per pool lifetime and makes no claim about decoder checkpoints.

### Compact rebuilding

Production still rebuilds the [forest](src/affine.rs) at each choice.
The ordered map takes original wire IDs to local slots. Parent walks use
the slots directly. Decisions, fixed cycles and factor incidence keep
their original labels. The projection stores no links or pooled offsets
in checkpoints. Across 16,384 subtractions from −1, the
[signed word path](numbers/src/lib.rs)
took about half the previous time cycling through 257 operands and
about three quarters with all distinct operands, including rewind.

Each remaining equation can introduce at most two endpoints. Bounding
the final allocation this way kept a 65th node from doubling capacity.
With about 262,144 coordinates across separate chains, estimated resident
bytes per 65-node forest fell from 7,505 to 6,661. At nine nodes the
extra container raised the estimate from 786 to 1,002 bytes. These
figures include allocator slack and exclude the rest of the solver.

The [whole-search command above](#affine-reuse-during-search) also
runs two controls. **Full** uses the production builder with the old
dense read. **Selective** retains matching links as in Defer and uses
production's selective reads without listener lists. The last three
columns give elapsed time relative to **Cold**, the current production
rebuild, for one query including setup and rollback. They compare
medians of five runs with the same 17 rotating trials per run.

The **Release** column compares end-to-end process CPU time with
`ea2da18`, which already used selective reads. Build both versions with
`cargo build --locked --release --bin no`. Use the named
[`family(shape, size, choices)`](src/affine/search.rs) inputs, keeping
one rule and repeating the final `%query all` line Q times. Run
`taskset -c 6 target/release/no case.no` for each build, including
startup and printing. Percentages are the median of five ratios of
medians over 13 rotating trials. Both comparisons used Rust 1.91.0
on Linux i9-12900K CPUs 6 and 11 alternately. Ordered outputs matched.

| Shape | Size | Choices | Q | Release | Cold µs | Full | Selective | Defer |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Balanced | 8 | 1 | 100 | 90.5% | 73 | 99.3% | 100.3% | 105.7% |
| Balanced | 64 | 32 | 4 | 73.9% | 1,097 | 110.0% | 87.3% | 96.1% |
| VaryFirst | 64 | 32 | 4 | 74.4% | 1,095 | 109.1% | 89.1% | 97.3% |
| Chain | 64 | 32 | 4 | 87.4% | 981 | 104.1% | 90.6% | 96.7% |
| Cycle | 64 | 32 | 4 | 71.4% | 1,146 | 105.4% | 87.0% | 93.0% |
| Wide | 64 | 32 | 4 | 75.2% | 1,172 | 109.7% | 87.4% | 95.2% |
| Dynamic | 64 | 32 | 4 | 86.9% | 854 | 101.7% | 112.7% | 139.2% |
| Constrained | 64 | 32 | 3 | 68.6% | 1,931 | 100.8% | 93.4% | 92.0% |
| Excluded | 64 | 32 | 3 | 72.4% | 1,919 | 100.1% | 92.4% | 91.7% |

For Balanced at size 64, the profile measured 179 µs of linking and
23 µs of root reads for Cold. Selective used 38 µs of linking, 21 µs
of reads and 6 µs of rollback. Dynamic changes every offset, so
Selective recorded and undid 2,016 links without saving a union.
Compact rebuilding improves both workloads without depending on
sibling similarity. The individual `bits`, `signed`, `integers`,
`basics`, `structured`, `sudoku`, `choices` and `overlap` examples
ranged from 98.5% to 99.9% of the previous process CPU time.
