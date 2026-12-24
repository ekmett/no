# Arithmetic replay and field transforms

The measured decision is whether to keep every exact intermediate around
for reduction, run a second resident field pass, or carry residues alongside
exact values. The fastest choice in this experiment was a second forward
pass. The timings below cover arithmetic and transforms separately.
[Proof measurements](PROOFS.md#fixed-signature-scaling) include other costs.

## Replaying a shared tape

```sh
cargo run --release --locked --manifest-path proof/Cargo.toml --example replay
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

## SIMD and GPU

```sh
CUDA_VISIBLE_DEVICES=1 taskset -c 2 bash proof/bench/run.sh
```

This optional Linux benchmark uses AVX2, CUDA 12.8, one RTX 4090 and a
single i9-12900K hardware thread. Set `NVCC` to override the compiler path.
The script builds for `sm_89`. The current prover continues to use Winterfell.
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
