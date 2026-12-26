# Padded Gold helper benchmark

**Use public inputs only. Proofs can disclose witness data.** The standalone
driver batches the 27 sampled helper columns on CUDA. The normal Gold
commands still use the CPU. Only the driver links CUDA.

Run from the checkout root on Linux with Rust and a CUDA toolkit. The build
script compiles without running a GPU workload. Set `NVCC` or `CUDA_ARCH`
to override `/usr/local/cuda/bin/nvcc` or `sm_89`. Select a single available
GPU explicitly before running the driver.

```sh
cargo build --release --locked --bin no
bash proof/bench/helpers.sh
d=$(mktemp -d)
"${CARGO_TARGET_DIR:-target}/release/no" --air 512 examples/seat-blocks.no > "$d/seats.plan"
printf '%s\n' '$values 10 10 8 15 5 24 4 25 8 20 100 120 220 120 100 220 160 380 600' > "$d/seats.values"
driver=${CARGO_TARGET_DIR:-proof/target}/release/bench-helpers
CUDA_VISIBLE_DEVICES=0 "$driver" "$d/seats.plan" "$d/seats.values" 7
```

Add `--early` before the plan to extend the eight bit columns on CUDA
as well. Both batches share one workspace and one upload of the domain
tables. The CPU still commits to the bits before the later packet and the
27 helper columns. A single control tape covers both batches in that order.

```sh
CUDA_VISIBLE_DEVICES=0 "$driver" --early "$d/seats.plan" "$d/seats.values" 7
```

With `--early`, four additional CSV fields report the bit extension
(`early_ms`) and its upload, kernel and download times. The existing
helper and CUDA event fields still describe the 27 helpers. Transfer sizes are per batch.

The driver writes CSV to stdout and setup information to stderr. The
initial control checks all extended words, consumed randomness and complete
packet bytes against CPU issuance on one fresh shared tape. Every timed
issuance uses independent randomness. CPU and CUDA runs alternate order.
A separate CPU `no-gold` process verifies each packet outside the timer.
A failed transform or check stops the run.

`issue_ms` includes admission through encoding. `helpers_ms` includes host
packing, copies, the kernel sequence and conversion back to columns.
CUDA events measure transfers and kernels separately. Device setup includes
allocation and the fixed table upload. CPU generation of these tables is
part of the untimed control.

By default the driver saves no proof. To replay the checked control with
[the Lean verifier](../lean/README.md), supply a **new** output path.
Existing files are refused. A write error may leave a partial file.

```sh
CUDA_VISIBLE_DEVICES=0 "$driver" "$d/seats.plan" "$d/seats.values" 1 \
  --save-control "$d/control.gold" &&
  proof/lean/.lake/build/bin/no-lean-projection --verify-gold padded \
    "$d/seats.plan" "$d/control.gold"
```
