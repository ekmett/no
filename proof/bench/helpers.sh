#!/usr/bin/env bash
# Build only, from the repository root with a CUDA toolkit installed.
# bash proof/bench/helpers.sh
# CUDA_VISIBLE_DEVICES=0 proof/target/release/bench-helpers seats.plan seats.values 7
# Use public plans and full records. The control checks one common tape,
# then the driver alternates CPU and CUDA issuance with fresh draws.
# The CPU no-gold executable checks every proof outside the timed interval.
set -euo pipefail
cd "$(dirname "$0")/../.."
nvcc=$(command -v "${NVCC:-/usr/local/cuda/bin/nvcc}")
cuda=$(dirname "$(dirname "$(realpath "$nvcc")")")
dir=${CARGO_TARGET_DIR:-proof/target}/release
build=(cargo build -j1 --release --locked --manifest-path proof/Cargo.toml)
"${build[@]}" --features experimental-gold --bin no-gold
"${build[@]}" --features experimental-gold,bench --lib
"$nvcc" -O3 -std=c++17 -Xcompiler=-mavx2 -arch="${CUDA_ARCH:-sm_89}" -lib \
    proof/bench/helpers.cu -o "$dir/libhelpers.a"
rustc --edition=2021 -Copt-level=3 proof/bench/helper-driver.rs \
    --extern no_proof="$dir/libno_proof.rlib" -L "dependency=$dir/deps" \
    -L "native=$dir" -L "native=$cuda/lib64" -l static=helpers -l static=cudart_static \
    -l stdc++ -o "$dir/bench-helpers"
