#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
nvcc=${NVCC:-/usr/local/cuda/bin/nvcc}
target=${CARGO_TARGET_DIR:-proof/target}
cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison --example butterfly
"$nvcc" -O3 -std=c++17 -Xcompiler=-mavx2 -arch=sm_89 proof/bench/butterfly.cu -o "$target/bench-butterfly"
"$target/release/examples/butterfly" | "$target/bench-butterfly"
cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison --example lde
"$nvcc" -O3 -std=c++17 -Xcompiler=-mavx2 -arch=sm_89 proof/bench/lde.cu -o "$target/bench-lde"
"$target/release/examples/lde" | "$target/bench-lde"
cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison --example compressed
"$nvcc" -O3 -std=c++17 -Xcompiler=-mavx2 -arch=sm_89 proof/bench/compressed.cu -o "$target/bench-compressed"
"$target/release/examples/compressed" | "$target/bench-compressed"
