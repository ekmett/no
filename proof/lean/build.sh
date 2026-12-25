#!/usr/bin/env bash
# Build the optional native driver and check the two foreign functions.
set -euo pipefail
cd "$(dirname "$0")"/../..
target=${CARGO_TARGET_DIR:-proof/target}
cargo build --release --locked --manifest-path proof/Cargo.toml \
  --target-dir "$target" --features lean-hash --example lean_hash
mkdir -p proof/lean/.lake
cp "$target/release/examples/liblean_hash.a" proof/lean/.lake/
cd proof/lean
"${CC:-cc}" -O2 -I"$(lean --print-prefix)/include" -c hash.c -o .lake/hash.o
lake --wfail build hash-vectors no-lean-projection
.lake/build/bin/hash-vectors
