#!/usr/bin/env bash
# Attach the benchmark to a temporary copy so it can call both private
# conversion procedures without exposing either in the No command.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cp -R src "$dir/"
cp tests/bench/bench_nbe.rs examples/sudoku.no "$dir/src/"
printf '\n#[path = "bench_nbe.rs"] mod bench_nbe;\n' >> "$dir/src/lf.rs"
rustc --test --edition=2021 -O -C overflow-checks=yes "$dir/src/main.rs" -o "$dir/bench"
"$dir/bench" conversion_cost --nocapture
