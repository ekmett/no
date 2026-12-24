#!/usr/bin/env bash
# Run the standalone solver first. No completed answer is stored in this project.
set -euo pipefail
cd "$(dirname "$0")"
solver=${1:-bazel-bin/no}
out=${2:-artifacts}
source_file=${3:-examples/sudoku.no}
mkdir -p "$out"
proof="$out/sudoku.stark"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cargo build --locked --release --manifest-path proof/Cargo.toml --features comparison
bridge=${CARGO_TARGET_DIR:-proof/target}/release/no-proof
"$solver" "$source_file" >"$tmp/answer"
"$bridge" prove examples/sudoku.clues "$proof" <"$tmp/answer"
"$bridge" verify examples/sudoku.clues "$proof"
# The successful proof must be bound to the given puzzle.
sed '1s/^0/1/' examples/sudoku.clues > "$tmp/different"
status=0
"$bridge" verify "$tmp/different" "$proof" >"$tmp/log" 2>&1 || status=$?
if [ "$status" -ne 1 ] || ! grep -qx rejected "$tmp/log"; then
    echo "wrong-puzzle control failed" >&2
    exit 1
fi
echo "changed public clue rejected"
