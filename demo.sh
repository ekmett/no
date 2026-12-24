#!/usr/bin/env bash
# A reproducible end-to-end run from the checkout. Inputs and boundary
# values in this demo are public. Set NO and NO_PROOF to use built binaries.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z ${NO:-} ]]; then
  cargo build --release --locked
  NO=${CARGO_TARGET_DIR:-target}/release/no
fi
if [[ -z ${NO_PROOF:-} ]]; then
  cargo build --release --locked --manifest-path proof/Cargo.toml
  NO_PROOF=${CARGO_TARGET_DIR:-proof/target}/release/no-proof
fi
base=${1:-artifacts}
mkdir -p "$base"
out=$(mktemp -d "$base/demo.XXXXXX")
echo "Artifacts in $out"

echo "1. Check indexed data and synthesize a tensor exchange"
"$NO" examples/data.no
"$NO" --proof examples/tensor.no > "$out/tensor.proof"
"$NO" --verify-proof "$out/tensor.proof" examples/tensor.no

echo "2. Draw from the remaining space and replay a selected term"
"$NO" --draw --adaptive --trace-draws --weight middle=2 examples/bits.no
goal=examples/swap.no
"$NO" --luby 1 --proof "$goal" > "$out/swap.proof"
"$NO" --verify-proof "$out/swap.proof" "$goal"
"$NO" --term-air "$goal" > "$out/swap.air"
"$NO" --term-witness "$out/swap.proof" "$goal" |
  "$NO_PROOF" prove-term "$out/swap.air" "$out/swap.stark"
"$NO_PROOF" verify-term "$out/swap.air" "$out/swap.stark"

echo "3. Solve once and replay the frozen arithmetic record"
source=examples/pythagoras.no
"$NO" --air 256 "$source" > "$out/triangle.air"
"$NO" --air-witness 256 "$source" > "$out/first.values"
# A different valid checkpoint assignment for the very same public plan.
cat "$out/first.values" > "$out/revisions.values"
printf '%s\n' '$values 15 20 625 225 400 625' '$values 15 20 625 225 400 625' >> "$out/revisions.values"
"$NO_PROOF" replay-air "$out/triangle.air" "$out/revisions.values"

echo "4. Prove the same bounded statement in fixed-field tiles"
"$NO_PROOF" prove-tiles "$out/triangle.air" "$out/triangle.tiles" < "$out/first.values"
"$NO_PROOF" verify-tiles "$out/triangle.air" "$out/triangle.tiles"
