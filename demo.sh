#!/usr/bin/env bash
# A reproducible end-to-end run from the checkout. Inputs and boundary
# values in this demo are public. Set NO and NO_CHECK to use a prebuilt pair.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z ${NO:-} && -z ${NO_CHECK:-} ]]; then
  cargo build --release --locked
  NO=${CARGO_TARGET_DIR:-target}/release/no
  NO_CHECK=${CARGO_TARGET_DIR:-target}/release/no-check
elif [[ -z ${NO:-} || -z ${NO_CHECK:-} ]]; then
  echo "Set both NO and NO_CHECK to use a prebuilt pair." >&2
  exit 2
fi
compare=false
gold=false
while (($#)); do
  case "$1" in
    --comparison) compare=true ;;
    --gold) gold=true ;;
    *) break ;;
  esac
  shift
done
if [[ -z ${NO_REPLAY:-} ]]; then
  cargo build --release --locked --manifest-path proof/Cargo.toml --bin no-replay
  NO_REPLAY=${CARGO_TARGET_DIR:-proof/target}/release/no-replay
fi
base=${1:-artifacts}
mkdir -p "$base"
out=$(mktemp -d "$base/demo.XXXXXX")
echo "Artifacts in $out"

echo "1. Check indexed data and synthesize a tensor exchange"
"$NO" examples/data.no
"$NO" examples/induction.no > "$out/induction.log"
tail -5 "$out/induction.log"
"$NO" --proof examples/tensor.no > "$out/tensor.proof"
"$NO_CHECK" --verify-proof "$out/tensor.proof" examples/tensor.no

echo "2. Draw from the remaining space and replay a selected term"
"$NO" --draw --adaptive --trace-draws --weight middle=2 examples/bits.no
goal=examples/swap.no
"$NO" --luby 1 --proof "$goal" > "$out/swap.proof"
"$NO_CHECK" --verify-proof "$out/swap.proof" "$goal"
echo "3. Solve once and replay the frozen arithmetic record"
source=examples/pythagoras.no
"$NO" --proof "$source" > "$out/triangle.proof"
"$NO_CHECK" --verify-proof "$out/triangle.proof" "$source"
"$NO" --air 256 "$source" > "$out/triangle.air"
"$NO" --air-witness 256 "$source" > "$out/first.values"
if [[ -n ${NO_LEAN:-} ]]; then
  "$NO_LEAN" --relation "$source" "$out/triangle.air" "$out/first.values" > "$out/lean.proof"
  "$NO_CHECK" --verify-proof "$out/lean.proof" "$source"
fi
"$NO_REPLAY" --bounds "$out/triangle.air"
root=$("$NO_REPLAY" --commit "$out/triangle.air" "$out/first.values" "$out/nonce")
printf '%s\n' "$root" > "$out/root"
"$NO_REPLAY" --verify-exact "$root" "$out/triangle.air" "$out/first.values" "$out/nonce"
"$NO_REPLAY" --trace "$out/triangle.air" "$out/first.values" "$out/nonce" > "$out/column"
"$NO_REPLAY" --verify-link "$root" "$out/triangle.air" "$out/first.values" "$out/nonce" "$out/column" > "$out/opening.log"
cut -d' ' -f1-5 "$out/opening.log"
"$NO_REPLAY" --boundary "$out/triangle.air" "$out/first.values" > "$out/triangle.boundary"
echo "The compact opening sends the two legs. Both witness squares still have proof rows."
cat "$out/first.values" "$out/triangle.boundary"
if [[ -n ${NO_LEAN_PROJECTION:-} ]]; then
  echo "Recover the grounded query from the pinned boundary in Lean"
  "$NO_LEAN_PROJECTION" --verify-exact-relation "$root" "$source" "$out/triangle.air" \
    "$out/triangle.boundary" "$out/nonce" > "$out/pinned.proof"
  "$NO_CHECK" --verify-proof "$out/pinned.proof" "$source"
fi

prove_layout() {
  # Pass an empty source for an arithmetic projection alone.
  local name=$1 relation=$2 root=$3 plan=$4 record=$5 nonce=$6
  shift 6
  local opening=("$root" "$plan" "$record" "$nonce")
  local proof="$out/$name.fri" statement="$out/$name.statement"
  echo "Proving $name"
  "$NO_REPLAY" --prove-fri --stats "$@" "${opening[@]}" "$proof" > "$statement"
  local public
  public=$(cat "$statement")
  "$NO_REPLAY" --verify-fri "$root" "$public" "$proof"
  "$NO_REPLAY" --verify-projection "${opening[@]}" "$public" "$proof"
  if [[ -n ${NO_LEAN_PROJECTION:-} ]]; then
    echo "Checking $name proof bytes in Lean"
    if [[ -n $relation ]]; then
      "$NO_LEAN_PROJECTION" --verify-relation "$root" "$relation" "$plan" "$record" "$nonce" "$public" "$proof"
    else
      "$NO_LEAN_PROJECTION" --verify-projection "${opening[@]}" "$public" "$proof"
    fi
  fi
}

echo "4. Check each FRI transcript alone, then link it to the same integer opening"
triangle=("$root" "$out/triangle.air" "$out/triangle.boundary" "$out/nonce")
prove_layout expanded "$source" "${triangle[@]}" --expanded
prove_layout residual "$source" "${triangle[@]}"

# A different valid checkpoint assignment for the very same public plan.
cat "$out/first.values" > "$out/revisions.values"
printf '%s\n' '$values 15 20 625 225 400 625' '$values 15 20 625 225 400 625' >> "$out/revisions.values"
"$NO_REPLAY" "$out/triangle.air" "$out/revisions.values" > "$out/replay.log"
awk '{printf "%s %s %s %s", $1, $2, $3, $4; for (i=5;i<=NF;i++) if ($i ~ /^(q|gates|exact_reused|chunks)=/) printf " %s",$i; print ""}' "$out/replay.log"
"$NO_REPLAY" --audit-padding 4 "$out/triangle.air" "$out/first.values" > "$out/padding.log"
tail -1 "$out/padding.log"
echo "Both layouts checked against the same compact opening. This is public replay."

if "$gold"; then
  echo "Optional assignment proofs for the same public triangle plan"
  if [[ -n ${NO_LEAN_PROJECTION:-} ]]; then
    echo "The pinned compact opening gave this LF answer for $source"
    cat "$out/pinned.proof"
  fi
  echo "Each Gold file claims that a bounded solution exists. Both modes can reveal witness data."
  if [[ -z ${NO_GOLD:-} ]]; then
    cargo build --release --locked --manifest-path proof/Cargo.toml --features experimental-gold --bin no-gold
    NO_GOLD=${CARGO_TARGET_DIR:-proof/target}/release/no-gold
  fi
  for mode in plain padded; do
    file="$out/triangle.$mode.gold"
    "$NO_GOLD" prove "$mode" "$out/triangle.air" "$out/first.values" "$file"
    "$NO_GOLD" verify "$mode" "$out/triangle.air" "$file"
    if [[ -n ${NO_LEAN_PROJECTION:-} ]]; then
      echo "Checking the $mode proof against the original query in Lean"
      "$NO_LEAN_PROJECTION" --verify-gold-relation "$mode" "$source" "$out/triangle.air" "$file"
    fi
  done
fi

check_graph() {
  local prefix="$out/$1" input=$2
  "$NO" --proof "$input" > "$prefix.proof"
  cat "$input" "$prefix.proof"
  "$NO_CHECK" --compile-proof "$prefix.proof" "$input" > "$prefix.dag"
  "$NO_CHECK" --verify-proof "$prefix.dag" "$input"
  "$NO_CHECK" --events "$prefix.dag" "$input" > "$prefix.events"
  "$NO_CHECK" --verify-events "$prefix.events" "$prefix.dag" "$input"
  "$NO_LEAN" --verify-events "$prefix.events" "$prefix.dag" "$input"
}

prove_compact() {
  local name=$1 prefix="$out/$1" root
  "$NO_REPLAY" --boundary "$prefix.air" "$prefix.values" > "$prefix.boundary"
  root=$("$NO_REPLAY" --commit "$prefix.air" "$prefix.boundary" "$prefix.nonce")
  printf '%s\n' "$root" > "$prefix.root"
  prove_layout "$name" "" "$root" "$prefix.air" "$prefix.boundary" "$prefix.nonce"
}

if [[ -n ${NO_LEAN:-} ]]; then
  echo "5. Prove inhabitation of exchange with a plan built from the source alone"
  exchange=examples/exchange.no
  "$NO_LEAN" --spine-plan "$exchange" > "$out/exchange.air"
  check_graph exchange "$exchange"
  "$NO_LEAN" --spine-values "$out/exchange.dag" "$exchange" > "$out/exchange.values"
  prove_compact exchange
  "$NO_LEAN" --link-spine "$exchange" "$out/exchange.air" "$out/exchange.boundary"
  echo "The opening reveals the argument order. Lean checked every integer equation."
  if "$gold" && [[ -n ${NO_LEAN_PROJECTION:-} ]]; then
    echo "Check that exchange has an inhabitant using only the source and padded proof"
    "$NO_GOLD" prove padded "$out/exchange.air" "$out/exchange.values" "$out/exchange.padded.gold"
    "$NO_LEAN_PROJECTION" --verify-gold-spine padded "$exchange" "$out/exchange.padded.gold"
  fi

  echo "6. Prove typing and linear usage for the synthesized transpose graph"
  transpose=examples/transpose.no
  check_graph transpose "$transpose"
  "$NO_LEAN" --event-plan "$out/transpose.dag" "$transpose" > "$out/transpose.air"
  "$NO_LEAN" --event-values "$out/transpose.events" "$out/transpose.dag" "$transpose" > "$out/transpose.values"
  prove_compact transpose
  for record in values boundary; do
    "$NO_LEAN" --link-events "$out/transpose.dag" "$transpose" "$out/transpose.air" "$out/transpose.$record"
  done
  echo "Both openings check typing and linear use. Cell order also requires the recognized fold and five library laws."

  echo "7. Draw a positive square and prove which signed root No used"
  square=examples/signed-square.no
  "$NO_LEAN" --signed-plan 8 "$square" > "$out/square.air"
  "$NO" --draw-answers --proof "$square" > "$out/square.proof"
  cat "$square" "$out/square.proof"
  "$NO_CHECK" --verify-proof "$out/square.proof" "$square"
  "$NO_CHECK" --compile-proof "$out/square.proof" "$square" > "$out/square.dag"
  "$NO_LEAN" --signed-values 8 "$square" "$out/square.dag" > "$out/square.values"
  prove_compact square
  "$NO_LEAN" --link-signed 8 "$square" "$out/square.air" "$out/square.boundary" "$out/square.dag" > "$out/square.recovered"
  cmp "$out/square.proof" "$out/square.recovered"
  "$NO_CHECK" --verify-proof "$out/square.recovered" "$square"
  echo "The compact opening recovers the same square and the same public %inputs root."
fi

if ! "$compare"; then exit 0; fi
echo "Optional comparison using fixed Goldilocks and public links"
if [[ -z ${NO_PROOF:-} ]]; then
  cargo build --release --locked --manifest-path proof/Cargo.toml --features comparison --bin no-proof
  NO_PROOF=${CARGO_TARGET_DIR:-proof/target}/release/no-proof
fi
"$NO" --term-air "$goal" > "$out/swap.air"
"$NO" --term-witness "$out/swap.proof" "$goal" |
  "$NO_PROOF" prove-term "$out/swap.air" "$out/swap.stark"
"$NO_PROOF" verify-term "$out/swap.air" "$out/swap.stark"

"$NO_PROOF" prove-tiles "$out/triangle.air" "$out/triangle.tiles" < "$out/first.values"
"$NO_PROOF" verify-tiles "$out/triangle.air" "$out/triangle.tiles"
