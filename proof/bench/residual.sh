#!/usr/bin/env bash
# Build and run the same proof twice, including host-native code generation.
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${CUDA_VISIBLE_DEVICES:?select one available GPU explicitly}"
[[ $CUDA_VISIBLE_DEVICES != *,* ]] || { echo 'select only one GPU' >&2; exit 1; }
nvcc=$(command -v "${NVCC:-/usr/local/cuda/bin/nvcc}")
cuda=$(dirname "$(dirname "$(realpath "$nvcc")")")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
"$nvcc" -O3 -std=c++17 -arch=sm_89 -lib proof/bench/residual.cu -o "$work/libresidual.a"
for target in portable native; do
    flags=()
    if [[ $target == native ]]; then flags=(-Ctarget-cpu=native); fi
    dir=$work/$target
    RUSTFLAGS="${flags[*]}" cargo build -j1 --release --lib --locked \
        --manifest-path proof/Cargo.toml --features bench --target-dir "$dir"
    rustc --edition=2021 -Copt-level=3 "${flags[@]}" proof/bench/residual.rs \
        --extern no_proof="$dir/release/libno_proof.rlib" -L "dependency=$dir/release/deps" \
        -L "native=$work" -L "native=$cuda/lib64" -l static=residual -l static=cudart_static \
        -l stdc++ -o "$dir/compare"
    echo "$target" >&2
    gpu=$(nvidia-smi -i "$CUDA_VISIBLE_DEVICES" --query-gpu=uuid --format=csv,noheader)
    # Require an idle interval before each trial. Standby contexts can
    # retain allocations without running work or transferring data.
    previous=
    for sample in {1..5}; do
        state=$(nvidia-smi -i "$gpu" --query-gpu=utilization.gpu,utilization.memory,memory.free --format=csv,noheader,nounits)
        [[ $state == '0, 0, '* && ( -z $previous || $previous == "$state" ) ]] ||
            { echo "GPU $gpu is in use" >&2; exit 1; }
        previous=$state
        if (( sample < 5 )); then sleep 0.25; fi
    done
    CUDA_VISIBLE_DEVICES="$gpu" "$dir/compare" "$@" > "$dir/proofs"
done
cmp "$work/portable/proofs" "$work/native/proofs"
