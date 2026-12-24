#!/usr/bin/env bash
# Usage: ./test.sh CLANK [CLANK_GRID]
set -euo pipefail
cd "$(dirname "$0")"
c=${1:-bazel-bin/clank}
for suite in check lf modules replay linear unique decoder lsp; do
    python3 "tests/$suite.py" "$c"
done
if [[ $# -ge 2 ]]; then
    for suite in air term_air search_air unique_air; do
        python3 "tests/$suite.py" "$c" "$2"
    done
fi
