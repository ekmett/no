#!/usr/bin/env bash
# Usage: ./test.sh NO [NO_PROOF]
set -euo pipefail
cd "$(dirname "$0")"
c=${1:-bazel-bin/no}
for suite in consistency check lf modules replay linear unique decoder lsp; do
    python3 "tests/$suite.py" "$c"
done
if [[ $# -ge 2 ]]; then
    for suite in air tiles term_air search_air unique_air; do
        python3 "tests/$suite.py" "$c" "$2"
    done
fi
