#!/usr/bin/env bash
# Usage: [NO_LF=path/to/no-lf] ./test.sh NO [NO_PROOF]
set -euo pipefail
cd "$(dirname "$0")"
c=${1:-bazel-bin/no}
for suite in consistency check residues lf modules replay linear unique decoder lsp; do
    if [[ -n ${NO_LF:-} && ( $suite == consistency || $suite == replay ) ]]; then
        python3 "tests/$suite.py" "$c" "$NO_LF"
    else
        python3 "tests/$suite.py" "$c"
    fi
done
if [[ $# -ge 2 ]]; then
    for suite in air tiles term_air search_air unique_air; do
        python3 "tests/$suite.py" "$c" "$2"
    done
fi
