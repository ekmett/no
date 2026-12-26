#!/usr/bin/env bash
# Usage: ./test.sh [NO NO_CHECK [NO_PROOF]]
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
    set -- bazel-bin/no bazel-bin/no_check
elif [[ $# -lt 2 || $# -gt 3 ]]; then
    echo "usage: ./test.sh [NO NO_CHECK [NO_PROOF]]" >&2
    exit 2
fi
for suite in consistency replay explicit classes literate equations events rule_tree; do
    python3 "tests/$suite.py" "$1" "$2"
done
for suite in commands check residues affine separator lf modules linear unique decoder lsp; do
    python3 "tests/$suite.py" "$1"
done
if [[ $# -eq 3 ]]; then
    for suite in air tiles term_air search_air; do
        python3 "tests/$suite.py" "$1" "$3"
    done
fi
