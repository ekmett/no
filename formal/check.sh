#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build No foundation-cases
.lake/build/bin/foundation-cases
lake --json query No:modules | lake env lean -DwarningAsError=true --run Audit.lean
