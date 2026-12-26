#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build No
lake env lean -DwarningAsError=true --run FoundationCases.lean
lake --json query No:modules | lake env lean -DwarningAsError=true --run Audit.lean
