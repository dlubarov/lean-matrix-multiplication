#!/usr/bin/env bash
# Check the four public statements using a second kernel. No export file is saved.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
modules=(BinaryMM Binary424 Binary425)
roots=(
  Audit43.Binary.matrix_multiplication
  BinaryMM.coefficient_bound
  Binary424.matrix_multiplication
  Binary425.matrix_multiplication
)
lake build "${modules[@]}"
lake env lean bilinear/Audit.lean
prefix="$(lean --print-prefix)"
lake env leanexport "${modules[@]}" -- "${roots[@]}" |
  "$prefix/bin/nanoda_bin" bilinear/nanoda.json
