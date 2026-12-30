#!/bin/sh
# Run from any directory. The full replay takes substantially longer than the build.
set -eu
case "$#:${1-}" in
  0:|1:--quick) ;;
  *) echo "Usage: $0 [--quick]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
unset CXXFLAGS PYTHONOPTIMIZE
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
(
  cd ../..
  lake build Binary425Exact
  lake env lean bilinear/Audit425Exact.lean
)
python3 -B proof/check-witness.py
python3 -B proof/integer.py
if [ "${1-}" = --quick ]; then
  python3 -B proof/check.py proof/425-33.txt
  echo "Lean and both witnesses passed. Lower-bound searches skipped."
  exit 0
fi
./scaled/replay.sh --with-lean
./proof/replay.sh
./direct/replay.sh
echo "All required replays passed. The paper arguments still require mathematical review."
