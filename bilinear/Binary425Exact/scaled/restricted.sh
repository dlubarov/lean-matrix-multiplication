#!/bin/sh
# Replay just the two remaining support tests, without using symmetries.
set -eu
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
(
  cd ../../..
  export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
  lake build Binary425Exact.Restricted
  lake env lean --run bilinear/Print425Restricted.lean > "$w/products"
)
"${CXX:-c++}" -O3 -std=c++17 cuts.cpp -o "$w/cuts"
"$w/cuts" --restricted < "$w/products"
