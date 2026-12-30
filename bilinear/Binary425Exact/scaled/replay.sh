#!/bin/sh
set -eu
cd "$(dirname "$0")"
w=$(mktemp -d)
cleanup() {
  if [ "$?" -ne 0 ] && [ -f "$w/result" ]; then cat "$w/result" >&2; fi
  rm -rf "$w"
}
trap cleanup EXIT
for source in solve canon cuts fifth; do
  "${CXX:-c++}" -O3 -std=c++17 ${CXXFLAGS:-} "$source.cpp" -o "$w/$source"
done
{
  python3 generate.py > "$w/forms"
  "$w/solve" < "$w/forms" > "$w/pass"
  "$w/canon" < "$w/pass" > "$w/reps"
  "$w/cuts" < "$w/reps"
  "$w/fifth"
} 2> "$w/result"
cat "$w/result"
if [ -z "${CXXFLAGS:-}" ]; then
  diff -u expected.txt "$w/result"
fi
