#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 check.py 425-33.txt
for source in triangles projections; do
    "${CXX:-c++}" -std=c++17 -O3 "$source.cpp" -o "$work/$source"
done
"$work/triangles" > "$work/reps" 2> "$work/summary"
cat "$work/summary"
for d in 13 14; do
    "$work/projections" "$d" < "$work/reps" > "$work/result"
    cat "$work/result"
    cat "$work/result" >> "$work/summary"
done
diff -u expected.txt "$work/summary"
echo 'Replay matched all expected counts.'
