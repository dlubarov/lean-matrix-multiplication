#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-c++}" -std=c++17 -O3 ../proof/triangles.cpp -o "$work/triangles"
"${CXX:-c++}" -std=c++17 -O3 overlap.cpp -o "$work/overlap"
"$work/triangles" > "$work/reps" 2> "$work/counts"
head -n 5 ../proof/expected.txt > "$work/expected"
diff -u "$work/expected" "$work/counts"
cat "$work/counts"
for r in 11 12 13; do
    echo "Checking matched rank $r"
    grep "^$r " "$work/reps" > "$work/r$r"
    "$work/overlap" < "$work/r$r" > "$work/out$r"
    cat "$work/out$r"
    cat "$work/out$r" >> "$work/actual"
done
diff -u expected.txt "$work/actual"
echo 'All overlap counts matched.'
