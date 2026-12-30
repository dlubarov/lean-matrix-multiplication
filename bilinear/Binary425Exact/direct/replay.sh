#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for target in six grid direct; do
    "${CXX:-c++}" -std=c++17 -O3 "$target.cpp" -o "$work/$target"
done
"$work/six" > "$work/all" 2> "$work/cores"
tail -n 7 "$work/cores"
awk -v d="$work" '{print > (d "/r" $1)}' "$work/all"
for r in 11 12 13 14; do
    echo "Checking matched rank $r"
    "$work/direct" < "$work/r$r" > "$work/d$r" 2> "$work/trace$r"
    head -n 4 "$work/d$r"
done
for pair in 10-4 9-4 9-5; do
    echo "Checking square pattern $pair"
    "$work/grid" "${pair#*-}" < "$work/r${pair%-*}" > "$work/d$pair" 2> "$work/trace$pair"
    head -n 2 "$work/d$pair"
done
python3 audit.py < samples.txt
python3 summarize.py "$work" > "$work/actual"
diff -u expected.txt "$work/actual"
echo "All dimension-14 counts matched."
