#!/bin/sh
set -eu
case "$#:${1-}" in
  0:|1:--with-lean) ;;
  *) echo "Usage: $0 [--with-lean]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
export LC_ALL=C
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
  "$w/cuts" --emit-products < "$w/reps" > "$w/products"
  "$w/fifth" --emit-products > "$w/expanded"
} 2> "$w/result"
cat "$w/result"
awk '$1 == 100663296 && $2 == 1 && $3 == 2 { print $4, $5 }' "$w/products" > "$w/special"
sort "$w/special" > "$w/a"
sort "$w/expanded" > "$w/b"
diff -u "$w/a" "$w/b"
if [ "${1-}" = --with-lean ]; then
  (cd ../../.. && lake env lean --run bilinear/Print425Products.lean) > "$w/lean"
  sort "$w/lean" > "$w/a"
  sort "$w/products" > "$w/b"
  diff -u "$w/a" "$w/b"
  echo "All $(wc -l < "$w/a" | tr -d ' ') product pairs match Lean."
fi
if [ -z "${CXXFLAGS:-}" ]; then
  diff -u expected.txt "$w/result"
fi
