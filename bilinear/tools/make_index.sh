#!/usr/bin/env bash
# Rebuild the offline documentation from Lean declaration ranges and the manuscript.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build BinaryMM
mkdir -p .lake/index
lake env lean -j1 bilinear/tools/Deps.lean
python3 -B bilinear/tools/index.py
for file in ProofIndex.html ReadingMap.html Concordance.md Locations.tsv; do
  if [[ "${1:-}" == --check ]]; then
    if [[ "$file" == ProofIndex.html ]]; then
      # Different zlib versions may encode the same index differently.
      python3 - ".lake/index/$file" "bilinear/docs/$file" <<'PYTHON'
import base64, gzip, pathlib, sys
def unpack(name):
    page = pathlib.Path(name).read_bytes()
    before, data = page.split(b'id="proof">', 1)
    payload, after = data.split(b'</script>', 1)
    return before, gzip.decompress(base64.b64decode(payload)), after
if unpack(sys.argv[1]) != unpack(sys.argv[2]):
    sys.exit("Outdated proof index. Run bash bilinear/tools/make_index.sh")
PYTHON
    else
      cmp ".lake/index/$file" "bilinear/docs/$file"
    fi
  else
    cp ".lake/index/$file" bilinear/docs/
  fi
done
