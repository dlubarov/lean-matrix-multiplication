"""Compare the printed formula, the Lean certificate and the input to check.py."""
import re
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
rows = [tuple(map(int, s.split())) for s in (here / '425-33.txt').read_text().splitlines()]
lean = (here.parent / 'Upper425.lean').read_text().split('def terms', 1)[1].split('def test', 1)[0]
certificate = [tuple(map(int, triple)) for triple in re.findall(r'\((\d+), (\d+), (\d+)\)', lean)]
source = (here.parents[1] / 'docs' / 'Binary425Exact.tex').read_text()
table = source.split(r'\sheet{The witness', 1)[1].split(r'\end{tabular}', 1)[0]


def parse(lines):
    grid = [list(map(int, line.split())) for line in lines if re.fullmatch(r'\s*\d+(?:\s+\d+){8}\s*', line)]
    if len(grid) != 11:
        raise ValueError('Expected eleven witness rows')
    return [tuple(row[i:i+3]) for i in (0, 3, 6) for row in grid]


printed = parse(table.replace('&', ' ').replace('\\\\', '').splitlines())
if len(rows) != 33 or not rows == certificate == printed:
    raise ValueError('Witness mismatch between TeX, text file and Lean')
print('All 99 masks agree in TeX, text file and Lean.')
if '--pdf' in sys.argv:
    pdf = here.parents[1] / 'docs' / 'Binary425Exact.pdf'
    pages = subprocess.check_output(['pdftotext', '-layout', str(pdf), '-']).decode().strip().split('\f')
    if rows != parse(pages[-1].splitlines()):
        raise ValueError('PDF mismatch')
    print('All 99 PDF masks agree.')

    # Check the two side-by-side tables defining the signed construction.
    sys.dont_write_bytecode = True
    from integer import TRIANGLES, VERTICES

    vertices, triangles = [], []
    for line in pages[-3].replace('−', '-').splitlines():
        bits = line.split()
        if len(bits) < 4 or not bits[0].isdigit() or bits[1] not in ('P', 'Q', 'R'):
            continue
        if int(bits[0]) != len(vertices) + 1:
            raise ValueError('Wrong vertex number')
        vertices.append(' '.join(bits[1:4]))
        if len(bits) > 4 and bits[4].isdigit():
            signs = [{'+': 1, '-': -1}[s] for s in bits[7:]]
            triangles.append(tuple(list(map(int, bits[4:7])) + signs))
    if vertices != VERTICES.strip().splitlines() or triangles != TRIANGLES:
        raise ValueError('Mismatched signed construction in PDF')
    print('All 13 vertices and 7 signed triangles agree with the PDF.')
