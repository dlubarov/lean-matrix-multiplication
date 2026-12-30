"""Construct and check the 33-product ring formula in Sections 15–16.

No search or nonstandard package is needed. Run with --write to regenerate
425-integer.txt. With no flag the three versions (construction, text file,
Lean certificate) must agree.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Enable assertion checking before running this program.")

ROOT = Path(__file__).resolve().parent
VERTICES = """
Q 0+0- 00+0-
P 0-00 00-00
R 000+ 0000-
Q -+00 -0000
R -000 +0-00
P -00- 0+000
Q +000 0+00+
Q +0-0 +0-+0
R 0+0+ ++000
R 0+-+ 00+++
P 00+0 000+0
Q 00-+ 000++
R +0-0 ++000
"""
# Each tuple is (p,q,r,a,b,c,d), with vertices numbered from one.
# x_p - a x_q = b x_r and u_p - c u_q = d u_r.
TRIANGLES = [
    (6,  4,  9,  1, -1,  1,  1),
    (2, 12, 10,  1, -1,  1, -1),
    (2,  4,  5, -1,  1,  1,  1),
    (2,  1,  3, -1, -1, -1,  1),
    (6,  7,  3, -1, -1,  1,  1),
    (11,12,  3, -1,  1,  1,  1),
    (11, 8,  5, -1, -1,  1, -1),
]


def unpack(s):
    return [{'0': 0, '+': 1, '-': -1}[v] for v in s]


def scale(row, c):
    return [v*c for v in row]


def add(row, other, c=1):
    assert len(row) == len(other)
    return [v + c*w for v, w in zip(row, other)]


def tensor(x, u):
    return [i*j for i in x for j in u]


def dual(rows):
    """The measurement matrix acts on the 20 entries of AB in row order."""
    n = len(rows)
    work = [[Fraction(v) for v in row] + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(rows)]
    det = 1
    for i in range(n):
        k = next(k for k in range(i, n) if work[k][i])
        if i != k:
            work[i], work[k] = work[k], work[i]
            det = -det
        pivot = work[i][i]
        det *= pivot
        work[i] = [v / pivot for v in work[i]]
        for j in range(n):
            if j != i:
                work[j] = add(work[j], work[i], -work[j][i])
    assert det == 1
    inv = [row[n:] for row in work]
    assert all(z.denominator == 1 for row in inv for z in row)
    columns = [list(map(int, column)) for column in zip(*inv)]
    assert all(sum(a*b for a, b in zip(row, col)) == int(i == j)
               for i, row in enumerate(rows) for j, col in enumerate(columns))
    return columns


def construct():
    # A forms use column order. B forms use row order.
    color, x, u = {}, {}, {}
    for i, line in enumerate(VERTICES.strip().splitlines(), 1):
        color[i], a, b = line.split()
        x[i], u[i] = unpack(a), unpack(b)
    rows = [tensor(x[i], u[i]) for i in x]
    rows += [tensor(x[p], u[q]) for p, q, *_ in TRIANGLES]
    out = dual(rows)
    # The first product at each vertex is reused by all incident triangles.
    first = {i: scale(out[i-1], -1 if color[i] == 'P' else 1) for i in x}
    terms = []
    for j, (p, q, r, a, b, c, d) in enumerate(TRIANGLES):
        assert color[p] + color[q] + color[r] == 'PQR'
        assert add(x[p], x[q], -a) == scale(x[r], b)
        assert add(u[p], u[q], -c) == scale(u[r], d)
        f = scale(out[13+j], c)
        terms.append((x[p] + scale(x[q], -a), scale(u[q], c) + u[p], f))
        first[p] = add(first[p], f, -1)
        first[q] = add(first[q], f, a*c)
        first[r] = add(first[r], f, -b*d)

    z, w = [0]*4, [0]*5
    for i in x:
        a, b, f = x[i], u[i], out[i-1]
        if color[i] == 'P':
            terms.extend([(a + scale(a, -1), w + b, first[i]), (a + z, b + b, f)])
        elif color[i] == 'Q':
            terms.extend([(z + a, b + b, first[i]), (scale(a, -1) + a, b + w, scale(f, -1))])
        else:
            terms.extend([(z + a, w + b, first[i]), (a + z, b + w, f)])
    return terms


def check(terms):
    assert len(terms) == 33
    assert all((len(a), len(b), len(p)) == (8,10,20) for a,b,p in terms)
    assert all(abs(x) <= 1 for row in terms for v in row for x in v)
    for i, j, k in product(range(8), range(10), range(20)):
        expected = int(i//4 == j//5 and i%4 == k//5 and j%5 == k%5)
        actual = sum(a[i] * b[j] * p[k] for a,b,p in terms)
        if actual != expected:
            raise ValueError((i,j,k,expected,actual))
    packed = [tuple(sum((v+1) << (2*i) for i,v in enumerate(row)) for row in term)
              for term in terms]
    lean = (ROOT.parent / 'Ring425.lean').read_text().split('def terms', 1)[1].split('def digit', 1)[0]
    assert packed == [tuple(map(int, z)) for z in re.findall(r'\((\d+), (\d+), (\d+)\)', lean)]
    data = ''.join(' '.join(map(str, a+b+p)) + '\n' for a,b,p in terms)
    path = ROOT / '425-integer.txt'
    if '--write' in sys.argv:
        path.write_text(data)
    assert path.read_text() == data
    print('Determinant +1. All 1600 integer coefficients verified.')
    print('33 products with signed unit coefficients agree in the construction, text and Lean.')


if __name__ == '__main__':
    check(construct())
