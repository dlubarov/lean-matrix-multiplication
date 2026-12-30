"""Exact ranks for the word-space tests. Input lines have a,b[,output] masks."""
from functools import reduce
from itertools import combinations
from pathlib import Path
import sys


def multiply(a, b):
    """Binary polynomials stored low degree first in the bits."""
    c = 0
    while b:
        c ^= a << ((b & -b).bit_length() - 1)
        b &= b - 1
    return c


def divide(a, b):
    assert b
    q = 0
    while (d := a.bit_length() - b.bit_length()) >= 0:
        q ^= 1 << d
        a ^= b << d
    return q, a


def gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return a


def shifted_rank(rows):
    """Check the generic rank independently by binary shifts.

    For polynomial degree d, rank r and N shifts, rN <= binary rank <=
    r(N+d). The lower bound uses independent rows. For the upper bound
    project injectively onto r columns and count coefficient positions.
    Choose N > r*d so the integer quotient is exact.
    """
    d = max(0, max(x.bit_length() for row in rows for x in row) - 1)
    n = 1 + d * min(len(rows), len(rows[0]))
    encoded = [sum(x << ((n + d) * j) for j, x in enumerate(row)) for row in rows]
    return binary_rank(x << i for x in encoded for i in range(n)) // n


def rank(rows):
    """Eliminate over F2(t) using only polynomial row operations."""
    pivots = {}
    for row in rows:
        w = list(row)
        while any(w):
            i = next(j for j, x in enumerate(w) if x)
            if i not in pivots:
                h = reduce(gcd, w)
                pivots[i] = [divide(x, h)[0] for x in w]
                break
            p = pivots[i]
            h = gcd(w[i], p[i])
            c, d = divide(p[i], h)[0], divide(w[i], h)[0]
            w = [multiply(c, x) ^ multiply(d, y) for x, y in zip(w, p)]
    assert len(pivots) == shifted_rank(rows)
    return len(pivots)


def binary_rank(rows):
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def outer(x, u):
    return sum(u << (5 * i) for i in range(4) if x >> i & 1)


def tests(terms):
    w, h, joint, m = [], [], [], []
    yc, squares, yd, alignment = [], [], [], []
    for a, b in terms:
        assert 0 < a < 256 and 0 < b < 1024
        x, y, u, v = a % 16, a // 16, b // 32, b % 32
        p, q, r = outer(x, u), outer(y, v), outer(x ^ y, u ^ v)
        w.append(p | q << 20 | r << 40)
        joint.extend((p, q, r))
        m.append(outer(x, v))
        left = [i ^ (j << 1) for i, j in zip(bits(x, 4), bits(y, 4))]
        right = [i ^ (j << 1) for i, j in zip(bits(u, 5), bits(v, 5))]
        yc.append([multiply(i, j) for i in left for j in right])
        squares.append([multiply(multiply(i, i), j) for i in left for j in right])
        yd.append([i * j for i in left for j in bits(w[-1], 60)])
        wedge = 0
        for z, (i, j) in enumerate(combinations(range(4), 2)):
            det = ((x >> i & y >> j) ^ (x >> j & y >> i)) & 1
            wedge |= (det * b) << (10 * z)
            # (x+t y) wedge G(u+t v) = 0, with 20 unknowns in G.
            alignment.append([multiply(left[i] if k == j else left[j] if k == i else 0, rj)
                              for k in range(4) for rj in right])
        h.append(wedge)

    # Eliminate the matched span E from each first block. Append E basis
    # rows with H part zero, so rank([M,H] mod E) - rank(M mod E)
    # can be computed without choosing quotient coordinates.
    delta = binary_rank(joint + [x | y << 20 for x, y in zip(m, h)]) - binary_rank(joint + m)
    return dict(terms=len(w), W=binary_rank(w), YC=rank(yc), square_products=rank(squares),
                YD=rank(yd), H=binary_rank(h), delta=delta, alignment_nullity=20-rank(alignment))


if __name__ == '__main__':
    lines = Path(sys.argv[1]).read_text().splitlines()
    print(tests([tuple(map(int, line.split()[:2])) for line in lines if line.strip()]))
