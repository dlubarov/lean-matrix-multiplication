"""Reproduce the final arithmetic of BinaryMM.pdf with Python 3.9+.

No Lean files or third-party packages are needed. Run with assertions enabled.
Inputs are five integer rows and the previously proved local bounds.
"""
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O so all checks are enabled.")

# Count k-dimensional subspaces over the two-element field.
def C(k, d):
    if k < 0 or k > d:
        return 0
    if k == 0:
        return 1
    return C(k, d - 1) + (1 << (d - k)) * C(k - 1, d - 1)


# The diagonal coefficients C(0,4-k) in the triangular system are one.
Q = []
for i in range(5):
    Q.append([
        16**i * C(i, 4-r) - sum(C(i-k, 4-k)*Q[k][r] for k in range(i))
        for r in range(5)
    ])
    print("Q row", i, Q[i])

g = {
     1: (98964, -812, 0, 359, 28),
     2: (10107,  133, 0,  68,  1),
     3: ( 1188,   12, 0,  10,  3),
    40: ( 1062,   18, 0,   5, -3),
    42: (332235,21405,0,-125,-21),
}
for j, row in g.items():
    values = [sum(x*y for x,y in zip(row, col)) for col in zip(*Q)]
    assert min(values) >= 0 and row[2] == 0
    print("degree", j, "character sums", values)

# Check the change of basis to the rows used by the Lean proof.
def basis(row):
    a = [0]*5
    for i in reversed(range(5)):
        a[i] = row[i] - sum(C(k-i, 4-i)*a[k] for k in range(i+1, 5))
    return tuple(a)


assert [basis(row) for row in g.values()] == [
    (69856, 3990, -1021, 331, 28),
    (16, 1077, -202, 67, 1),
    (0, 128, -24, 7, 3),
    (0, 112, -21, 8, -3),
    (24816, 19823, 333, -104, -21),
]


def local(w):
    # At rank three, each side misses a subspace of its ruling.
    limit = 4 if w <= 13 else 3 if w <= 15 else 2
    pairs = [(e,f) for e,f in product(range(limit+1),repeat=2) if e+f >= 20-w]

    def units(d):
        if w in (14, 15) and d == 3:
            return C(2, d)
        if w in (16, 17) and d == 2:
            return 2*C(2, d)
        return 0

    return (min(2**e+2**f-2 for e,f in pairs),
            min(C(3,e)+C(3,f) for e,f in pairs),
            min(units(e)+units(f) for e,f in pairs))


charges = {w: local(w) for w in range(12,43)}
assert list(zip(*charges.values())) == [
    (30,22,14,10,6,4,2,1) + (0,)*23,
    (30,16,2,1) + (0,)*27,
    (0,0,14,7,4,2) + (0,)*25,
]


def B(j,w):
    return sum((-1)**k * comb(w,k) * comb(42-w,j-k) for k in range(j+1))


def value(i,w):
    total = sum(row[i]*B(j,w) for j,row in g.items())
    if i == 1:
        q = (w <= 30)*(26 + 32*max(0,20-w)) + 106*(w%2)
        total += 304*q
    if i == 3:
        d, triples, planes = charges[w]
        total -= 152*(w-11)*d + 665*triples + 454*planes
    return total


peaks = []
for i in range(5):
    weights = [0] if i == 0 else range(15 if i == 1 else 4*i, 43)
    peak = max(value(i,w) for w in weights)
    print("rank", i, "maximum", peak, "at", [w for w in weights if value(i,w) == peak])
    peaks.append(peak)
    assert i == 0 or value(i,16) == peak

assert all(value(2,w) == 0 for w in range(43))
assert basis(peaks) == (26931936,46636,3744,-1275,81)
assert sum(row[0] for row in Q) == 2**16
total = sum(x*row[0] for x,row in zip(peaks,Q)) + 665*450 + 454*2100
assert total == -104118
print("Final upper bound", total)
