"""Separate integer replay. Read certificate data only, no checker imports."""
from itertools import product, combinations
from collections import defaultdict
from functools import reduce
from operator import xor
from pathlib import Path
import functools
HERE = Path(__file__).resolve().parent

def read(name):
    return (HERE / name).read_text().splitlines()

def vec(row):
    return list(map(int, row.split()))
b = '1,2 1,16 1,18 1,32 1,36 1,288 1,292 1,576 1,584 18,35 18,36 18,72 18,260 18,288 18,292 18,320 18,328 18,1026 18,1032 18,1059 18,1064 292,568 292,579 292,584'
Eq = [(0, 0)] + [tuple(map(int, x.split(','))) for x in b.split()]
V = range(1024)

def dot(x, y):
    return (x & y).bit_count() % 2
table = [bytes((dot(x, y) for x in V)) for y in V]
ones = [[j for j, b in enumerate(row) if b] for row in table]

def val(M, x):
    out = 0
    for j, c in enumerate(M):
        if x >> j & 1:
            out ^= c
    return out

def transpose(A, x):
    return sum((dot(c, x) << j for j, c in enumerate(A)))

def basis(n):
    return [1 << j for j in range(n)]

def rank(X):
    u, v, w = (X & 15, X >> 4 & 15, X >> 8 & 15)
    return 4 - sum((i * u ^ j * v ^ k * w == 0 for i, j, k in product(range(2), repeat=3))).bit_length()

@functools.cache
def chart(t):
    a, b = Eq[t]
    pivots = {a.bit_length() - 1, b.bit_length() - 1}
    free = [k for k in range(12) if k not in pivots]
    inverse = {sum(((x >> k & 1) << j for j, k in enumerate(free))): x for x in range(4096) if dot(a, x) == dot(b, x) == 0}
    assert len(inverse) == 1024
    ranks = [rank(inverse[x]) for x in V]
    R = [x for x in V if ranks[x] == 1]
    planes = [(x, y, z) for x, y, z in combinations(R, 3) if x ^ y ^ z == 0]
    return (ranks, planes)

def span(M):
    return [val(M, x) for x in range(1 << len(M))]

def rref(vs):
    rows = sorted(set(vs), reverse=True)
    B = []
    while rows and rows[0]:
        x = rows[0]
        B = [min(y, y ^ x) for y in B] + [x]
        rows = sorted([min(y, y ^ x) for y in rows[1:]], reverse=True)
    return tuple(B)

def classify():
    """Classify from every row-reduced image, starting with the pivot sets."""
    avail = set()
    for k in range(1, 5):
        for p in combinations(range(6), k):
            slots = [(j, z) for j, c in enumerate(p) for z in range(c) if z not in p]
            for m in range(1 << len(slots)):
                cols = [1 << c for c in p]
                for u, (j, z) in enumerate(slots):
                    cols[j] |= (m >> u & 1) << z
                if all((any((dot(z, x) for x in cols for z in test)) for test in [(1, 2, 4), (8, 16, 32), (9, 18, 36)])):
                    avail.add(tuple(reversed(cols)))
    assert len(avail) == 2715
    touched = set()
    GL = [g for g in product(range(1, 8), repeat=3) if len(rref(g)) == 3]
    for t, (a, b) in enumerate(Eq[1:], 1):
        for A, B in product((a, b, a ^ b), repeat=2):
            if A == B:
                continue
            for M in GL:

                def col(c, j):
                    return val(M, sum(((c >> 4 * i + j & 1) << i for i in range(3))))
                R = rref([col(A, j) | col(B, j) << 3 for j in range(4)])
                assert R in avail or (R, t) in touched
                avail.discard(R)
                touched.add((R, t))
    assert not avail
    print('24 classes exhaust', len(touched), flush=True)

def blocks():
    """Accumulate the 1,024 column inequalities by direct containment."""
    T = iter(read('FourPrices.txt'))
    out = {}
    total = 0
    for row in T:
        i, n = vec(row)
        r, P = chart(i)
        z = vec(next(T))
        assert len(z) == len(P) and min(z) >= 0
        H = [sum((w for (x, y, _), w in zip(P, z) if not f[x] and (not f[y]))) for f in table]
        cost = 11 * sum(z)
        C = [0] * 1024
        u = 0
        for j in range(n):
            w, *M = vec(next(T))
            X = span(M)
            assert len(set(X)) == len(X) == 16 and w >= 0
            for x in X[1:]:
                assert r[x] >= 2
                if r[x] == 2:
                    cost += w
                    u += 1
                else:
                    C[x] += w
            a, b, c, d = M
            for j, f in enumerate(table):
                if not (f[a] or f[b] or f[c] or f[d]):
                    H[j] += w
        gap = 34 * min(H) - cost - 11 * max(C)
        assert gap > 0 and (u > 0) == (i == 11) and (i not in out)
        out[i] = gap
        total += n
    assert set(out) == set(range(10, 25))
    print('4-spaces', total, 'min gap', min(out.values()), flush=True)

def column(H):
    return [2 * sum((H[x] for x in row)) for row in ones]

def req(r, P, h, z, q):
    assert len(h) == 1024 and len(z) == len(P) and (min(h + z) >= 0) and all((h[x] == 0 or r[x] == 3 for x in V))
    H = h[:]
    for row, t in zip(P, z):
        for x in row:
            H[x] += t
    a = column(H)
    gain = 4 * sum(((23 if q[x] ^ q[y] ^ q[w] else 24) * t for (x, y, w), t in zip(P, z)))
    gain += sum(((36 if q[x] else 40) * h[x] for x in V))
    gain -= 8 * sum(sorted((h[x] for x in V if not q[x]))[-11:])
    return (gain, a)

def OR(u, v):
    return bytes((a | b for a, b in zip(table[u], table[v])))

def fixed():
    """Use the actual column costs in the fixed-quadratic inequalities."""
    T = iter(read('ColumnWeights.txt'))
    solved = defaultdict(set)
    cut = 0
    direct = 0
    for row in T:
        i, a, b = vec(row[5:])
        r, P = chart(i)
        q = OR(a, b)
        maps = []
        tests = []
        for line in T:
            if line == 'end':
                break
            d = vec(line[4:])
            if line.startswith('gen'):
                m = span(d)
                maps.append(m)
                assert set(m) == set(V)
                for x in V:
                    y = transpose(d, x)
                    assert q[x] == q[y] and r[x] == r[y]
            else:
                tests.append(req(r, P, d[:1024], d[1024:], q))
                cut += 1
        avail = set(V)
        if len(tests) == 2:
            gain, c = tests[0]
            rem = [x for x in V if c[x] + 34 * max(c) < gain]
            assert len(rem) == 2 and 0 in rem
            avail.difference_update(rem)
            for x in rem:
                for m in maps:
                    y = m[x]
                    if y in avail:
                        avail.remove(y)
                        rem.append(y)
        else:
            direct += 1
        gain, c = tests[-1]
        assert gain > 35 * max((c[x] for x in avail))
        solved[i].add(q)
    print('fixed', cut, 'direct', direct, 'reps', sum(map(len, solved.values())), flush=True)
    return solved

def shift(h, D):
    """Test all 1,024 rows in this type without reducing by symmetry."""
    a = sum(h) // 1152
    g = [v - a for v in h]
    L = D - 256 * a
    assert L > 0
    U = 0
    for j in V:
        w = [g[x] * g[x ^ j] for x in V]
        for _ in range(10):
            t = w[::2]
            r = w[1::2]
            w = [u + v for u, v in zip(t, r)] + [u - v for u, v in zip(t, r)]
        U += max(map(abs, w))
    assert L * L > 4 * U
    return L * L - 4 * U

def spectra(F, D):
    A = list(map(abs, F))
    order = sorted(V, key=A.__getitem__, reverse=True)
    todo = {(0,)}
    for k in (1, 2, 4, 8):
        pending = set()
        for T in todo:
            target = 2 * D - sum((A[x] for x in T))
            for y in order:
                if (16 - k) * A[y] < target:
                    break
                if y in T:
                    continue
                new = [x ^ y for x in T]
                if k == 8 and sum((A[x] for x in new)) < target:
                    continue
                pending.add(tuple(sorted([*T, *new])))
        todo = pending
    return todo

def d4(F, D, h, z, P):
    """Use unordered span extension and sum each coset mass directly."""
    c = 0
    best = 10 ** 20
    for B in spectra(F, D):
        u, v, w, k = rref(B)
        m = [0] * 16
        p = [table[u][x] + 2 * table[v][x] + 4 * table[w][x] + 8 * table[k][x] for x in V]
        for x in V:
            m[p[x]] += h[x]
        bonus = sum((t for row, t in zip(P, z) if any((p[x] == 0 for x in row))))
        loss = m[0] + sum(sorted(m[1:])[:5])
        gap = D + 4 * bonus + 4 * loss - 2 * sum(h)
        assert gap > 0
        best = min(best, 4 * gap)
        c += 1
    return (c, best)

def low():
    T = iter(read('Isometries.txt'))
    M = defaultdict(list)
    for line in T:
        i, n = vec(line)
        for j in range(n):
            m = span(vec(next(T)))
            r, P = chart(i)
            assert set(m) == set(V) and all((r[x] == r[m[x]] for x in V))
            M[i].append(m)
    solved = fixed()
    T = iter(read('Weights10.txt'))
    out = {}
    for line in T:
        i, a, b = vec(line)
        assert Eq[i] == (a, b)
        r, P = chart(i)
        h = vec(next(T))
        z = vec(next(T))
        assert all((h[x] == h[m[x]] for m in M[i] for x in V))
        L, U = req(r, P, h, z, bytes(1024))
        D = L - 2 * sum(h) - 4 * sum(z) - 35 * max(U)
        F = [sum(h) - u for u in column(h)]
        margin = shift(h, D)
        s, best = d4(F, D, h, z, P)
        S = set(solved[i])
        todo = list(S)
        for q in todo:
            for m in M[i]:
                new = bytes((q[x] for x in m))
                if new not in S:
                    S.add(new)
                    todo.append(new)
        test = 0
        for u, v in combinations(range(1, 1024), 2):
            if u ^ v > u:
                continue
            a = F[0] - F[u] - F[v] - F[u ^ v]
            if a < D:
                continue
            q = OR(u, v)
            if a < D + 4 * sum((t for (x, y, w), t in zip(P, z) if not q[x] ^ q[y] ^ q[w])):
                continue
            test += 1
            assert q in S
        print('type', i, margin, test, len(solved[i]), s, best, flush=True)
        out[i] = (test, s)
    assert set(out) == set(range(3, 10))
    assert tuple(map(sum, zip(*out.values()))) == (225, 974)
if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    classify()
    blocks()
    low()
