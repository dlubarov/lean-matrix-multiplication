"""Brute force an individual plane from the 'new high' trace.

For all 255 * 1023 pairs of nonzero input masks, work with their
ordinary 80-bit product and check membership in a precomputed 60-bit
triple space. No triangle, pair, or pure-product cases are used.
"""
import sys


def add(basis, x):
    while x:
        pivot = x.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = x
            return
        x ^= basis[pivot]


def span(vectors):
    s = [0]
    for x in vectors:
        s += [z ^ x for z in s]
    return s


def outer(a, b):
    return sum(b << (5*i) for i in range(4) if a >> i & 1)


def check(r, f, g, masks, generators):
    assert len(generators) == 14
    assert masks[0] + masks[1] + masks[2] == (1 << 14) - 1
    vectors = [z << (20 * next(c for c in range(3) if masks[c] >> i & 1))
               for i, z in enumerate(generators)]
    words = {z for w, z in enumerate(span(vectors))
             if bin(f & w).count('1') % 2 == bin(g & w).count('1') % 2 == 0}
    assert len(words) == 4096
    table = [[outer(x, u) for u in range(32)] for x in range(16)]
    products = {}
    lifts = 0
    for a in range(1, 256):
        x, y = a % 16, a // 16
        for b in range(1, 1024):
            v, u = b % 32, b // 32
            p, q = table[x][u], table[y][v]
            m, n = table[x][v], table[y][u]
            triple = p | (q << 20) | ((p ^ q ^ m ^ n) << 40)
            if triple in words:
                add(products, m | (p << 20) | (q << 40) | (n << 60))
                lifts += 1
    print(f'{lifts} allowed products, ordinary rank {len(products)}, expected {r}')
    assert len(products) == r


if __name__ == '__main__':
    found = 0
    for line in sys.stdin:
        if line.startswith('new high: '):
            a = line.split()
            check(int(a[2]), int(a[4]), int(a[5]), list(map(int, a[7:10])),
                  list(map(int, a[11:])))
            found += 1
    if not found:
        raise RuntimeError('Missing sample in input')
