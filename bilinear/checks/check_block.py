"""Small independent integer checks for the square, Sections 59–64.

Run directly with Python 3.10 or later and assertions enabled.
Uses no cost data, representative list, numerical solver or other project files.
"""
from collections import Counter
from itertools import combinations, product

V = range(512)
identity = 0b100010001


def dot(x, y):
    return (x & y).bit_count() & 1


def times(x, v):
    return sum(dot((x >> (3*i)) & 7, v) << i for i in range(3))


def rank(x):
    return len({times(x, v) for v in range(8)}).bit_length()-1


R = [rank(x) for x in V]
omega = [x for x in V if R[x] == 3]
one = [x for x in V if R[x] == 1]


def check_repeated():
    assert len(omega) == 168
    hit = [sum(dot(x, l) for x in omega) for l in V]
    assert all(b == (0, 96, 80, 88)[R[i]] for i, b in enumerate(hit))
    for j, h in enumerate((1, 17, identity), 1):
        rows = [x for x in omega if not dot(x, h)]
        assert R[h] == j and len(rows) == (0, 72, 88, 80)[j]
        if j == 3:
            rows = [x for x in rows if R[x ^ identity] == 2]
            assert len(rows) == 56
        by = Counter()
        for l in V:
            b = sum(dot(l, x) for x in rows)
            by[b] += 1
            if j != 3:
                assert 2*b == hit[l]+hit[l ^ h]-hit[h]
            if j == 1:
                assert b <= 40 or (b == 48 and R[l] == R[l ^ h] == 1)
            elif j == 2:
                # For each output direction, count a miss precisely when the
                # restricted functional is zero on its whole ruling in ker h.
                miss = 0
                for u in range(1, 8):
                    lines = [sum(v << (3*i) for i in range(3) if (u >> i) & 1)
                             for v in range(1, 8)]
                    miss += all(dot(h, y) or not dot(l, y) for y in lines)
                assert b % 4 == 0 and 5*b <= 240+8*miss
            else:
                assert b <= 32
        print(f"Rank {j}, {len(rows)} tests. Hits and label counts", sorted(by.items()))


def check_moments():
    # Each tuple is (dimension, length, first forbidden count, multiplicity cap).
    # A row bounds c*b^2 below by u*b - v*m*b + w - t*m.
    params = [
        (5, 25, 8, 2), (5, 26, 14, 3), (6, 26, 14, 1),
        (6, 27, 24, 2), (7, 27, 32, 1),
    ]
    for d, n, r0, cap in params:
        Q = 1 << d
        gaps = []
        for r in range(r0, Q, 2):
            if d == 7 and r % 4:
                continue  # two-dimensional equation calculation
            if n <= 26 and d == 5:
                if r % 4 == 0:
                    c, u, v, w, t = cap, 4*cap, 8, 0, 0
                else:
                    c, u, v, w, t = cap, 0, 8, 4*cap, 16
            else:
                c, u, v, w, t = {
                    (6, 26): (1, 4, 12, -4, 12),
                    (6, 27): (4, 0, 28, 0, 49),
                    (7, 27): (1, 4, 24, 0, 100),
                }[d, n]
            # In dimension five on 26 positions the extra multiplicity
            # four forces at most three invertibles in the kernel.
            maximum = 4 if (d, n) == (5, 26) else cap
            for m, b in product(range(maximum+1), range(-r, r+1, 4)):
                if (d, n) == (5, 26) and m == 4 and r+b > 6:
                    continue
                if (d, n) == (6, 27) and m == 2 and r+b > 12:
                    continue
                assert c*b*b >= u*b-v*m*b+w-t*m
            gap = -u*r - v*((n-36)*r+28) + (Q-1)*w - t*n - c*(Q*r-r*r)
            assert gap > 0
            gaps.append(gap)
        print(f"Dimension {d}, length {n}. Smallest moment gap {min(gaps)}")


def check_pairs():
    def cap(m):
        return 12 if m == 8 else 6 if m in (9, 10) else 4 if m == 11 else 3 if m == 12 else 1
    for z in range(3, 9):
        cost = {3: 5, 4: 5, 5: 7, 6: 7, 7: 7, 8: 9}[z]
        for a, b in product(range(max(z, 15-z), 35), repeat=2):
            if a+b+z < 30:
                continue
            bonus = 6 if z == 7 else 4 if z == 8 else 0
            assert cap(a)+cap(b) <= cost + bonus*((a <= 8)+(b <= 8))
    for k in range(1, 16):
        for z, first, base, bonus in ((7, 24, 7, 6), (8, 12, 9, 4)):
            upper = min(first + 7*base + (k-1)*bonus,
                        90+first-12+6*k-5*k*(k-1)//2)
            assert upper < 90 or (z, k, upper) == (7, 4, 91)
    for x, y in combinations(one, 2):
        assert R[x ^ y] <= 2
    # If there is a plane of equations, the intersection size depends only
    # on the three ranks. Check the two extremal cases used in the paper.
    for a, b in combinations(range(1, 512), 2):
        Q = (a, b, a ^ b)
        c = (168+sum((168, -24, 8, -8)[R[t]] for t in Q))//4
        assert c % 4 == 0 and (32 <= c <= 48 or (c == 24 and all(R[t] == 1 for t in Q)))
        assert c <= 40 or (R[a] == 2 or R[b] == 2)
    print("Checked the pair budgets and equation-plane counts")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_repeated()
    check_moments()
    check_pairs()
