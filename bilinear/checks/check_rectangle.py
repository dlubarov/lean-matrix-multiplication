"""Direct arithmetic audit of the three hyperplanes in Sections 44–49.

The Walsh transform uses the eleven free coordinates of the primal matrix.
The independent calculation uses the ranks of the two dual lifts.
Run with Python 3.10 or newer, with assertions enabled.
"""
from collections import Counter


def rank(x):
    rows = [(x >> i) & 15 for i in (0, 4, 8)]
    return len({0, rows[0], rows[1], rows[2], rows[0] ^ rows[1],
                rows[0] ^ rows[2], rows[1] ^ rows[2], rows[0] ^ rows[1] ^ rows[2]}).bit_length() - 1


def transform(v):
    w = v.copy()
    step = 1
    while step < len(v):
        for i in range(len(v)):
            if not i & step:
                w[i], w[i + step] = w[i] + w[i + step], w[i] - w[i + step]
        step *= 2
    return w


def audit(a):
    W = sum(1 << (5*i) for i in range(a))
    h, H = [], []
    for i in range(2048):
        x = (i << 1) | (((i << 1) & W).bit_count() % 2)
        assert (x & W).bit_count() % 2 == 0
        r = rank(x)
        if a == 1:
            h.append((2 + (x & 0x111 == 0)) * (r == 3))
            H.append(h[-1] + (2 + 5 * (x & 15 == 0)) * (r == 1))
        else:
            h.append(3 * (r == 3))
            H.append(h[-1] + 10 * (r == 1))
    F, J = transform(h), transform(H)
    full, lines = [2520, -168, 24, -8], [105, 41, 9, -7]
    square, narrow = [168, -24, 8, -8], [45, 13, -3]
    B = []
    for i, (u, v) in enumerate(zip(F, J)):
        y = i << 1
        r, s = sorted((rank(y), rank(y ^ W)))
        B.append((r == 1) + (s == 1))
        if a == 1:
            j, k = rank(y & 0xeee), rank(y & 0xff0)
            assert u == full[r] + full[s] + square[j]
            assert v == u + lines[r] + lines[s] + 5 * narrow[k]
        else:
            assert 2*u == 3*(full[r] + full[s])
            assert v == u + 5*(lines[r] + lines[s])
    b, m = (168, 56) if a == 1 else (240, 72)
    assert sum(B) == 105 and B.count(2) == [10, 3, 0][a-1]
    assert max(F[1:]) <= m and all(u >= -24 - b*c for u, c in zip(F, B))
    assert min(J) >= (-53 if a == 1 else -94)
    assert (F[0], J[0]) == [(2520, 2891), (3816, 4386), (3768, 4258)][a-1]
    L = [5736, 8800, 7560][a-1]
    D = 37*F[0] - 34*J[0] + (34*(-53) - 360 if a == 1 else 34*(-94) - 504) + 2*L - 264
    margins = []
    for d in (1, 2, 4, 8, 16, 32):
        p, n = d*(d+1)//2, d*(d-1)//2
        U = (F[0] if n else 0) + m*n + 24*p + b*min(2*p, p+21, 105)
        exact = sum(sorted(F, reverse=True)[:n]) - sum(sorted(F)[:p])
        assert exact <= U and d*D > 2*U
        margins.append(d*D - 2*U)
    print(f"rank {a}    totals {F[0]}, {J[0]}    minima {min(F)}, {min(J)}")
    print(f"  lifts {dict(sorted(Counter(B).items()))}    margins {margins}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for a in (1, 2, 3):
        audit(a)
