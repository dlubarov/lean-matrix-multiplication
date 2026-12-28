"""Section 68. Compute every signed sum directly and compare the Lean inputs.

Needs Python 3.10 or newer. The matrix chart below is the independent one
which enumerates all 4096 matrices and keeps the common zeros.
"""
import re
from pathlib import Path
from check_independent import V, chart, ones, span

ROOT = Path(__file__).resolve().parent


def packed(a):
    assert len(a) == 1024 and min(a) >= 0 and max(a) < 2**20
    return sum(t << (20*i) for i, t in enumerate(a))


def compare(i, h, H, z, planes, J, E):
    src = (ROOT.parent / 'BinaryMM' / 'C16Local.lean').read_text()
    row = src.split(f'def charge{i} : Row where\n')[1].split('\n\n')[0]
    for key, w in [('h', packed(h)), ('H', packed(H)), ('C', max(h)), ('J', J), ('E', E)]:
        assert int(re.search(rf'  {key} := (\S+)', row)[1], 0) == w
    active = [(t, x, y) for t, (x, y, _) in zip(z, planes) if t]
    assert [tuple(map(int, u.split(','))) for u in re.findall(r'⟨([\d,]+)⟩', row)] == active


def audit():
    lines = (ROOT / 'NinePrices.txt').read_text().splitlines()
    assert len(lines) == 46
    print("Type    T    C    Z     J      lower    upper     gap")
    gaps = []
    for i in range(1, 25):
        ranks, planes = chart(i)
        if i == 1:
            h = [int(r == 3) for r in ranks]
            assert sum(h) == 504
            z = [2*int((x, y) in [(4*m, 8*m) for m in (4, 64, 68)])
                 for x, y, _ in planes]
            assert sum(z) == 6
        else:
            h, z = (list(map(int, row.split())) for row in lines[2*i-4:2*i-2])
        assert len(h) == 1024 and len(z) == len(planes)
        assert min(h + z) >= 0 and all(ranks[x] == 3 or h[x] == 0 for x in V)
        H = h.copy()
        E = 0
        if i == 1:
            for m in (4, 64, 68):
                S = span([m, 2*m, 4*m, 8*m])[1:]
                assert len(set(S)) == 15 and all(ranks[x] == 1 for x in S)
                for x in S:
                    H[x] += 3
                E += 3*119
        W = H.copy()
        for t, P in zip(z, planes):
            for x in P:
                W[x] += t
        M = max(sum(W[x] for x in hits) for hits in ones)
        J = sum(W) - 2*M
        T, C, Z = sum(h), max(h), sum(z)
        lower, upper = 36*T + 92*Z - 56*C + 4*E, 68*M
        gap = lower - upper
        assert gap > 0, i
        compare(i, h, H, z, planes, J, E)
        gaps.append(gap)
        print(f"{i:4} {T:5} {C:4} {Z:4} {J:5} {lower:10} {upper:8} {gap:7}")
    print(f"All 24 strict inequalities hold. Smallest gap {min(gaps)} at type {gaps.index(min(gaps))+1}.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    audit()
