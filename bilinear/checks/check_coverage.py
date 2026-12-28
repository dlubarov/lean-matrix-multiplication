"""Integer coverage check for the ten-dimensional neighbour in Binary43 audit XX.

Run with Python 3.10 or later, assertions enabled. No solver or external data.
"""
from pathlib import Path

from check_columns import V, columns, linear, adjoint, signature
from check_columns import space
from check_pencils import PAIRS, classify
from check_four import check_blocks
from check_rectangle import transform

HERE = Path(__file__).resolve().parent


class Bound:
    def __init__(self, h, z, rank, planes):
        assert len(h) == 1024 and len(z) == len(planes)
        assert min(h + z) >= 0 and all(rank[x] == 3 or not h[x] for x in V)
        H = h.copy()
        for t, P in zip(z, planes):
            for x in P:
                H[x] += t
        self.h, self.F = h, transform(h)
        self.planes = [(x, y, w) for (x, y, _), w in zip(planes, z) if w]
        T, Z = sum(h), sum(z)
        J = min(transform(H))
        assert 11*max(h) == sum(sorted(h, reverse=True)[:11])
        cost = 3*T - 8*sum(sorted(h, reverse=True)[:11])
        self.G = cost - 13*Z + 35*J
        assert self.G > 0

    def difference(self, i):
        basis = {
            3: (294, 659, 929),
            4: (631, 278, 306, 337, 652, 577),
            5: (283, 110, 385),
            6: (923, 667, 221, 249),
            7: (493, 497, 970, 177),
            8: (207, 607, 133, 322),
            9: (594, 745, 434, 241, 106),
        }[i]
        H = [0]
        for v in basis:
            assert 0 < v < 1024
            H += [x ^ v for x in H]
        assert len(set(H)) == len(H) and 4096 % len(H) == 0
        a = self.F[0] // 1152
        g = [w - a for w in self.h]
        L = self.G - 256*a
        U = 0
        for j in H:
            row = transform([w * g[x ^ j] for x, w in enumerate(g)])
            U += max(max(row), -min(row))
        gap = L*L - (4096 // len(H))*U
        assert L > 0 and gap > 0, (i, L, gap)
        return gap


    def allows_or(self, a, b):
        # b_P is the determinant of the pair restricted to P.
        val = self.F[0] - self.F[a] - self.F[b] - self.F[a ^ b]
        if val < self.G:
            return False
        extra = 0
        for x, y, w in self.planes:
            if not (((a&x).bit_count()*(b&y).bit_count() +
                     (a&y).bit_count()*(b&x).bit_count()) & 1):
                extra += 4*w
                if val < self.G + extra:
                    return False
        return True


def bounds():
    data = {}
    with (HERE / "Weights10.txt").open() as f:
        for row in f:
            i, a, b = map(int, row.split())
            assert (a, b) == PAIRS[i]
            data[i] = Bound(list(map(int, next(f).split())),
                                 list(map(int, next(f).split())), *space(a, b))
    assert set(data) == set(range(3, 10))
    return data


def generators():
    result = {}
    with (HERE / "Isometries.txt").open() as f:
        for line in f:
            i, n = map(int, line.split())
            rank, _ = space(*PAIRS[i])
            result[i] = ([], [])
            for _ in range(n):
                row = list(map(int, next(f).split()))
                m = linear(row)
                assert all(rank[x] == rank[y] for x, y in enumerate(m))
                result[i][0].append(m)
                result[i][1].append(adjoint(row))
    return result


def or_candidates(w):
    return {(u, v) for u in range(1, 1024) for v in range(u+1, 1024)
            if v < u ^ v and w.allows_or(u, v)}


def representatives(pairs, gens):
    todo = set(pairs)
    while todo:
        root = todo.pop()
        seen, pending = {root}, [root]
        for a, b in pending:
            for g in gens:
                u, v = g[a], g[b]
                i, j, _ = sorted((u, v, u ^ v))
                if (i, j) not in seen:
                    seen.add((i, j))
                    pending.append((i, j))
        todo.difference_update(seen)
        yield min(seen)


def four_spaces(w):
    F, threshold = w.F, 2*w.G
    order = sorted(V, key=lambda x: -abs(F[x]))
    assert order[0] == 0
    index = [0]*1024
    for j, x in enumerate(order):
        index[x] = j

    def grow(S, start, value):
        if len(S) == 16:
            if value >= threshold:
                yield S
            return
        # a is the earliest member of the desired space outside S.
        for j in range(start, 1024):
            a = order[j]
            if value + (16-len(S))*abs(F[a]) < threshold:
                break
            if a in S:
                continue
            coset = tuple(a ^ x for x in S)
            if all(index[x] >= j for x in coset):
                yield from grow(S + coset, j+1, value+sum(abs(F[x]) for x in coset))
    yield from grow((0,), 1, F[0])


def shifted_gap(w, S):
    def radical(x):
        return all(not ((x & S[j]).bit_count() & 1) for j in (1, 2, 4, 8))
    z = sum(c for u, v, c in w.planes if radical(u) or radical(v) or radical(u ^ v))
    target = 2 * (w.G + 4 * z)
    T = w.F[0]
    base = target - sum(abs(w.F[j]) for j in S)
    if base > 0:
        return 1, 0, base
    for d, x in [(10, 0)] + [(22, 1 << j) for j in range(10)]:
        rhs = 4*T + sum(abs(d*w.F[j] + (1 - 2*((x & j).bit_count() & 1))*T) for j in S)
        if d*target > rhs:
            return d, x, d*target-rhs
    raise AssertionError(S)


def audit():
    classify()
    assert check_blocks() == set(range(10, 25))
    known = columns()
    gens = generators()
    all_gaps = []
    print("Type   shifted margin   OR planes   OR reps   spaces    smallest gap")
    for i, w in sorted(bounds().items()):
        margin = w.difference(i)
        pairs = or_candidates(w)
        reps = list(representatives(pairs, gens[i][1]))
        assert {signature(a, b) for a, b in reps} == known[i]
        cases = [shifted_gap(w, S) for S in four_spaces(w)]
        all_gaps.extend(cases)
        gaps = [t for d, x, t in cases]
        assert all(gap > 0 for gap in gaps)
        print(f"{i:4} {margin:16} {len(pairs):11} {len(reps):9} {len(gaps):8}"
              f" {min(gaps, default='-'):15}")
    for b, count, margin in [(1, 952, 1424336), (10, 3, 386560), (22, 19, 112504720)]:
        test = [t for d, x, t in all_gaps if b == d]
        assert len(test) == count and min(test) == margin
        print(f"Test {b:2} excludes {len(test):3} supports, least margin {min(test)}.")
    assert not (set(known)-set(range(3, 10)))
    print("All 22 nonruling equation types excluded under the stated neighbour bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    audit()
