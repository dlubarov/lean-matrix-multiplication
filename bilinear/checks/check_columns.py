"""Check the direct and two-stage column inequalities for all surviving OR pairs."""
from collections import defaultdict
from pathlib import Path

from check_rectangle import transform, rank
from check_pencils import PAIRS

HERE = Path(__file__).resolve().parent
V = range(1024)


def space(a, b):
    pa, pb = a.bit_length() - 1, b.bit_length() - 1
    assert pa < pb
    free = [j for j in range(12) if j not in (pa, pb)]
    ranks = []
    for i in range(1024):
        x = sum(((i >> t) & 1) << j for t, j in enumerate(free))
        x |= ((x & a).bit_count() & 1) << pa
        x |= ((x & b).bit_count() & 1) << pb
        assert not ((x & a).bit_count() % 2 or (x & b).bit_count() % 2)
        ranks.append(rank(x))
    one = [i for i, r in enumerate(ranks) if r == 1]
    planes = [(i, j, i ^ j) for i in one for j in one if i < j < i ^ j and ranks[i ^ j] == 1]
    return ranks, planes


def linear(images):
    assert len(images) == 10 and all(x in V for x in images)
    g = [0]
    for x in images:
        g += [t ^ x for t in g]
    assert len(set(g)) == 1024
    return g


def adjoint(images):
    return [sum(((x & y).bit_count() & 1) << j for j, y in enumerate(images)) for x in V]


def signature(a, b):
    return bytes(int(bool((x & a).bit_count() & 1 or (x & b).bit_count() & 1)) for x in V)


def costs(data, r, planes, q):
    h, z = data[:1024], data[1024:]
    assert len(data) == 1024 + len(planes) and min(data) >= 0 and not h[0]
    assert all(not h[x] or r[x] == 3 for x in V)
    H = h.copy()
    L = sum(w * (10 - q[x]) for x, w in enumerate(h))
    L -= 2*sum(sorted((h[x] for x in V if not q[x]), reverse=True)[:11])
    for P, t in zip(planes, z):
        for x in P:
            H[x] += t
        L += t * (24 - sum(q[x] for x in P) % 2)
    return 4*L, transform(H)


def columns():
    rejected = defaultdict(set)
    total = 0
    with (HERE / 'ColumnWeights.txt').open() as f:
        for line in f:
            word, i, a, b = line.split()
            i, a, b = int(i), int(a), int(b)
            assert word == 'case' and 0 < a < b < (a ^ b) < 1024
            r, planes = space(*PAIRS[i])
            q = signature(a, b)
            maps, tests = [], []
            for line in f:
                word, *rest = line.split()
                data = list(map(int, rest))
                if word == 'gen':
                    # g acts on frequencies. Its transpose acts on messages.
                    g = linear(data)
                    assert all(r[x] == r[y] and q[x] == q[y]
                               for x, y in enumerate(adjoint(data)))
                    maps.append(g)
                elif word == 'cut':
                    tests.append(costs(data, r, planes, q))
                else:
                    assert word == 'end' and not data
                    break
            else:
                raise AssertionError('Missing end')
            assert len(tests) in (1, 2)
            total += len(tests)
            bad = set()
            if len(tests) == 2:
                lhs, F = tests[0]
                bad = {x for x in V if lhs > 35*F[0] - 34*min(F) - F[x]}
                assert len(bad) == 2
                # Any code realizing the data could be precomposed with each verified
                # automorphism or its inverse. Exclusion propagates both ways.
                pending = list(bad)
                for x in pending:
                    for g in maps:
                        if g[x] not in bad:
                            bad.add(g[x])
                            pending.append(g[x])
            lhs, F = tests[-1]
            assert len(bad) == 1024 or lhs > 35*(F[0] - min(F[x] for x in V if x not in bad))
            assert q not in rejected[i]
            rejected[i].add(q)
            if bad:
                print(f"Type {i} ({a},{b})   2 direct exclusions extend to {len(bad)}")
    assert sum(map(len, rejected.values())) == 32 and total == 38
    print("Checked 38 inequalities for 32 OR representatives")
    return rejected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    columns()
