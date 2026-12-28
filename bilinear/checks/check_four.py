"""Check the weighted four-space inequalities. Only integer operations are used.

The auxiliary input FourPrices.txt supplies an arbitrary list of four-spaces
and nonnegative weights. Neither maximality nor an orbit argument is needed.
"""
from pathlib import Path

from check_columns import PAIRS, space
from check_rectangle import transform


def check_blocks():
    covered = set()
    with Path(__file__).with_name('FourPrices.txt').open() as f:
        for line in f:
            i, n = map(int, line.split())
            assert 10 <= i <= 24 and i not in covered and n > 0
            rank, planes = space(*PAIRS[i])
            z = list(map(int, next(f).split()))
            assert len(z) == len(planes) and min(z) >= 0
            hits, cost = [0] * 1024, 0
            for _ in range(n):
                t, a, b, c, d = map(int, next(f).split())
                assert t > 0
                Q = [0]
                for y in (a, b, c, d):
                    assert 0 < y < 1024 and y not in Q
                    Q += [x ^ y for x in Q]
                assert all(rank[x] >= 2 for x in Q[1:])
                cost += t*sum(rank[x] == 2 for x in Q[1:])
                for x in Q:
                    hits[x] += t
            maxload = max(h for x,h in enumerate(hits) if rank[x]==3)
            # One four-space contributes 16 times its weight at each missed
            # label, zero elsewhere. Give each ruling plane four copies.
            for t, P in zip(z, planes):
                for x in (0, *P):
                    hits[x] += 4*t
            margin = 34*min(transform(hits)) - 16*(11*maxload + cost + 11*sum(z))
            assert margin > 0, i
            covered.add(i)
            print('Type', i, 'four-spaces', n, 'margin', margin)
    return covered


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_blocks()
