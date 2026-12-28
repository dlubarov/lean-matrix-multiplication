"""Optional independent checks for sections 10–13 of the seventh audit.

Run with Python 3.10 or later. There are no inputs or third-party imports.
These checks test consequences used in the proof and run independently
of the Lean project. Bit number 3*i+j represents matrix entry (i,j).
"""
from collections import Counter
from itertools import combinations, product

def span(basis):
    out = [0]
    for x in basis:
        out += [x ^ y for y in out]
    return out

def rank(x):
    return len(set(span([x & 7, (x >> 3) & 7, x >> 6]))).bit_length() - 1

R = [rank(x) for x in range(512)]

def forms(w):
    return [x for x in span(w) if R[x] == 1]

def spaces():
    # If the annihilator W contains a rank-one point, choose bases sending
    # that point to bit 0. Row reduce W modulo that point in eight bits.
    for pivots in combinations(range(1, 9), 3):
        rows = [[(1 << j) ^ x for x in span([1 << k for k in range(j+1, 9)
                 if k not in pivots])] for j in pivots]
        for v in product(*rows):
            yield (1,) + v

def check_count():
    # For each possible equation a, bit x is set iff a annihilates x.
    ker = [sum(1 << x for x in range(512) if not ((x & a).bit_count() & 1))
           for a in range(512)]
    mask = [sum(1 << x for x in range(512) if R[x] == k) for k in range(4)]
    count = 0
    survivors = Counter()
    for W in spaces():
        count += 1
        ones = forms(W)
        if any(R[x ^ y] == 1 for x,y in combinations(ones, 2)):
            continue
        H = ker[1] & ker[W[1]] & ker[W[2]] & ker[W[3]]
        assert H.bit_count() == 32
        s, r = (H & mask[1]).bit_count(), (H & mask[3]).bit_count()
        p = len(ones)
        assert 1 <= p <= 4
        assert 2*s >= p*(p-1)
        assert r == 10 + 2*s - 4*p and r >= 4
        assert not any((H & mask[3] & ~ker[a]).bit_count() % 2
                       for a in (1 << j for j in range(9)))
        survivors[p] += 1
    assert count == 97155
    print("Annihilators through one fixed rank-one point:", count)
    print("Passing the no-four-in-a-plane test by number of points:", sorted(survivors.items()))

def bit(v,w):
    return (v & w).bit_count() & 1

def apply(x,v):
    return sum(bit(v, (x >> (3*i)) & 7) << i for i in range(3))

def check_planes():
    # Include all rank-two triples with invertible pairwise sums, even
    # those for which the sum of all three matrices is singular.
    image = [[apply(x,v) for v in range(8)] for x in range(512)]
    right = {x: image[x].index(0,1) for x in range(512) if R[x] == 2}
    planes = {x: set(image[x]) - {0} for x in right}
    common = {}
    larger = {x: set() for x in right}
    for x,y in combinations(right, 2):
        if R[x ^ y] != 3:
            continue
        larger[x].add(y)
        u, = planes[x] & planes[y]
        assert u in (image[x][right[y]], image[y][right[x]])
        common[x,y] = common[y,x] = u

    def excluded(x,y,z):
        u = common[x,y]
        a,b = right[x],right[y]
        return all(image[w][t] != u for w in (z ^ x,z ^ y) for t in (a,b,a ^ b))

    count = Counter()
    for x in right:
        for y in larger[x]:
            for z in larger[x] & larger[y]:
                num = sum((excluded(x,y,z), excluded(y,z,x), excluded(z,x,y)))
                assert num < 3
                count[num] += 1
    print("Pairs of rank two with invertible sum:", len(common)//2)
    print("Unordered triples by number of pairs satisfying (17):", sorted(count.items()))
    print("Unordered triples checked:", sum(count.values()))

if __name__ == "__main__":
    check_count()
    check_planes()
