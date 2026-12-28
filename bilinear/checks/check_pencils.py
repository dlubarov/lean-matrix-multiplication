"""Classify equation planes using images of stacked pairs, with no search over 4 by 4 bases."""
from itertools import permutations

PAIRS = [None,
         (1,2), (1,16), (1,18), (1,32), (1,36), (1,288), (1,292), (1,576),
         (1,584), (18,35), (18,36), (18,72), (18,260), (18,288), (18,292),
         (18,320), (18,328), (18,1026), (18,1032), (18,1059), (18,1064),
         (292,568), (292,579), (292,584)]


def span(cols):
    V = {0}
    for c in cols:
        V |= {x ^ c for x in V}
    return frozenset(V)


def stack(a, b):
    def col(x, j):
        return sum(((x >> (4*i+j)) & 1) << i for i in range(3))
    return span(col(a, j) | col(b, j) << 3 for j in range(4))


def independent(V):
    return (any(x & 7 for x in V) and any(x >> 3 for x in V)
            and any((x & 7) != x >> 3 for x in V))


def changes():
    for a, b, c in permutations(range(1, 8), 3):
        f = [0, a, b, a^b, c, c^a, c^b, c^a^b]
        if len(set(f)) != 8:
            continue
        for i, j in permutations((1, 2, 3), 2):
            def image(x):
                u, v = f[x & 7], f[x >> 3]
                z = (0, u, v, u^v)
                return z[i] | z[j] << 3
            yield [image(x) for x in range(64)]


def classify():
    # Adding one column at a time generates all subspaces of dimension at most four.
    spaces = {frozenset({0})}
    for _ in range(4):
        spaces = {V | frozenset(x ^ y for x in V) for V in spaces for y in range(64)}
    assert len(spaces) == 2761
    remaining = {V for V in spaces if independent(V)}
    count = len(remaining)
    ops = list(changes())
    assert len(ops) == 168 * 6
    for a, b in PAIRS[1:]:
        V = stack(a, b)
        orbit = {frozenset(op[x] for x in V) for op in ops}
        assert V in orbit and orbit <= remaining
        remaining -= orbit
    assert not remaining
    print(f"Classified {count} admissible images in 24 disjoint orbits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    classify()
