"""Check every coefficient of a binary 4 by 2 by 5 bilinear formula."""
import sys
from pathlib import Path


def dimension(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def directions(a, width):
    x, y = a % (1 << width), a >> width
    return x, y, x ^ y


def outer(x, u):
    return sum(u << (5 * i) for i in range(4) if x >> i & 1)


def check(path):
    terms = [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()
             if line.strip()]
    for a, b, c in terms:
        if not (0 < a < 256 and 0 < b < 1024 and 0 < c < 1048576):
            raise ValueError((a, b, c))
    for i in range(4):
        for j in range(5):
            for s in range(8):
                for t in range(10):
                    actual = sum((a >> s & b >> t & c >> (5*i+j)) & 1
                                 for a, b, c in terms) % 2
                    if actual != (s % 4 == i and t % 5 == j and s // 4 == t // 5):
                        raise ValueError(('wrong coefficient', i, j, s, t))
    print(len(terms), "products, 1600 coefficients verified")
    left = [directions(a, 4) for a, b, c in terms]
    right = [(u, v, w) for v, u, w in (directions(b, 5) for a, b, c in terms)]
    print("Rank-two counts", sum(map(all, left)), sum(map(all, right)))
    triples = [[outer(x, u) for x, u in zip(xs, us)] for xs, us in zip(left, right)]
    dims = list(map(dimension, zip(*triples)))
    print("P, Q, R", dims, "d", sum(dims), "h", dimension(z for row in triples for z in row),
          "dim W", dimension(p | q << 20 | r << 40 for p, q, r in triples))


if __name__ == '__main__':
    check(sys.argv[1])
