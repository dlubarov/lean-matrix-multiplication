"""Generate the anchored cubics in Section 7.

Bits in a polynomial are coefficients in increasing degree. A row of the
last two columns uses the low and high four bits for the two cubics.
"""
import sys
from itertools import combinations, product

BETA = 0b110     # t + t^2
T_BETA = 0b1100


def span(generators):
    result = {0}
    for x in generators:
        result |= {x ^ y for y in result}
    return result


def mod_beta(x):
    """Kill the t bit by adding the prescribed cubic beta."""
    return x ^ BETA if x & 2 else x


def pair(a, b):
    return mod_beta(a) | (mod_beta(b) << 4)


def subspaces(quotient):
    """One padded basis for every subspace of dimension at most three."""
    level = {frozenset([0])}
    for dimension in range(4):
        for space in level:
            seen = {0}
            basis = []
            for x in sorted(space):
                if x not in seen:
                    basis.append(x)
                    seen |= {x ^ y for y in seen}
            assert len(basis) == dimension and seen == space
            yield basis + [0] * (3 - dimension)
        if dimension < 3:
            level = {space.union(x ^ y for y in space)
                     for space in level for x in quotient if x not in space}


def forms():
    # The bottom pair spans either a binary line or a plane. On a plane
    # the smallest two of its three nonzero cubics give a canonical basis.
    bottom = [(a, 0) for a in range(1, 16)]
    bottom += [(a, b) for a, b in combinations(range(1, 16), 2) if b < (a ^ b)]
    assert len(bottom) == 50
    rows = {pair(a, b) for a, b in product(range(16), repeat=2)}
    cache = {}
    for a, b in bottom:
        if not {BETA, T_BETA} <= span((a, a << 1, b, b << 1)):
            continue
        # Use the bottom row to eliminate one more bit whenever possible.
        k = pair(a, b)
        if k not in cache:
            quotient = {min(z, z ^ k) for z in rows}
            cache[k] = list(subspaces(quotient))
        for upper in cache[k]:
            yield upper + [a | (b << 4)]


def admits(g):
    # For images of degree-one vectors the first three columns allow
    # beta and t*beta independently in each of the first three rows.
    def reduce_top(x):
        x = mod_beta(x)
        return x ^ T_BETA if x & 8 else x

    def image(column, shift):
        mask = 0
        for row, entry in enumerate(g):
            x = ((entry >> (4 * column)) & 15) << shift
            mask |= (reduce_top(x) if row < 3 else x) << (5 * row)
        return mask

    reachable = span(image(i, j) for i, j in product(range(2), repeat=2))
    return {BETA << 15, T_BETA << 15} <= reachable


if __name__ == "__main__":
    shapes = sorted(forms())
    good = [g for g in shapes if admits(g)]
    for g in good:
        print(*g)
    print("cubic shapes", len(shapes), "both images", len(good), file=sys.stderr)
