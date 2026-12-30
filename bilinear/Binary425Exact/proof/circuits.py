"""Independent small binary check for the linear-residual case in circuits.md.

A 4-bit label a=x+4y represents the two columns of a 2x2 matrix.
An 8-bit entry packs two such matrices, AB high, AC low, except in
the final plane list, which packs (X0,Y0) low and (X1,Y1) high.
"""
from collections import Counter
from itertools import combinations, product


def span(values):
    result = {0}
    for value in values:
        result |= {x ^ value for x in result}
    return result


def join(a, b):
    return (a << 4) | b


def check_independence(plane):
    # Images of the two equations on the four words Y_i g_0, Y_i g_1.
    # A binary pair (x,y) contributes x+t*y coordinatewise.
    def row(z):
        return [(z >> i & 1) | ((z >> (i + 2) & 1) << 1)
                for i in (0, 1, 4, 5)]

    def mul(a, b):
        return a * (b & 1) ^ (a << 1) * (b >> 1)

    u, v = map(row, plane[:2])
    assert any(mul(u[i], v[j]) != mul(u[j], v[i])
               for i, j in combinations(range(4), 2))


def check(groups):
    # In each group choose one label L. The group contribution to
    # sum a tensor T is L tensor s + (L+L') tensor t, where t is
    # the T-sum on the second label, or zero for a singleton.
    a, b, c = groups
    columns = [join(a[0] ^ b[0], a[0] ^ c[0])]
    for group, mask in zip(groups, (17, 16, 1)):
        if len(group) == 2:
            columns.append((group[0] ^ group[1]) * mask)
    image = span(columns)
    if len(image) > 8:
        return
    # A binary weight on the positions of each circuit contributes
    # freely on each label, with shared weights on their intersection.
    allowed = span(x * mask for group, mask in zip(groups, (17, 16, 1))
                   for x in group)
    for h, i, j in product(image, repeat=3):
        # For both 4-bit halves, high column equals next low column.
        if ((h >> 2) & 51) != (i & 51) or ((i >> 2) & 51) != (j & 51):
            continue
        if span((h, i, j)) != image:
            continue
        # Recover the contributions (X0,Y0), (X1,Y1).
        m0 = (h & 51) | ((j & 51) << 2)
        m1 = (i & 51) | (j & 204)
        if m0 not in allowed or m1 not in allowed:
            continue
        ab = join(m1 >> 4, m0 >> 4)
        ac = join(m1 & 15, m0 & 15)
        assert ab and ac and ab != ac
        yield tuple(sorted((ab, ac, ab ^ ac)))


def main():
    labels = [x | (y << 2) for x in (1, 2, 3) for y in (1, 2, 3) if x != y]
    groups = [(x,) for x in labels] + list(combinations(labels, 2))
    count = Counter()
    planes = set()
    # Every pair of groups uses at least three distinct labels, hence
    # no group type can repeat. Group order and label order are arbitrary.
    for triple in combinations(groups, 3):
        if any(len(set(a + b)) < 3 for a, b in combinations(triple, 2)):
            continue
        for plane in check(triple):
            count[sum(map(len, triple))] += 1
            check_independence(plane)
            planes.add(plane)
    assert len(planes) == 6
    assert len({v for p in planes for v in p}) == 3 * len(planes)
    print("grouped cases", sorted(count.items()))
    print("disjoint planes with independent images", sorted(planes))


if __name__ == "__main__":
    main()
