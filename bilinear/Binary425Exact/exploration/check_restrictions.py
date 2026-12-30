"""Check the two-component rank bound for two or three equations."""
from collections import Counter
from itertools import combinations, product


def rank(words):
    basis = {}
    for v in words:
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)


def contributions(images, k):
    # The low 3k bits store the first block lifted to the external sum
    # modulo the three kernels. The high 3k bits store the projected word.
    for missing in range(3):
        i, j = (missing + 1) % 3, (missing + 2) % 3
        for z in images[i] & images[j]:
            a, b = z << (k * i), z << (k * j)
            word = (a | b) << (3 * k)
            yield word | [0, a ^ b, b][missing]
            yield word | [a ^ b, 0, a][missing]


def subspaces(k):
    seen = {frozenset([0])}
    for v in range(1, 1 << k):
        seen.update([p.union(x ^ v for x in p) for p in seen])
    return [set(p) for p in seen]


for k in (2, 3):
    spaces = subspaces(k)
    results = Counter()
    for images in product(spaces, repeat=3):
        if any(len({i ^ j for i in x for j in y}) < 1 << k
               for x, y in combinations(images, 2)):
            continue
        sizes = tuple(sorted(map(rank, images)))
        s = sum(sizes)
        c = rank(set.intersection(*images))
        two = rank(contributions(images, k))
        assert two == 4 * s - 6 * k - c
        results[sizes, 32 - 2 * (12 + k - s) - two] += 1
    print(k, 'equations, ordered triples', sum(results.values()))
    for (sizes, minimum), count in sorted(results.items()):
        print(sizes, 'minimum', minimum, 'ordered image triples', count)
