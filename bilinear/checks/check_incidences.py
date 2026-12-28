"""Local numerical checks for Section 58. No square cost table is used."""
from itertools import product


def check():
    # A square matrix is a triple of three-bit columns.
    group = [(x, y, z) for x, y, z in product(range(8), repeat=3)
             if x and y not in (0, x) and z not in (0, x, y, x ^ y)]
    hits = [sum(sum((v[i] >> i) & 1 for i in range(j)) % 2 for v in group)
            for j in range(4)]
    assert len(group) == 168 and hits == [0, 96, 80, 88]
    print("Invertible label hits", hits)

    # Evaluate every weight and both disjoint dimensions in (105).
    for m, e, f in product(range(15, 35), range(2), range(5)):
        if m < 19-e-f:
            continue
        p, q = m % 2, ((m+1)//2) % 2
        assert 19-m+(p == q) <= 2*e+(1 << f)-1
        # h is an arbitrary hit of the chosen direction. Disjointness requires h=0.
        for h, d in product(range(2), repeat=2):
            if d > min(1-h, f):
                continue
            r, k = m-18-h, e+f-d
            assert r >= -k and r+2*k >= abs(r)
            if p != h:
                assert abs(r) >= 1
            elif p == q:
                assert abs(r) >= 2
    print("Verified the pointwise inequalities in (105) and (108)")

    # Check the aggregate bounds using just the rank counts.
    for n0 in range(35):
        for n1 in range(min(15, 34-n0)+1):
            for n2 in range(35-n0-n1):
                counts = n0, n1, n2, 34-n0-n1-n2
                delta = 19*168 - sum(a*b for a, b in zip(counts, hits))
                assert delta == 200+88*n0-8*n1+8*n2
                assert delta >= 80
                assert all(168-b <= delta for a, b in zip(counts, hits) if a)
    print("Verified the four label bounds for equation (108)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
