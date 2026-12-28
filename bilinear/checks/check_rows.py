"""Independent checks for the last row type, Sections 65–67.

Adapted from the project's to7/Check_to7.py. Uses only Python 3.10+.
The rectangular rank theorem in (127) is an external mathematical input.
"""


def dot(x, y):
    return (x & y).bit_count() & 1


def check_last():
    from itertools import product
    from collections import Counter

    # Ordered pairs of independent binary rows, with the first row low.
    space = range(64)
    rows = range(8)
    O = [x+8*y for x,y in product(rows,repeat=2) if x and y and x!=y]
    assert len(O)==42
    assert Counter(sum(dot(z,x) for z in O) for x in space if x)=={24:21,20:42}

    # Directly evaluate the truth tables on O by walking through all
    # coefficient lists in Gray code order. Linear terms come first.
    basis = [sum((z&u==u)<<i for i,z in enumerate(O))
             for k in range(3) for u in space if u.bit_count()==k]
    assert len(basis)==22
    weights=Counter()
    g=0
    for i in range(1,1<<22):
        g ^= basis[(i&-i).bit_length()-1]
        w = g.bit_count()
        if i<128:
            assert w>=18
        weights[w]+=1
    assert min(weights)==6 and sum(weights.values())==(1<<22)-1
    print('Quadratic restrictions, excluding zero:',dict(sorted(weights.items())))

    # (128) through (131). U is the upper bound on the sum of weights.
    assert 7+4==11 and 11//3==3
    for j in range(2):
        bound={}
        for n in range(23,35-j):
            m=34-n
            for D in range(max(0,27-n),m-j+1):
                U=84*n+4*(24*(m-j)-2*D)
                assert U<=2956-96*j
                bound[n%2]=max(bound.get(n%2,0),U)
        if j:
            assert max(bound.values())<17*168+72-22
            # Upper bound on four times the sum of absolute deviations.
            assert max(bound.values())-17*168+4*11<2*42
            assert bound[0]-17*168+4*11<=4*11
        else:
            assert max(bound.values())<18*168-22
            assert max(bound.values())-17*168-72+4*3<=4*10
    assert 11<18 and 11//2<6 and 7<8
    print('Fiber weight bounds passed.')

    # Verify (134) on every character. LHS at (s,t) for a unit mass
    # at (u,v) is the character sum for their difference.
    for d in space:
        s,t=d%8,d//8
        assert sum(1-2*dot(z,d) for z in O)==64*(not d)-8*((not s)+(not t)+(s==t))+2
    # Transpose the shifts in the mixed difference.
    for z in O:
        def mixed(h,k):
            return sum((1-2*dot(z,w))*sg for w,sg in
                       [(0,1),(h,-1),(8*k,-1),(h+8*k,1)])
        assert any((mixed(h,k)-mixed(k,h))%8 for h,k in product(rows,repeat=2))

    # Compute the possible sorted individual g_i lists for (135).
    # Each entry is in [-12,12] and their absolute sum is at most 12.
    from itertools import combinations_with_replacement
    def lists(residues,n):
        return combinations_with_replacement([v for v in range(-12,13)
                                               if v%8 in residues],n)
    valid=set()
    for r in range(8):
        for a in lists({r},8):
            if sum(map(abs,a))<=12:
                valid.add(a)
        for a in lists({r},4):
            for b in lists({(r+4)%8},4):
                assert sum(map(abs,a+b))>12
    assert valid=={(0,)*8, (1,)*8, (-1,)*8, (0,)*7+(8,), (-8,)+(0,)*7}
    for a,b,c in product(valid,repeat=3):
        B=sum(a)
        if sum(b)!=B or sum(c)!=B or not B:
            continue
        if (a[0]+b[0]+c[0]-B//4)%8==0:
            assert sum(len(set(g))==1 for g in (a,b,c))==2
    # Check the full coefficient array recovered from all three possible
    # locations of the nonconstant marginal and each spike coordinate.
    for sign, index, spike in product((-1,1),range(3),rows):
        def entry(s,t):
            return sign * int((s,t,s^t)[index] == spike)
        if entry(0,0) != 1:
            continue
        terms = {(s,t) for s,t in product(rows,repeat=2) if entry(s,t)}
        assert sign == 1 and spike == 0 and len(terms) == 8
        assert all(s == 0 for s,t in terms) or all(t == 0 for s,t in terms) or all(s == t for s,t in terms)
    print('Mixed differences and integer sums passed.')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_last()
