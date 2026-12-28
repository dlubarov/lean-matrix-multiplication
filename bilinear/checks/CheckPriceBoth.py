"""Small standalone verifier for PriceNine.cpp output. Python 3, standard library.
Checks both minimum weights ten and eleven on the same input file.
Starts from the 24 independent pencil types of Audit43.PencilData, in order.
Matrices use 12 bits with row zero in the low nibble.
"""
from collections import Counter
from pathlib import Path
import sys

PENCILS = [(1,2),(1,16),(1,18),(1,32),(1,36),(1,288),(1,292),(1,576),
           (1,584),(18,35),(18,36),(18,72),(18,260),(18,288),(18,292),
           (18,320),(18,328),(18,1026),(18,1032),(18,1059),(18,1064),
           (292,568),(292,579),(292,584)]
SPLIT = (1,2,1152)

def span(basis):
    pts = [0]
    for v in basis:
        assert v not in pts
        pts += [x ^ v for x in pts]
    return pts

def rank(x):
    a,b,c = x&15, (x>>4)&15, x>>8
    return len({0,a,b,c,a^b,a^c,b^c,a^b^c}).bit_length()-1

def kernel(rows):
    # Eliminate highest pivots first, enumerate free bits from low to high.
    pivot = {}
    for r in rows:
        while r and r.bit_length()-1 in pivot:
            r ^= pivot[r.bit_length()-1]
        assert r
        pivot[r.bit_length()-1] = r
    basis = []
    for i in range(12):
        if i in pivot:
            continue
        p = 1 << i
        for j in sorted(pivot):
            if (p & pivot[j]).bit_count()%2:
                p ^= 1 << j
        assert all((p & x).bit_count()%2==0 for x in rows)
        basis.append(p)
    pts = span(basis)
    assert len(pts)==512
    return pts

def walsh(x):
    y, s = list(x), 1
    while s < len(x):
        for base in range(0,len(x),2*s):
            for i in range(base,base+s):
                y[i], y[i+s] = y[i]+y[i+s], y[i]-y[i+s]
        s *= 2
    return y

def columns(pts, mode):
    if not mode:
        return list(range(512))
    H = [x for x in range(512) if not pts[x]&15]
    assert len(H)==128
    def kills(l,P):
        return all((x&l).bit_count()%2 == 0 for x in P)
    if mode==1:
        return [l for l in range(512) if not kills(l,H)]
    assert mode==2
    triples = [[x for x in H if a*(pts[x]>>4&15) ^ b*(pts[x]>>8)==0]
               for a,b in [(1,0),(0,1),(1,1)]]
    for T in triples:
        assert len(T)==8 and all(rank(pts[x])==1 for x in T if x)
        assert all(x^y in T for x in T for y in T)
    return [l for l in range(512) if kills(l,H) or not any(kills(l,T) for T in triples)]

def price(W, args):
    mode, claim, top = map(int,args[:3])
    assert mode in ((1,2) if W==SPLIT else (0,))
    pts = kernel(W)
    r = list(map(rank,pts))
    p, q = [0]*512, [0]*512
    base, maximum = 0,0
    for field in args[3:]:
        tag,s = field.split('=')
        n = int(s)
        assert n>0
        maximum = max(maximum,n)
        if tag[0]=='p':
            x = int(tag[1:])
            assert 0<x<512
            p[x] += n
            continue
        assert tag[0]=='s' and tag[-1]==','
        S = set(map(int,tag[1:-1].split(',')))
        base += {3:23,7:56,15:120}[len(S)]*n
        assert all(0<x<512 and r[x]==1 for x in S)
        assert all(x==y or x^y in S for x in S for y in S)
        for x in S:
            q[x] += n
    base += sum([0,5,4,9][r[x]]*w for x,w in enumerate(p))
    # At minimum ten there are at most eleven exceptional rank-three tests.
    losses = sorted((p[x] for x in range(512) if r[x]==3),reverse=True)
    base10 = base - sum(losses[:11])
    f = walsh([a+b for a,b in zip(p,q)])
    floor = min(f[l] for l in columns(pts,mode))
    gap = 4*base10 - 33*f[0] + (29*floor+4*min(f) if mode==1 else 33*floor)
    assert gap == claim and gap>0 and maximum==top
    # At minimum eleven use total deficit 28, individual cap 2.
    # Rank one has half-weight ≥6 and only 32 augmented columns are available.
    # The split H contains a rank-one triple and thus occupies ≥28 of them.
    # Hence mode 1 is unconditional there and mode 2 is unnecessary.
    if mode == 2:
        return mode,top,gap,None
    base11 = base + sum(p[x] for x in range(512) if r[x]==1) - 2*sum(losses[:14])
    gap11 = 4*base11 - 32*f[0] + (28*floor+4*min(f) if mode==1 else 32*floor)
    assert gap11 > 0
    return mode,top,gap,gap11

def change(W, packed):
    left = span([(packed>>(3*i))&7 for i in range(3)])
    right = span([(packed>>(9+4*i))&15 for i in range(4)])
    assert sorted(left)==list(range(8)) and sorted(right)==list(range(16))
    def move(x):
        a,b,c = right[x&15],right[(x>>4)&15],right[x>>8]
        y = 0
        for i in range(4):
            z = left[((a>>i)&1)+2*((b>>i)&1)+4*((c>>i)&1)]
            y |= ((z&1)|((z&2)<<3)|((z&4)<<6)) << i
        return y
    return frozenset(span(map(move,W)))

def verify(path):
    modes,done,links,counts = {},set(),{},Counter()
    gaps10,gaps11 = [],[]
    for line in Path(path).read_text().splitlines():
        tok = line.split()
        if tok[0]=='links':
            pair = tuple(map(int,tok[1:3]))
            assert pair not in links
            links[pair] = list(map(int,tok[3:]))
            continue
        W = tuple(map(int,tok[1:4]))
        assert all(0<x<4096 for x in W)
        if tok[0]=='block':
            assert W in [(1,2,4),(1,2,8)]
            done.add(frozenset(span(W)))
            continue
        assert tok[0]=='price'
        mode,maximum,d10,d11 = price(W,tok[4:])
        gaps10.append((d10,W,mode))
        if d11 is not None:
            gaps11.append((d11,W,mode))
        counts[maximum] += 1
        modes.setdefault(W,set()).add(mode)
        if modes[W] == ({1,2} if W==SPLIT else {0}):
            done.add(frozenset(span(W)))
    assert list(links) == PENCILS
    reached = set()
    for a,b in PENCILS:
        zs = [z for z in range(1,4096) if z < min(z^a,z^b,z^a^b)]
        assert len(zs)==len(links[a,b])==1023
        for z,m in zip(zs,links[a,b]):
            image = change((a,b,z),m)
            assert image in done
            reached.add(image)
    assert done == reached and len(done)==380
    assert len(gaps10)==379 and len(gaps11)==378
    for m,gaps in [(10,gaps10),(11,gaps11)]:
        low = min(d for d,_,_ in gaps)
        print(f'Weight {m}, {len(gaps)} inequalities, minimum gap {low}.')
        print('  Example minimizer',min(gaps)[1],'and multiplicity',sum(d==low for d,_,_ in gaps))
        print('  Split gaps',[(mode,d) for d,W,mode in gaps if W==SPLIT])
    print(f'{len(reached)} terminal spaces, {sum(counts.values())} price rows, maximum {max(counts)}.')
    print('All 24 × 1,023 extensions covered by explicit invertible substitutions.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('This verifier requires assertions. Run without -O.')
    verify(sys.argv[1] if len(sys.argv)>1 else 'pn9.txt')
