"""Verify the joint certificate at weights twelve and thirteen with Python 3.10+, standard library.
Starts from the 380 three-space representatives checked by CheckPriceBoth.py.
Usage:
  python3 CheckPriceEight.py pn9.txt pn8.txt
  python3 CheckPriceEight.py --all pe8.txt
  python3 CheckPriceEight.py pn9.txt small8.txt --pack pn8.txt
"""
from collections import Counter
from pathlib import Path
import sys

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
    assert len(pts)==256
    return pts

def walsh(x):
    y, s = list(x), 1
    while s < len(x):
        for base in range(0,len(x),2*s):
            for i in range(base,base+s):
                y[i], y[i+s] = y[i]+y[i+s], y[i]-y[i+s]
        s *= 2
    return y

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

def price(W, args, packed):
    mode, claim, top = map(int,args[:3])
    assert mode in (0,1,2)
    pts = kernel(W)
    r = list(map(rank,pts))
    p, q = [0]*256, [0]*256
    base = 0
    fields = args[3:]
    if packed:
        masks = [int(x,16) for x in fields[:3]]
        assert len(masks)==3 and all(0<=m<2**256 for m in masks)
        p = [sum(((m>>x)&1)<<i for i,m in enumerate(masks)) for x in range(256)]
        fields = fields[3:]
    subs = []
    maximum = 0
    for field in fields:
        tag,s = field.split('=')
        n = int(s)
        assert n>0
        if tag[0]=='p':
            x = int(tag[1:])
            assert not packed and 0<x<256 and p[x]==0
            p[x] = n
            continue
        assert tag[0]=='s' and tag[-1]==','
        S = set(map(int,tag[1:-1].split(',')))
        base += {3:23,7:56,15:120}[len(S)]*n
        assert all(0<x<256 and r[x]==1 for x in S)
        assert all(x==y or x^y in S for x in S for y in S)
        for x in S:
            q[x] += n
        maximum = max(maximum,n)
        subs.append(field)
    assert p[0]==0 and max(maximum,max(p))==top<=7
    base += sum((0,6,4,9)[k]*w for k,w in zip(r,p))
    losses = sorted((p[x] for x in range(256) if r[x]==3),reverse=True)
    demand13 = base - 2*sum(losses[:14])
    if mode==2:
        assert all(not (z&0x111) for z in pts)
        base -= 11*max(losses, default=0)
    else:
        base -= 2*sum(losses[:11])
    f = walsh([a+b for a,b in zip(p,q)])
    floor = min(f)
    floor13 = floor
    if mode==1:
        H = [x for x,z in enumerate(pts) if not z&15]
        assert len(H)==128
        away = min(f[l] for l in range(256) if any((x&l).bit_count()%2 for x in H))
        floor13 = away
        gap = 4*base - 31*f[0] + 29*away + 2*floor
    else:
        gap = 4*base - 31*(f[0]-floor)
    assert gap==claim and gap>0
    gap13 = 4*demand13 - 30*f[0] + 29*floor13 + floor
    assert gap13 > 0
    return mode,gap,gap13,top,p,subs

def verify(src,path,out=None):
    links,done,counts = {},set(),Counter()
    minima,min13 = {},{}
    for line in Path(path).read_text().splitlines():
        tok = line.split()
        if tok[0] in ('links','motions'):
            W = tuple(map(int,tok[1:4]))
            assert W not in links
            if tok[0]=='links':
                codes = list(map(int,tok[4:]))
            else:
                a = int(tok[4],16)
                assert len(tok)==5 and 0<=a<1<<(25*511)
                codes = [(a>>(25*i))&((1<<25)-1) for i in range(511)]
            assert len(codes)==511 and all(0<=x<1<<25 for x in codes)
            links[W] = codes
            if out:
                print('motions',*W,format(sum(x<<(25*i) for i,x in enumerate(codes)),'x'),file=out)
            continue
        W = tuple(map(int,tok[1:5]))
        assert len(W)==4 and all(0<x<4096 for x in W)
        D = frozenset(span(W))
        assert D not in done
        done.add(D)
        if tok[0]=='block':
            assert W==(1,2,4,8)
            if out:
                print(line,file=out)
            continue
        assert tok[0] in ('price','packed')
        mode,gap,gap13,top,p,subs = price(W,tok[5:],tok[0]=='packed')
        counts[mode,top] += 1
        minima[mode] = min(gap,minima.get(mode,gap))
        min13[mode] = min(gap13,min13.get(mode,gap13))
        if out:
            masks = [format(sum(((n>>i)&1)<<x for x,n in enumerate(p)),'x') for i in range(3)]
            print('packed',*W,mode,gap,top,*masks,*subs,file=out)
    print(len(done),'terminals, maximum price',max(t for m,t in counts))
    for m,g in sorted(minima.items()):
        print(f'Mode {m}, {sum(c for (k,t),c in counts.items() if m==k)} inequalities, minimum gaps {g} at twelve and {min13[m]} at thirteen.')
    if src is None:
        assert not links and len(done)==8399
        return
    parents = {tuple(map(int,line.split()[1:4])) for line in Path(src).read_text().splitlines()
               if line.startswith(('price ','block '))}
    assert len(parents)==380 and parents==set(links)
    reached = set()
    for W,codes in links.items():
        P = span(W)[1:]
        zs = [z for z in range(1,4096) if all(z < z^x for x in P)]
        assert len(zs)==len(codes)==511
        for z,code in zip(zs,codes):
            image = change((*W,z),code)
            assert image in done
            reached.add(image)
    assert done==reached and len(done)==5271
    print('All 380 × 511 extensions covered by explicit invertible substitutions.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('This verifier requires assertions. Run without -O.')
    if len(sys.argv)==1:
        verify('pn9.txt','pn8.txt')
    elif sys.argv[1]=='--all':
        verify(None,sys.argv[2])
    elif len(sys.argv)==3:
        verify(*sys.argv[1:])
    else:
        assert len(sys.argv)==5 and sys.argv[3]=='--pack'
        with open(sys.argv[4],'w') as out:
            verify(sys.argv[1],sys.argv[2],out)
