"""Check the seven-space reduction for weight fourteen and at least fifteen.
The geometric arguments for three terminal families are external assumptions.
Python 3.10+, standard library.
Usage:
    python3 CheckPriceSeven.py pn8.txt pn7.txt
    python3 CheckPriceSeven.py pn8.txt small7.txt --pack pn7.txt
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
    assert len(pts)==128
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
    claim15, claim14, top = map(int,args[:3])
    pts = kernel(W)
    r = list(map(rank,pts))
    p, q = [0]*128, [0]*128
    base = 0
    fields = args[3:]
    if packed:
        masks = [int(x,16) for x in fields[:4]]
        assert len(masks)==4 and all(0<=m<2**128 for m in masks)
        p = [sum(((m>>x)&1)<<i for i,m in enumerate(masks)) for x in range(128)]
        fields = fields[4:]
    subs = []
    maximum = 0
    for field in fields:
        tag,s = field.split('=')
        n = int(s)
        assert n>0
        if tag[0]=='p':
            x = int(tag[1:])
            assert not packed and 0<x<128 and p[x]==0
            p[x] = n
            continue
        assert tag[0]=='s' and tag[-1]==','
        S = set(map(int,tag[1:-1].split(',')))
        base += {3:23,7:56,15:120}[len(S)]*n
        assert all(0<x<128 and r[x]==1 for x in S)
        assert all(x==y or x^y in S for x in S for y in S)
        for x in S:
            q[x] += n
        maximum = max(maximum,n)
        subs.append(field)
    assert p[0]==0 and max(maximum,max(p))==top<=15
    base += sum((0,7,6,9)[k]*w for k,w in zip(r,p))
    losses = sorted((p[x] for x in range(128) if r[x]>=2),reverse=True)
    losses += [0]*20
    base14 = base - 2*sum(losses[:12]) - losses[12]
    base15 = base + sum(w for k,w in zip(r,p) if k==1) - 2*sum(losses[:20]) - losses[0]
    f = walsh([a+b for a,b in zip(p,q)])
    diff = f[0]-min(f)
    gap14, gap15 = 4*base14-29*diff, 4*base15-28*diff
    assert gap14==claim14 and gap15==claim15 and min(gap14,gap15)>0
    return gap14,gap15,top,p,subs

def cut(x,u):
    return ((x&15 if u&1 else 0) ^ (x>>4&15 if u&2 else 0) ^ (x>>8 if u&4 else 0))

def kills(x,v):
    return all((cut(x,i)&v).bit_count()%2==0 for i in (1,2,4))

def geometric(kind,W,arg):
    pts = kernel(W)
    if kind=='square':
        assert 0<arg<16 and all(kills(x,arg) for x in pts)
        return
    assert 0<arg<8
    H = [x for x in pts if cut(x,arg)==0]
    if kind=='block':
        assert len(H)==128
        return
    assert kind=='six' and len(H)==64
    assert sum(rank(x)==3 for x in pts)>=40
    assert all(any(not kills(x,v) for x in H) for v in range(1,16))

def verify(src,path,out=None):
    links,done,counts = {},set(),Counter()
    gaps14,gaps15,tops = [],[],[]
    for line in Path(path).read_text().splitlines():
        tok = line.split()
        if tok[0] in ('links','motions'):
            W = tuple(map(int,tok[1:5]))
            assert W not in links
            if tok[0]=='links':
                codes = list(map(int,tok[5:]))
            else:
                a = int(tok[5],16)
                assert len(tok)==6 and 0<=a<1<<(25*255)
                codes = [(a>>(25*i))&((1<<25)-1) for i in range(255)]
            assert len(codes)==255 and all(0<=x<1<<25 for x in codes)
            links[W] = codes
            if out:
                print('motions',*W,format(sum(x<<(25*i) for i,x in enumerate(codes)),'x'),file=out)
            continue
        W = tuple(map(int,tok[1:6]))
        assert len(W)==5 and all(0<x<4096 for x in W)
        D = frozenset(span(W))
        assert D not in done
        done.add(D)
        if tok[0] not in ('price','packed'):
            geometric(tok[0],W,int(tok[6]))
            counts[tok[0]] += 1
            if out:
                print(line,file=out)
            continue
        gap14,gap15,top,p,subs = price(W,tok[6:],tok[0]=='packed')
        counts['price'] += 1
        gaps14.append(gap14)
        gaps15.append(gap15)
        tops.append(top)
        if out:
            masks = [format(sum(((n>>i)&1)<<x for x,n in enumerate(p)),'x') for i in range(4)]
            print('packed',*W,gap15,gap14,top,*masks,*subs,file=out)
    print(len(done),'terminals',dict(counts))
    print('Minimum gaps at 14 and higher',min(gaps14),min(gaps15),'maximum price',max(tops))
    parents = {tuple(map(int,line.split()[1:5])) for line in Path(src).read_text().splitlines()
               if line.startswith(('packed ','price ','block '))}
    assert len(parents)==5271
    relevant = {W for W in parents if sum(rank(x)==1 for x in span(W))>=3}
    assert len(relevant)==249 and relevant==set(links)
    reached = set()
    ranks = list(map(rank,range(4096)))
    trials = 0
    for W,codes in links.items():
        P = span(W)
        zs = [z for z in range(1,4096) if all(z <= z^x for x in P)]
        assert len(zs)==len(codes)==255
        for z,code in zip(zs,codes):
            r = [ranks[x] for x in P]+[ranks[x^z] for x in P]
            if 87-27*r.count(1)+7*r.count(2)>50:
                assert code==0
                continue
            image = change((*W,z),code)
            assert image in done
            reached.add(image)
            trials += 1
    assert done==reached and len(done)==734 and trials==22007
    print('Verified all 249 × 255 extensions, including',trials,'explicit substitutions.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('This verifier requires assertions. Run without -O.')
    if len(sys.argv)==1:
        verify('pn8.txt','pn7.txt')
    elif len(sys.argv)==3:
        verify(*sys.argv[1:])
    else:
        assert len(sys.argv)==5 and sys.argv[3]=='--pack'
        with open(sys.argv[4],'w') as out:
            verify(sys.argv[1],sys.argv[2],out)
