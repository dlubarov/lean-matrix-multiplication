"""Additional check for every square entry in pn7.txt.
Usage: python3 CheckSquareSeven.py pn7.txt
Standard library only.  The argument for coverage uses CheckPriceSeven.py.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys

if not __debug__: raise RuntimeError("Please run with assertions enabled.")

def forms():
    # Verify the four spectra on p. 181 independently by direct character sums.
    def inv(x):
        a,b,c=x&7,(x>>3)&7,x>>6
        return len({0,a,b,c,a^b,b^c,a^c,a^b^c})==8
    for a,b,r,table in ((1,16,32,[2,0,12,32]),(273,2,32,[2,0,12,32]),
                        (273,1,36,[0,6,12,24]),(273,172,36,[0,0,22,28])):
        omega=[x for x in range(512) if inv(x) and
               (a&x).bit_count()%2==(b&x).bit_count()%2==0]
        assert len(omega)==r
        neg=Counter(sum((-1)**((l&x).bit_count()%2) for x in omega)
                    for l in range(512) if 0<l<min(l^a,l^b,l^a^b))
        assert sum(neg.values())==127
        assert [neg[t] for t in range(-16,0,4)]==table
        assert all(t>=-16 and t%4==0 for t in neg)
        least=sorted(neg.elements())
        assert sum(least[:27])+least[0]>-8*r+42
        print(a,b,r,table)

def rank(x):
    rows = [x&15,(x>>4)&15,x>>8]
    space = {0}
    for row in rows:
        space |= {y^row for y in space}
    return len(space).bit_length()-1

def kernel(W):
    pts = [x for x in range(4096) if all((w&x).bit_count()%2==0 for w in W)]
    assert len(pts)==128
    no = {x:i for i,x in enumerate(pts)}
    assert all(no[x^y] == no[x]^no[y] for x in pts for y in pts)
    return pts

def test(W,v):
    pts = kernel(W)
    assert 0<v<16 and all(((x>>i)&v).bit_count()%2==0 for x in pts for i in (0,4,8))
    rank_at = [rank(x) for x in pts]
    Omega = [i for i,z in enumerate(rank_at) if z==3]
    simple = [i for i,z in enumerate(rank_at) if z==1]
    r=len(Omega)
    triples=[()]
    if r==24:
        triples=[(x,y,x^y) for x,y in combinations(simple,2) if y<x^y and rank_at[x^y]==1]
    for T in triples:
        C=r+4
        def spend(l):
            return 2*sum((l&x).bit_count()%2 for x in Omega)+2*sum((l&x).bit_count()%2 for x in T)
        E=[max(0,spend(l)-C) for l in range(128)]
        lower=36*r-42+(28*len(T) if T else 0)
        upper=28*C+sum(E)+max(E)
        if lower>upper:
            return (r,C,sum(E),max(E),lower-upper),T
    raise AssertionError(W)

def verify(src):
    values=Counter()
    for line in Path(src).read_text().splitlines():
        fields=line.split()
        if fields[0]=='square':
            assert len(fields)==7
            W=tuple(map(int,fields[1:6]))
            data,T=test(W,int(fields[6]))
            if T: print(W,T)
            values[data]+=1
    assert sum(values.values())==17
    print('r C sum max gap cases')
    for row,n in sorted(values.items()):
        print(*row,n)
if __name__=='__main__':
    forms()
    verify(sys.argv[1])
