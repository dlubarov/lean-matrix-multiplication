"""Exact arithmetic for the minimum-weight argument in Binary43_book.pdf."""
from math import comb as C
from functools import lru_cache
@lru_cache(None)
def K(n,i,j):
    return sum((-1)**a*C(i,a)*C(n-i,j-a) for a in range(j+1))
@lru_cache(None)
def F(n,r,i):
    a,b,c,d= [K(n,i,j) for j in range(1,5)]
    g=[735,63,-17,7][r]
    return (2309+18*g)*a+513*b+140*c+12*d+(-1)**i*((69+18*g)*a+87+107*g)

from collections import Counter

def rank(x):
    space = {0}
    for shift in (0, 4, 8):
        row = (x >> shift) & 15
        space |= {a ^ row for a in space}
    return len(space).bit_length()-1

def transform(v):
    w = v.copy()
    for j in range(12):
        b = 1 << j
        for i in range(len(w)):
            if i & b:
                x,y = w[i-b],w[i]
                w[i-b],w[i] = x+y,x-y
    return w

def check_fourteens():
    for z in range(10):
        p = 14-z if z <= 4 else 11 if z == 5 else 2*(14-z)
        assert 4*(38-z) < 14*p and 4*(36-z) < 13*p

def estimate(v,bounds,size):
    assert len(v) == len(bounds)+1
    assert sorted(v, reverse=True) == v
    return v[-1]*size+sum((a-b)*m for a,b,m in zip(v,v[1:],bounds))

def full(n,expected):
    ranks = [rank(x) for x in range(4096)]
    assert Counter(ranks) == {0:1,1:105,2:1470,3:2520}
    signed = transform([int(r == 2) for r in ranks])
    assert signed == [2*[735,63,-17,7][r] for r in ranks]
    A = lambda w:F(n,1,w)
    line = max((A(a)+7*(A(i)+A(j)),a,i,j)
               for a in range(42-n,n+1)
               for i in range(a,n+1)
               for j in range(max(i,44-a-i),min(n,i+a)+1)
               if (a+i+j)%2 == 0)
    two = [max(F(n,2,w) for w in v)
           for v in [[8],[9,10],[11,12],[14],range(16,n+1)]]
    three = [max(F(n,3,w) for w in v)
             for v in [[13,14],[15],[16],range(17,n+1)]]
    bound = (F(n,0,0) + 7*line[0] + estimate(two,[0,7,14,105],1470)
             + estimate(three,[15,56,86],2520))
    print("Length",n,"ruling",line,"rank two",two,"rank three",three,
          "zero",F(n,0,0),"total",bound)
    for values in (two,three+[F(n,0,0)]):
        assert "&".join(map(str,[n]+values)) in SOURCE
    assert str(bound) in SOURCE.replace(r"\,","")
    assert bound == expected < 0

def earnings(c,i):
    short = i<=10
    half,quarter = (23-i)//2,(25-i)//4
    t = (i-4*(half-4)*short) if c=="1" else 0
    f = (i-8*(half+quarter-6)*short) if c=="1'" else 0
    return [t,f,-int(short and c=="1")] + [
        -int(c.startswith(str(r)) and i<=u) for r,ds in
        [(2,[8,10,12,14]),(3,[14,15,16])] for u in ds]

def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))

def hyperplane(q):
    # Read P,Q,D,Z, the multipliers and the final comparison from the manuscript.
    start = r"\text{class}&n&P" if q==1 else r"\text{class}&n_2"
    raw = SOURCE.split(start,1)[1].split(r"\end{array}",1)[0]
    T = {}
    for row in raw.splitlines()[1:]:
        name,*vals = row.strip().rstrip("\\").split("&")
        T[name] = [int(x) for x in vals]
    assert len(T)==(7 if q==1 else 4)
    prefix = "q=1&" if q==1 else "q=2,3&"
    prices = [int(i) for line in SOURCE.splitlines() if line.strip().startswith(prefix)
              for i in line.strip().split("\\")[0].split("&")[1:]]
    assert len(prices)==10 and min(prices)>=0
    beta,gamma,delta = (230,50,1) if q==1 else (51,11,0)
    bounds = [[416,848,728][q-1],672*(q==1),-4 if q==1 else -7,-1,-8,-22,-108,-15,-56,-89]

    def layer(x):
        if sum((x >> (5*i))&1 for i in range(q))%2:
            return None
        r=rank(x)
        flag = q==1 and ((r in (1,2) and (x&15)==0) or (r==3 and (x&273)==0))
        return str(r)+("'" if flag else "")

    labels=[layer(x) for x in range(4096)]
    counts=[labels.count(k) for k in T]
    minima=[min(transform([T[k][j] if k else 0 for k in labels])) for j in (-4,-3,-2)]
    assert counts==[v[int(q==3)] for v in T.values()]
    assert minima==[0,0,int(q==1)]
    eq=[]
    for k,v in T.items():
        P,Q,D,Z=v[-4:]
        def slack(i):
            a,b,c,d=(K(36,i,j) for j in range(1,5))
            score=P*a+beta*b+gamma*c+(-1)**i*(Q*a+D+delta*d)
            return Z-score-dot(prices,earnings(k,i))
        r=int(k[0])
        possible=[0] if not r else [i for i in range([0,6,8,14][r],37)
                                   if r!=2 or i not in (13,15)]
        diff,arg=min((slack(i),i) for i in possible)
        assert diff==0
        eq.append(arg)
    assert eq==([0,11,12,9,23,17,17] if q==1 else [0,6,8,14])
    pair=dot(prices,bounds),dot(counts,[z[-1] for z in T.values()])
    print("Equation rank",q,"counts",counts,"minima",minima,"first equality",eq,"totals",pair)
    assert f"{q}&{pair[0]}&{pair[1]}" in SOURCE and pair[0]>pair[1]

if __name__ == "__main__":
    from pathlib import Path
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    SOURCE=(Path(__file__).resolve().parents[1]/"docs"/"Binary43_book.tex").read_text().rsplit(
        "{No nonzero word has weight below eight}",1)[1].split(r"\sct{",1)[0]
    check_fourteens()
    full(38,-612484)
    full(37,-3074610)
    for q in (1,2,3):
        hyperplane(q)
