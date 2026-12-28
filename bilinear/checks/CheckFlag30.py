"""Independent arithmetic for the flag in Sections 119 and 121.
No values produced here are imported by Lean.
"""
from collections import Counter
def flags(n,h,lost,budget,first_min):
    forms = 16-lost
    slack = n-(28 if h==4 else 30-lost)
    def step(u=(),price=(0,)):
        j,q,r = len(u),sum(u),price[-1]
        if j >= (2 if n==30 else 0):
            if r+forms > n or 2*r > q+j+slack:
                return
        if j==6:
            bound = (15 if u[0]>=6 else 14) if n==30 else 0
            if u[1]>=4:
                bound = max(bound, u[0]+(13 if u[1]>=5 else 10))
            if q<bound:
                return
            delta = n-forms-r
            if delta<len(budget) and n-q>budget[delta]:
                return
            yield u,price
            return
        low = first_min if j==0 else (u[-1]+1)//2
        for v in range(low,n-q+1):
            payment = r + v.bit_length()
            if j:
                pair = (u[-1],v)
                minimum = {(6,3):6,(14,7):8}.get(pair,0)
                if n==30 and j==1:
                    minimum = {(5,3):6,(12,7):8,(13,7):8,(14,8):9}.get(pair,minimum)
                payment = max(payment,price[-2]+minimum)
            yield from step(u+(v,),price+(payment,))
    return list(step())

cases = [(29,4,0,[8,10,13],8), (29,3,1,[0,5,8,13],8),
         (30,4,0,[3,7,11],5), (30,3,0,[1,6,9],5), (30,3,1,[0,2,6,11],5)]
for args in cases:
    n,h,l,_,_ = args
    survivors = flags(*args)
    counts = Counter()
    for u,price in survivors:
        m,v,p,q = u[0],u[-1],price[-2],sum(u)
        assert v>=12 and p>=10
        assert p!=10 or q<=v+15
        assert (p,v,q)!=(10,15,30) or m>=7
        counts[price[-1]]+=1
    if n==29:
        assert not survivors
    print(n,h,l,len(survivors),dict(sorted(counts.items())))
