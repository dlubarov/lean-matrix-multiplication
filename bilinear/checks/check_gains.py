"""Reproduce the finite gain tests for the derivation of the block bounds."""

# The entries in table are the lower bounds on d_3,...,d_6
# available at the beginning of the corresponding calculation.

def cost(a):
    return max(0,2*a) if a<=3 else 7 if a==4 else a+4

def gains(d,n,h,k,b,slack,first,table):
    assert slack == n-(4*h+2*(d-h)+2)-k-(b-4*h)
    def visit(V,R):
        step=len(V)
        q=sum(V)
        r=R[-1]
        if step==k:
            if V[-5]>=4 and sum(V[-5:])<10:return
            if V[-5]>=5 and sum(V[-5:])<13:return
            if d!=8:
                a=d-h-(n-b-r)
                if a>0 and q < [0,min(table[0],21),table[1],table[3]][a]:return
            if (d,n,h,k)==(5,27,4,7) and V[:2]==[1,1]:return
            if (d,n,h,k)==(5,27,4,6):
                if q-V[-1]==8 and R[-2]>=7:return
                if q==11 and r>=9:return
                if q<=16 and r>=10:return
            if (d,n,h)==(6,29,3) and q==29 and V[-1]==14 and R[-2]>=10:return
            yield tuple(V)
            return
        for v in range(first if not step else (V[-1]+1)//2,n-q-(k-step)+2):
            charge=v.bit_length()
            if d==7 and n==29 and v>=6:charge=max(charge,4)
            if d==7 and n==30:
                if v>=7:charge=max(charge,4)
                if v>=13:charge=max(charge,5)
            if d==8:
                if not step:charge=max(charge,3)
                if v>=7:charge=max(charge,4)
                if v>=9:charge=max(charge,5)
            w=r+charge
            if step and (V[-1],v)==(6,3):w=max(w,R[-2]+6)
            if step and (V[-1],v)==(14,7):w=max(w,R[-2]+8)
            if 2*w>q+v+step+1+slack or w>n-b:continue
            if d==8 and q+v+k-step-1+cost(16+w-q-v)>n:continue
            yield from visit(V+[v],R+[w])
    return list(visit([],[0]))

rows=[
(5,25,4,5,16,0,7,(13,24,25,27)),
(6,27,4,5,16,0,9,(13,24,26,27)),
(7,29,4,5,16,0,11,(13,24,26,28)),
(8,32,4,6,16,0,1,(13,24,26,28)),
(5,26,4,5,16,1,4,(16,24,26,28)),
(5,26,3,5,15,0,4,(16,24,26,28)),
(6,28,4,6,16,0,2,(18,24,26,28)),
(7,30,4,6,16,0,6,(18,24,26,29)),
(5,27,4,7,16,0,1,(20,25,27,29)),
(5,27,3,6,15,0,3,(20,25,27,29)),
(5,27,4,6,16,1,3,(20,25,27,29)),
(6,29,4,6,16,1,7,(20,25,28,29)),
(6,29,4,7,16,0,2,(20,25,28,29)),
(6,29,3,6,15,0,7,(20,25,28,29)),
]
for row in rows:
    S=gains(*row)
    expected = [(5,3,3,3,3,15), (6,5,3,2,1,15), (16,8,4,2,1,1)] if row[0]==8 else []
    if S != expected:
        raise AssertionError((row,S,expected))
    print(*row[:7],len(S),S)
print("All fourteen block calculations agree.")
