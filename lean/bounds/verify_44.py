"""Check disjointness of the two finite Pell sequences for each admissible pair and sign."""
from math import isqrt
from collections import Counter
if not __debug__:
    raise SystemExit("Run Python without -O to enable the certificate checks.")
def terms(x,c,sgn,cap):
    i=isqrt(x*c+1)
    assert i*i==x*c+1
    last,cur=sgn, 2*c*(i+sgn*x)+sgn
    for _ in range(cap):
        assert cur>0
        yield cur
        last,cur=cur,(2+4*x*c)*cur-last
count=Counter()
for s in range(265):
    for r in range(s):
        count['pairs']+=1
        if r<2:continue
        A,B=r*r-1,s*s-1
        q=isqrt(A*s*s)
        if q*q<=A*B:continue
        u=isqrt(q*q-A*B)
        a,b,t=A//u,B//u,q//u
        if not (0<u<a<b and u*a==A and u*b==B and a*b+1==t*t):continue
        c=u+a+b+2*u*a*b+2*r*s*t
        cap=264 if c>=2**19 else 380
        count[cap]+=1
        for sign in [-1,1]:
            assert set(terms(u,c,sign,cap)).isdisjoint(terms(a,c,sign,cap))
print('Candidate pairs and surviving cases by index bound:',dict(count))
print('No intersections for either sign.')
