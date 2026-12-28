"""Cross-check three vectors with the signed-simplex formula from the paper."""
from math import comb, lcm
from fractions import Fraction as Q
from functools import lru_cache

def coeff(b):
    n=len(b)
    L=lcm(*range(1,n+1))
    H=[0]
    for i in range(1,n+1):
        H.append(H[-1]+L//i)
    y=[0,b[0]-1]+[sum((-1)**(s-j)*comb(s-2,j-2)*b[j-1] for j in range(2,s+1)) for s in range(2,n+1)]
    @lru_cache(None)
    def total(s,r):
        z=0
        for u in range(max(r,s),min(n,r+s)+1):
            k=sum(L//i * H[min(r,u-i)] for i in range(1,s+1))
            z+=comb(n,u)*comb(u,r)*comb(r,r+s-u)*k
        return z
    e1=Q(sum(comb(n,s)*y[s]*H[s] for s in range(1,n+1)),L)
    e2=Q(sum((2 if r<s else 1)*y[s]*y[r]*total(s,r) for s in range(1,n+1) for r in range(1,s+1)),2*L*L)
    return e2,e2-(n-1)*e1+comb(n,2)
if not __debug__:
    raise SystemExit("Run Python without -O to enable the certificate checks.")
for h in (1,2,3,286,287,317,318,321):
    m=h-1
    e,mu=coeff([1]*5+[h]+[1]*3+[h]+[1]*4)
    assert e==Q(34873839000+11601547230*m-36952721*m*m,3880800)
    assert mu==Q(28340512200+10459123570*m-36952721*m*m,3880800)
    assert (mu<0)==(h>=287) and (e<0)==(h>=318)
    print('n=14',h,e,mu)
e,mu=coeff([1,2]*9+[1])
assert (e,mu)==(Q(-24279546136871,482431950),Q(-523920240444089,9166207050))
print('n=19',e,mu)
e,mu=coeff([1,2]*32)
assert e.denominator==mu.denominator==6412392523020340906235606732442755625
assert e.numerator==-193646201997247551631094418128271824711443829132361876404898934
assert mu.numerator==-193646201997247551632920685189022495196874747990425072873781134
print('n=64',e,mu)
