"""Verify the quadruple, the eleven points and the binary matrices for the rank bound."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

def valuation(x, p):
    assert x
    def count(n):
        m=0
        while n % p == 0:
            n//=p
            m+=1
        return m
    return count(abs(x.numerator))-count(x.denominator)

def bit(x,e,p):
    z=x-e if x!=e else 3*e**2+2*(A+B)*e+A*B
    return valuation(z,p)%2

def inverse(M):
    n=len(M)
    rows=[m+[int(i==j) for j in range(n)] for i,m in enumerate(M)]
    for i in range(n):
        piv=next((j for j in range(i,n) if rows[j][i]),None)
        assert piv is not None, 'Singular binary matrix'
        rows[i],rows[piv]=rows[piv],rows[i]
        for j in range(n):
            if j!=i and rows[j][i]:
                rows[j]=[x^y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows]

if not __debug__:
    raise SystemExit("Run Python without -O to enable the certificate checks.")
t,v=Q(169,646),Q(34,19)
u=(t**2+3)/(2*t)
a=(v**2-1)/(2*v)
b,c,d=((u-a)**2-4)/(4*a),((u+a)**2-4)/(4*a),(u**2-4)/a
assert (a,b,c,d)==(Q(795,1292),Q(353133835,36900812),Q(142384964,9225203),Q(1822641387,36900812))
assert 0<a<b<c<d
sqrts=[Q(573077,218348),Q(176858,54587),Q(1223387,218348),Q(112495962,9225203),Q(803117683,36900812),Q(254880926,9225203)]
assert all(x*y+1==r*r for (x,y),r in zip(combinations((a,b,c,d),2),sqrts))
D=9225203
A,B=D**2*(b-a)*(d-c),D**2*(c-a)*(d-b)
assert (A,B)==(25878727011813940,50223530526801142) and A*B*(A-B)!=0
data=[
    (1779937, -135295350727729432439498366584, 13107479364556785892398633918282953731429368),
    (1109, -54607983218107952275252, 2984650070917653724247102746846320),
    (10, 295874126706095201, 2130176072236812939547691901),
    (29, 48210646461868512820, 552386267423743145360142895720),
    (33, 52867491958896275530, 678885561576033915536384919760),
    (104, 135847234701729927585, 6192955967884122535626105658575),
    (71, 2335013026952438797184, 122065343054872102673476514146464),
    (1751, 14365949155676116006932, 15054584639009421822835561563456936),
    (1607, 71006046948480172160896, 44321021284422969106535279452811552),
    (4868, 461860528106676067427993, 905717258164446289416552264451807923),
    (431, 1766933196763440107635750, 2358108167994867606526863819758636900),
]
primes=[59, 191, 313, 919, 3299, 409, 457, 3637, 31, 349, 373, 1733, 3433]
C_note=[
    [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
    [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1],
    [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
    [1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1],
    [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0],
    [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1],
    [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1],
]
R_note=[
    [0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0],
    [1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1],
    [0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0],
    [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1],
    [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1],
    [0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0],
    [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1],
    [1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1],
]
points=[(Q(x,m**2),Q(y,m**3)) for m,x,y in data]
assert len(set(points))==11 and all(y*y==x*(x+A)*(x+B) for x,y in points)
assert len(primes)==13 and all(p>1 and all(p%i for i in range(2,isqrt(p)+1)) for p in primes)
xs=[x for x,_ in points]+[Q(0),-A]
C=[[bit(x,0 if i<8 else -A,p) for x in xs] for i,p in enumerate(primes)]
assert C==C_note
R=inverse(C)
assert R==R_note
for i,row in enumerate(C):
    e=0 if i<8 else -A
    assert bit(-B,e,primes[i])==row[11]^row[12]
print('The six roots, the induced model, all eleven points and the printed inverse agree.')
print('Rank over F_2: 13. The third nonidentity point of order two also has the expected column.')
