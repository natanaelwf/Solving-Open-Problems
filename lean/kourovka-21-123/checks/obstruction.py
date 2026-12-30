"""Independent check of the obstruction rings (Section 7 of the paper).

For a prime p and m with 2m <= p-1 and 3m >= p+2 the ring is a quotient of a lattice in a rational
space. An element is a list of five sequences x, o, y, e, f. The script tests on random elements that
  * the lattice is closed under the product, the ideal is an ideal, and the pre-Lie identity holds
    modulo the ideal,
  * the range and torsion conditions hold,
  * the two series have values in the lattice,
and it verifies that W(c) = W(x) o y and x w = y w = 0, but c w is not zero. Hence the operation is not
associative. Only exact rational arithmetic is used. Nothing here is used by the Lean proof.
"""
from fractions import Fraction as F
from math import comb, factorial
import random
def vp(q,p):
    q=F(q)
    if q==0: return 10**9
    n,d,v=q.numerator,q.denominator,0
    while n%p==0: n//=p; v+=1
    while d%p==0: d//=p; v-=1
    return v
class Family:
    def __init__(s,p,m):
        assert 2*m<=p-1 and 3*m>=p+2
        s.p,s.m=p,m; s.K=m-1; s.k=m-2; s.i=p-2*m+1; s.N=p+1
    def zero(s): return [[F(0)]*s.N for _ in range(5)]
    def star(s,g,b,lo):
        r=[F(0)]*s.N
        for n in range(s.i+1):
            t=F(0)
            for k in range(lo,s.k+1):
                h=s.k-k
                t+=(-1)**h*comb(n+h,h)*g[n+h+s.K]*b[k]
            r[n]=t
        return r
    def mul(s,a,b):
        ax,ao,ay,ae,af=a; bx,bo,by,be,bf=b; r=s.zero(); l=ax[0]
        S=s.star(ay,bx,0); O=s.star(ay,bo,1)
        for n in range(s.N):
            prev=lambda c: c[n-1] if n else F(0)
            r[0][n]=l*prev(bx); r[2][n]=l*prev(by)
            r[1][n]=(ax[n]*bo[0] if n else 0)+(l*bo[n-1] if n>=2 else 0)
            r[3][n]=l*prev(be)+S[n]
            if n<=s.i:
                r[4][n]=l*prev(bf)+ae[n]*bo[0]+(-1)**s.k*comb(n+s.k+1,s.k+1)*ay[n+s.k+1+s.K]*bo[0]+O[n]
        return s.cut(r)
    def cuts(s): return [s.K,s.K,s.p,s.i+1,s.i+1]
    def cut(s,r):
        for c,L in enumerate(s.cuts()):
            for n in range(L,s.N): r[c][n]=F(0)
        return r
    def low(s,c,n): # lattice
        K=s.K; return [0,0,-(n//K),-(2+n//K),-(2+(n+1)//K)][c]
    def ideal(s,c,n): return [5,5,2-n//s.m,0,0][c]
    def inL(s,a): return all(vp(a[c][n],s.p)>=s.low(c,n) for c,L in enumerate(s.cuts()) for n in range(L))
    def inI(s,a): return all(vp(a[c][n],s.p)>=s.ideal(c,n) for c,L in enumerate(s.cuts()) for n in range(L))
    def rnd(s,f=None):
        f=f or s.low; r=s.zero()
        for c,L in enumerate(s.cuts()):
            for n in range(L):
                if random.random()<.6: r[c][n]=F(random.randrange(-9,10))*F(s.p)**f(c,n)
        return r
    def add(s,*t): return [[sum(u[c][n] for u in t) for n in range(s.N)] for c in range(5)]
    def sc(s,q,a): return [[q*z for z in c] for c in a]
    def pw(s,a,x,j):
        for _ in range(j): x=s.mul(a,x)
        return x
    def W(s,a):
        r=s.zero(); t=a
        for j in range(1,s.p+1):
            r=s.add(r,s.sc(F(1,factorial(j)),t)); t=s.mul(a,t)
            if all(z==0 for c in t for z in c): break
        else: raise AssertionError("lattice word did not terminate")
        return r
    def Vv(s,a,b):
        r=s.zero(); t=s.mul(a,b)
        for j in range(1,s.p+1):
            r=s.add(r,s.sc(F(1,factorial(j)),t)); t=s.mul(a,t)
            if all(z==0 for c in t for z in c): break
        else: raise AssertionError("lattice word did not terminate")
        return r
def check(p,m,T=60):
    A=Family(p,m); neg=lambda a:A.sc(-1,a)
    for _ in range(T):
        a,b,c=A.rnd(),A.rnd(),A.rnd()
        d=A.add(A.mul(A.mul(a,b),c),neg(A.mul(a,A.mul(b,c))),neg(A.mul(A.mul(b,a),c)),A.mul(b,A.mul(a,c)))
        assert A.inI(d),d
        assert A.inL(A.mul(a,b))
        i=A.rnd(A.ideal); assert A.inI(A.mul(a,i)) and A.inI(A.mul(i,a)) and A.inL(i)
        v=A.rnd()
        for _ in range(m-1): v=A.mul(A.rnd(),v)
        assert A.inL(A.sc(F(1,p),v))
        t=A.rnd(lambda c,n:max(A.low(c,n),A.ideal(c,n)-1)); assert A.inI(A.sc(p,t))
        for _ in range(m): t=A.mul(A.rnd(),t)
        assert A.inI(t)
        assert A.inL(A.W(a)) and A.inL(A.Vv(a,b))
    x=A.zero(); x[0][0]=F(1); y=A.zero(); y[2][0]=F(1); w=A.zero(); w[1][0]=F(1)
    g=[]
    for n in range(p): g.append(F(1,factorial(n))-sum(F(1,factorial(j+1))*g[n-j] for j in range(1,n+1)))
    c=A.zero(); c[0][0]=F(1); c[2]=g+[F(0)]*(A.N-p)
    assert A.inL(c)
    Q=A.add(A.W(x),y,A.Vv(x,y))
    assert A.inI(A.add(A.W(c),neg(Q)))
    r=A.mul(c,w); assert A.inL(r) and not A.inI(r)
    assert A.inI(A.mul(x,w)) and A.inI(A.mul(y,w)) and A.inI(A.mul(y,y))
    lg=sum(max(0,A.ideal(c,n)-A.low(c,n)) for c,L in enumerate(A.cuts()) for n in range(L))
    print(f'p={p:2} m={m}: conditions hold, associativity fails, order p^{lg}')
if __name__=='__main__':
    random.seed(1)
    for p in (7,11,13,17,19):
        for m in range(2,p):
            if 2*m<=p-1 and 3*m>=p+2: check(p,m,20 if p<14 else 5)
    print('obstruction rings: ok')
