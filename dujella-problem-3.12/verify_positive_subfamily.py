#!/usr/bin/env python3
"""Exact certificates for the positive subfamily classified in Appendix I.

Run with Python 3.8 or later and assertions enabled. Only the standard library
is required. All arithmetic uses integers modulo 11 or 121. The accompanying
proof supplies the analytic degree bound and the Hensel uniqueness argument.
"""

if not __debug__:
    raise RuntimeError("Run this certificate without Python optimization flags.")

from functools import lru_cache

p,M=11,121
models=[(1,319,-321),(-1,47,-623),(-1,12,72)]
for A,B,C in models:
    disc=A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C
    assert disc%p
    count=1+sum((y*y-x**3-A*x*x-B*x-C)%p==0
                for x in range(p) for y in range(p))
    assert count==16 and (p+1-count)%p
def inv(x,mod=M): return pow(x%mod,-1,mod)
def rat(a,b=1): return a*inv(b)%M
def logbar(a):
    assert a%p
    return ((pow(a,p-1,M)-1)//p)*inv(p-1,p)%p

def ell_data(i,x,y):
    A,B,C=models[i]
    x,y=x%M,y%M
    assert (y*y-x**3-A*x*x-B*x-C)%M==0 and y%p
    b2,b4,b6,b8=4*A,2*B,4*C,4*A*C-B*B
    @lru_cache(None)
    def psi(n):
        if n==0: return 0
        if n==1: return 1
        if n==2: return 2*y%M
        if n==3: return (3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8)%M
        if n==4:
            return (2*y*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+
                10*b8*x*x+(b2*b8-b4*b6)*x+b4*b8-b6*b6))%M
        k=n//2
        if n%2: return (psi(k+2)*psi(k)**3-psi(k-1)*psi(k+1)**3)%M
        return (psi(k)*inv(psi(2))*(psi(k+2)*psi(k-1)**2-
                                  psi(k-2)*psi(k+1)**2))%M
    ps=psi(16)
    phi=(x*ps*ps-psi(17)*psi(15))%M
    om=(psi(18)*psi(15)**2-psi(14)*psi(17)**2)*inv(4*y)%M
    assert ps%p==0 and phi%p and om%p
    # Independent projective duplication, starting at (x, y, 1).
    X,Y,Z=x,y,1
    for _ in range(4):
        slope=(3*X*X+2*A*X*Z*Z+B*Z**4)%M
        newZ=2*Y*Z%M
        newX=(slope*slope-A*newZ*newZ-8*X*Y*Y)%M
        newY=(slope*(4*X*Y*Y-newX)-8*Y**4)%M
        X,Y,Z=newX,newY,newZ
        assert (Y*Y-X**3-A*X*X*Z*Z-B*X*Z**4-C*Z**6)%M==0
    assert (phi,om,ps)==(X,Y,Z)
    assert (om*om-phi**3-A*phi*phi*ps**2-B*phi*ps**4-C*ps**6)%M==0
    eta=-phi*inv(om)%M
    z=eta*ps%M
    assert z%p==0
    return (z//p)*inv(16,p)%p, -2*inv(256,p)*logbar(eta)%p

log2,log3=logbar(2),logbar(3)
local_controls=[(-log2-3*log3*inv(2,p))%p,
                -log3%p,(2*log2-log3)%p]
controls=[(37,252),(16,63),(rat(-3,4),rat(63,8))]
control_data=[ell_data(i,*Q) for i,Q in enumerate(controls)]
coefficients=[]
for i,(L,lam) in enumerate(control_data):
    assert L
    coefficients.append((lam+local_controls[i])*inv(L*L,p)%p)
assert control_data == [(9,10),(1,4),(3,8)]
assert coefficients == [1,4,1]
omegaAB=(-log2-log3*inv(2,p))%p
omegaAC=(-3*log2-log3*inv(2,p))%p
assert (log2,log3,omegaAB,omegaAC)==(6,0,5,4)

def f(t): return (49*t**8-304*t**7+1096*t**6-2848*t**5+5016*t**4-5696*t**3+4384*t*t-2432*t+784)%M
def f_inf(t): return (49-304*t+1096*t*t-2848*t**3+5016*t**4-5696*t**5+4384*t**6-2432*t**7+784*t**8)%M
def sqrt_unit(a):
    a%=M
    roots=[b for b in range(1,p) if (b*b-a)%p==0]
    assert len(roots)==2
    b=roots[0]
    h=-((b*b-a)//p)*inv(2*b,p)%p
    out=(b+p*h)%M
    assert (out*out-a)%M==0
    return out

def rho(chart,u,sign=1):
    t=(p*u if chart=='infinity' else chart+p*u)%M
    if chart=='infinity':
        N,D,K=1-2*t+2*t*t,1-2*t*t,-1+4*t-2*t*t
        Z=sign*sqrt_unit(f_inf(t))%M
    else:
        N,D,K=t*t-2*t+2,t*t-2,-t*t+4*t-2
        Z=sign*sqrt_unit(f(t))%M
    assert all(a%p for a in (N,D,K,Z))
    s,k,W=N*inv(D)%M,K*inv(D)%M,Z*inv(D*D)%M
    q,ww=k*inv(s)%M,W*inv(s*s)%M
    images=[((36*s*s+1)%M,36*s*W%M),
            ((9*k*k+7)%M,9*k*W%M),
            ((rat(9,4)*q*q-3)%M,rat(9,8)*q*ww%M)]
    values=[ell_data(i,*Q) for i,Q in enumerate(images)]
    terms=[(coefficients[i]*L*L-lam)%p for i,(L,lam) in enumerate(values)]
    return ((terms[0]-terms[1]-omegaAB)%p,
            (terms[0]-terms[2]+2*logbar(s)-omegaAC)%p)

def interpolate(vals):
    c=vals[0]
    a=(vals[2]-2*vals[1]+vals[0])*inv(2,p)%p
    b=(vals[1]-a-c)%p
    assert all((a*u*u+b*u+c)%p==val for u,val in enumerate(vals))
    return [a,b,c]

print('log2/11, log3/11:',log2,log3)
print('Controls (L/11,lambda/11):',control_data)
print('11*alpha modulo 11:',coefficients)
print('OmegaAB/11, OmegaAC/11:',omegaAB,omegaAC)
expected_coefficients = {
    0:([8,7,0],[6,9,0]), 1:([10,8,0],[2,4,0]),
    2:([8,7,0],[6,9,0]), 3:([8,5,8],[3,2,8]),
    4:([2,3,8],[9,10,8]), 5:([1,2,5],[1,5,1]),
    6:([7,5,6],[4,1,2]), 7:([5,3,5],[5,4,6]),
    8:([8,1,10],[3,6,7]), 9:([3,9,8],[3,2,7]),
    10:([1,7,8],[1,10,6]), 'infinity':([10,3,0],[2,7,0]),
}
out=[]
for chart in list(range(p))+['infinity']:
    vals=[rho(chart,u) for u in range(p)]
    assert vals==[rho(chart,u,-1) for u in range(p)]
    polyAB=interpolate([v[0] for v in vals])
    polyAC=interpolate([v[1] for v in vals])
    assert (polyAB,polyAC)==expected_coefficients[chart]
    common=[u for u,val in enumerate(vals) if val==(0,0)]
    expected=[0] if chart in [0,1,2,'infinity'] else []
    assert common==expected
    if common: assert polyAB[1]%p
    row={'chart':chart,'AB':polyAB,'AC':polyAC,'common_roots':common}
    out.append(row)
    print(row)
print('PASS: twelve quadratic pairs, four simple common roots, both sheets, and both coordinate algorithms.')
