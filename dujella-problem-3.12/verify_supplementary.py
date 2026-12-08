#!/usr/bin/env python3
"""Exact-arithmetic certificates for the supplementary results in Appendices B-I.

Run with Python 3.8 or later and assertions enabled:
    python verify_supplementary.py

The calculations cover the seed, the first two sextuples, the reconstruction,
the independent points, all eight subtriple polynomials, the local descent
obstructions, finite-field point counts, and the genus-three discriminant.
The infinite and global statements are established by the accompanying proofs.
"""

if not __debug__:
    raise RuntimeError("Run this certificate without Python's -O option.")

from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt

a = F(-526592, 119025)
b = F(-12167, 17424)
c = F(839673, 6400900)
base = (a, b, c)
r, s, t = -F(91, 45), F(8567, 13225), -F(4613, 4840)
q = a*b*c
sigma = r*s*t
alpha = a*b + a*c + b*c
beta = q*(a+b+c)
gamma = q*q
P = (F(0), q)
S = (F(1), sigma)

def square_root(z):
    z = F(z)
    assert z >= 0
    n, d = isqrt(z.numerator), isqrt(z.denominator)
    assert n*n == z.numerator and d*d == z.denominator
    return F(n, d)

def valuation2(z):
    z = F(z)
    assert z
    n, d = abs(z.numerator), z.denominator
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    while d % 2 == 0:
        d //= 2
        v -= 1
    return v

def on_curve(Q):
    if Q is None:
        return True
    x, y = Q
    return y*y == (x+a*b)*(x+a*c)*(x+b*c)

def add(Q, R):
    if Q is None:
        return R
    if R is None:
        return Q
    x, y = Q
    z, w = R
    if x == z and y == -w:
        return None
    if x == z:
        m = (3*x*x + 2*alpha*x + beta)/(2*y)
    else:
        m = (w-y)/(z-x)
    u = m*m-alpha-x-z
    result = (u, -y+m*(x-u))
    assert on_curve(result)
    return result

def multiply(n, Q):
    if n < 0:
        return multiply(-n, None if Q is None else (Q[0], -Q[1]))
    result = None
    while n:
        if n % 2:
            result = add(result, Q)
        Q = add(Q, Q)
        n //= 2
    return result

assert len(set(base)) == 3 and all(base)
assert [isqrt(z.denominator) for z in base] == [345, 132, 2530]
assert all(isqrt(z.denominator)**2 == z.denominator for z in base)
assert (a*b+1, a*c+1, b*c+1) == (r*r, s*s, t*t)
assert r*s+r*t+s*t == 0
assert q == F(2114732, 5218125)
assert sigma == F(3596280961, 2880405000)
assert gcd(abs(a.numerator), abs(b.numerator)) == 1
assert on_curve(P) and on_curve(S)
assert add(S, S) == (S[0], -S[1])
assert multiply(3, S) is None
assert [valuation2(z) for z in base] == [8, -4, -2]
assert [valuation2(z) for z in (alpha, beta, gamma)] == [-6, -2, 4]
R = multiply(2, P)
assert R[0] == F(18579217, 4875264)
assert R[1] == F(511463739824705491, 56170939207680000)
assert valuation2(64*R[0]) == -4

p = 37
for z in base:
    value = z*z+1
    residue = value.numerator * pow(value.denominator, -1, p) % p
    assert pow(residue, (p-1)//2, p) == p-1

examples = []
T = P
for n in range(1, 3):
    x, y = T
    u, v = R
    slope = (y-v)/(x-u)
    scalar_x = slope*slope-alpha-x-u
    scalar_y = -y+slope*(x-scalar_x)
    T = add(T, R)
    assert T == (scalar_x, scalar_y)
    assert T == multiply(2*n+1, P)
    points = (add(T, (S[0], -S[1])), T, add(T, S))
    values = base + tuple(Q[0]/q for Q in points)
    x, y = T
    scalar_tail = (
        ((y+sigma)/(x-1))**2-alpha-x-1,
        x,
        ((y-sigma)/(x-1))**2-alpha-x-1,
    )
    assert values[3:] == tuple(z/q for z in scalar_tail)
    if n == 1:
        assert values[3:] == (
            F(68843771087980887666697775625, 678652170127684**2),
            -F(65467358697562302848, 5109284675**2),
            -F(1128966372666982221151968629375, 446810666642916**2),
        )
    assert len(set(values)) == 6 and all(values)
    assert all(isqrt(z.denominator)**2 == z.denominator for z in values)
    roots = [square_root(u*v+1) for u, v in combinations(values, 2)]
    assert len(roots) == 15
    examples.append(set(values))
    print('n =', n)
    for z in values:
        print(str(z), 'denominator =', isqrt(z.denominator), '^2')

assert examples[0] & examples[1] == set(base)

# Real components and the explicit reconstruction of the seed.
e = (-a*b, -b*c, -a*c)
assert e[0] < 0 < e[1] < e[2] < 1
assert all(-1/c < z < -1/a for z in base)
regular_values = {add(P, S)[0]/q, add(P, (S[0], -S[1]))[0]/q}
assert regular_values == {-F(601007, 90000), -F(1724375, 1024144)}

rho = F(91, 45)
A0 = rho*rho-1
C0 = 2*rho*(2*rho+1)*A0
X0, Y0 = F(-50245455), F(53094806895)
assert Y0*Y0 == (X0+63905040)*(X0+258460384)*(X0+51236640)
xf, yf = X0/45**4, Y0/45**6
v0, z0 = rho+C0/xf, yf*C0/(xf*xf)
assert (v0, z0) == (-F(18515, 5931), F(35409072608, 13191285375))
B0, D0 = rho*rho-v0*v0, rho*rho-(v0+1)**2
assert z0*z0 == A0*B0*D0
k0, u0, w0, N0 = 59969, 29655, 62920, 70003736546016
assert N0*N0 == (k0*k0-u0*u0)*(k0*k0-w0*w0)*(k0*k0-(u0+w0)**2)
assert (
    A0*B0*(v0+1)/(v0*z0),
    A0*D0*v0/((v0+1)*z0),
    B0*D0/(v0*(v0+1)*z0),
) == base

# Additional rational points and the square-class matrix of Appendix F.
Q_ind = (
    F(118865200282078346, 32641344907359375),
    F(183417375632265107244875426099, 21446028851064993812742187500),
)
R_ind = (
    F(715180227553163929644967691043467, 23633060176849575897290495762200),
    F(18439312517605918921530161833972766019764695646709637,
      106698047422292017026199611590808653406252734232000),
)
assert on_curve(Q_ind) and on_curve(R_ind)

def valuation(z, p):
    z = F(z)
    assert z
    num, den, value = abs(z.numerator), z.denominator, 0
    while num % p == 0:
        num //= p
        value += 1
    while den % p == 0:
        den //= p
        value -= 1
    return value

def kummer(U):
    if U is None:
        return (F(1), F(1), F(1))
    x, y = U
    result = [x-r for r in e]
    for i in range(3):
        if not result[i]:
            result[i] = (e[i]-e[(i+1)%3])*(e[i]-e[(i+2)%3])
    return result

classes = [kummer(U) for U in ((e[0], F(0)), (e[1], F(0)), P, Q_ind, R_ind)]
matrix = [[int(k[1] < 0) for k in classes]]
for prime, coordinate in ((2, 0), (3, 1), (7, 0), (13, 0)):
    matrix.append([valuation(k[coordinate], prime) % 2 for k in classes])
assert matrix == [
    [1, 1, 1, 0, 0], [0, 0, 0, 1, 1], [0, 0, 1, 1, 0],
    [1, 1, 0, 1, 1], [1, 0, 0, 0, 0],
]
row_sets = ((4,), (1, 3, 4), (0, 1, 3), (0, 1, 2, 3), (0, 2, 3))
for index, rows in enumerate(row_sets):
    assert [sum(matrix[row][j] for row in rows) % 2 for j in range(5)] == [int(j == index) for j in range(5)]

def family(m, n=0, ell=0):
    assert m >= 0 and (m, n, ell) != (0, 0, 0)
    T = add(multiply(2*m+1, P), add(multiply(2*n, Q_ind), multiply(2*ell, R_ind)))
    return base + tuple(U[0]/q for U in (add(T, (S[0], -S[1])), T, add(T, S)))

compact = family(0, 1, 0)
assert len(set(compact)) == 6 and all(compact)
assert all(isqrt(z.denominator)**2 == z.denominator for z in compact)
assert all(square_root(u*v+1) >= 0 for u, v in combinations(compact, 2))
assert set(compact) & examples[0] == set(base)
assert set(compact[3:]) == {
    -F(3642614276356714521708996195817234991375, 22076885067273555378**2),
    -F(3834300816282485833426463792972262076287, 64155388478351926480**2),
    -F(2901977208058941422014994796666003584192375, 3085856622816817252138**2),
}

def certify_subtriples():
    kappa = 3+4*alpha+2*beta
    eta = -2*beta-4*gamma
    # Polynomial coefficients are stored in ascending order.
    def clean(p):
        p = list(map(F,p))
        while len(p)>1 and p[-1]==0:
            p.pop()
        return p
    
    def plus(*terms):
        result = [F(0)]*max(map(len,terms))
        for term in terms:
            for i,value in enumerate(term):
                result[i] += value
        return clean(result)
    
    def times(p,r):
        result = [F(0)]*(len(p)+len(r)-1)
        for i,u in enumerate(p):
            for j,v in enumerate(r):
                result[i+j] += u*v
        return clean(result)
    
    def scale(k,p):
        return clean([k*x for x in p])
    
    def power(p,n):
        result = [F(1)]
        for _ in range(n):
            result = times(result,p)
        return result
    
    def divide_linear(p,root):
        p = clean(p)
        result = [F(0)]*(len(p)-1)
        result[-1] = p[-1]
        for i in range(len(result)-2,-1,-1):
            result[i] = p[i+1]+root*result[i+1]
        assert p[0]+root*result[0] == 0
        assert times([-root,F(1)],result) == p
        return result
    
    def phi(S,T,P):
        P2 = times(P,P)
        return plus([3],scale(4,T),scale(6,times(P,S)),scale(12,P2),
                    scale(4,times(T,P2)),scale(-1,times(P2,times(S,S))))
    
    def no_roots(label,poly,prime):
        poly = clean(poly)
        monic = [v/poly[-1] for v in reversed(poly)]
        assert all(v.denominator % prime for v in monic)
        reduced = [v.numerator*pow(v.denominator,-1,prime)%prime for v in monic]
        values = []
        for z in range(prime):
            value = 0
            for coefficient in reduced:
                value = (value*z+coefficient)%prime
            values.append(value)
        assert 0 not in values
        return {'label':label,'degree':len(poly)-1,'prime':prime,
                'monic_reduction':reduced,'values':values,
                'monic_coefficients':list(map(str,monic))}
    
    records=[]
    base=(a,b,c)
    for (i,j),prime in zip(combinations(range(3),2),(19,19,17)):
        u,v=base[i],base[j]
        polynomial=phi([u+v,1],[u*v,u+v],[0,u*v])
        quotient=divide_linear(polynomial,base[3-i-j])
        assert len(quotient)==4
        records.append(no_roots('Q_'+str(i)+str(j),quotient,prime))
    
    d=[F(1),F(-2),F(1)]
    L=[-eta,kappa-1,F(2)]
    M=[kappa-2*eta,eta,F(1)]
    for index,(u,prime) in enumerate(zip(base,(41,31,31))):
        S=plus(scale(u*q,d),L)
        T=plus(scale(u*q,L),M)
        P=scale(u,M)
        P2=times(P,P)
        H=plus(scale(3*q**6,power(d,4)),
               scale(4*q**4,times(power(d,3),T)),
               scale(6*q**3,times(power(d,2),times(P,S))),
               scale(12*q*q,times(power(d,2),P2)),
               scale(4,times(d,times(T,P2))),
               scale(-1,times(P2,times(S,S))))
        assert len(H)==9
        records.append(no_roots('H_'+str(index),H,prime))
    
    Ustar=2*beta+3*gamma
    all_new=scale(q**8,phi([0,1/q],[kappa/q**2,2/q**2],
                           [eta/q**3,1/q**3]))
    G=divide_linear(all_new,Ustar)
    assert len(G)==4
    records.append(no_roots('G',G,19))
    J=[-(Ustar+eta),2*Ustar+kappa,-Ustar,F(1)]
    records.append(no_roots('J',J,41))
    
    assert Ustar == F(-13350337630012289,3757578335156250)
    assert len(records)==8
    return records

subtriple_records = certify_subtriples()
assert [row['monic_reduction'] for row in subtriple_records] == [
    [1,12,2,8], [1,8,17,7], [1,8,15,4],
    [1,25,4,35,8,10,32,3,31], [1,3,17,30,18,14,19,29,9],
    [1,7,19,15,22,0,30,17,22], [1,9,10,13], [1,12,22,31],
]


def auxiliary_local_certificates():
    # Each congruence rules out a whole square class in a 2-isogeny descent.
    cases = [(16,0,-8,-1), (8,-1,-20,2), (81,2,81,3),
             (16,10,45,3), (3,-20,-80,-1),
             (16,-20,-80,2), (16,-20,-80,-2),
             (16,4,324,2), (3,-8,-1280,-1),
             (25,20,180,2), (16,20,180,3), (16,20,180,6),
             (25,-40,-320,2), (16,-10,45,3), (16,20,-80,2)]
    for modulus, A, B, d in cases:
        residues = {z*z % modulus for z in range(modulus)}
        for u in range(modulus):
            for v in range(modulus):
                if gcd(gcd(u,v),modulus) != 1:
                    continue
                value = d*u**4 + A*u*u*v*v + (B//d)*v**4
                assert value % modulus not in residues
    for A,B,p,expected in [(0,-8,3,4),(0,-8,5,2),
                           (-1,-20,7,8),(-1,-20,11,8),
                           (10,45,11,8),(10,45,13,14),
                           (4,324,11,16),(20,180,11,16),
                           (-10,45,11,16),(-10,45,13,14)]:
        count = 1 + sum((y*y-x*(x*x+A*x+B)) % p == 0
                        for x in range(p) for y in range(p))
        assert count == expected

    # Discriminant of the degree-eight polynomial in the positive target.
    coefficients = [49,-304,1096,-2848,5016,-5696,4384,-2432,784]
    degree = len(coefficients)-1
    derivative = [(degree-i)*coefficients[i] for i in range(degree)]
    m,n = degree,degree-1
    matrix = [([0]*i+coefficients+[0]*(n-1-i)) for i in range(n)]
    matrix += [([0]*i+derivative+[0]*(m-1-i)) for i in range(m)]
    previous,sign = 1,1
    for k in range(m+n-1):
        if matrix[k][k] == 0:
            row = next(i for i in range(k+1,m+n) if matrix[i][k])
            matrix[k],matrix[row] = matrix[row],matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k+1,m+n):
            for j in range(k+1,m+n):
                value = matrix[i][j]*pivot-matrix[i][k]*matrix[k][j]
                assert value % previous == 0
                matrix[i][j] = value//previous
            matrix[i][k] = 0
        previous = pivot
    resultant = sign*matrix[-1][-1]
    assert resultant % coefficients[0] == 0
    discriminant = (-1)**(degree*(degree-1)//2)*resultant//coefficients[0]
    assert discriminant == 2**96*3**8*5**6

auxiliary_local_certificates()



# The displayed fractions of the additional example are already reduced.
compact_numerators = (
    3642614276356714521708996195817234991375,
    3834300816282485833426463792972262076287,
    2901977208058941422014994796666003584192375,
)
compact_denominator_roots = (
    22076885067273555378,
    64155388478351926480,
    3085856622816817252138,
)
for numerator, denominator_root in zip(
    compact_numerators, compact_denominator_roots
):
    assert gcd(numerator, denominator_root) == 1

# The principal and additional examples have the advertised size contrast.
assert max(len(str(abs(z.numerator))) for z in compact) <= 43
assert max(len(str(z.denominator)) for z in compact) == 43
assert max(max(len(str(abs(z.numerator))), len(str(z.denominator)))
           for z in examples[1]) == 74

print('PASS: supplementary exact-arithmetic certificates.')