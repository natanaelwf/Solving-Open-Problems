"""Independent check of the rank two computations (Section 8 of the paper).

On (Z/p^N)^2 with a.b = p^h a_1 (eps b_1, b_2) the script computes both series term by term from their
definition, with a division placed after the first i multiplications, and tests
  * the defect (0, 2 p^p) of the index rule for N = p+1, h = 1, eps = 0,
  * the power identity for the factorial numbers of divisions,
  * its failure after a change of one number of divisions, at the modulus used in the proof.
Only integer arithmetic is used. Nothing here is used by the Lean proof.
"""
from math import factorial

def vp(k, p):
    s = 0
    while k % p == 0: k //= p; s += 1
    return s
def val(j, p): return vp(factorial(j), p)

class Ring:
    def __init__(s, p, N, h, eps): s.p, s.N, s.h, s.eps, s.M = p, N, h, eps, p**N
    def mul(s, a, b):
        c = s.p**s.h*a[0]
        return (c*b[0] % s.M if s.eps else 0, c*b[1] % s.M)
    def add(s, *t): return tuple(sum(u) % s.M for u in zip(*t))
    def term(s, a, x, j, r):
        """gamma_j^{-1} L^{j-1-i} p^{-r} L^i x with i = max(2r-1, 0)."""
        i = max(2*r-1, 0)
        for _ in range(i): x = s.mul(a, x)
        assert all(c % s.p**r == 0 for c in x)
        x = tuple(c//s.p**r for c in x)
        for _ in range(j-1-i): x = s.mul(a, x)
        g = pow(factorial(j)//s.p**val(j, s.p), -1, s.M)
        return tuple(g*c % s.M for c in x)
    def series(s, a, x, r): return s.add(*(s.term(a, x, j, r(j)) for j in range(1, 2*s.N+2)))
    def W(s, a, r): return s.series(a, a, r)
    def V(s, a, b, t): return s.series(a, s.mul(a, b), t)
    def inverse(s, x, r):
        """Solve W(a) = x by iteration."""
        a = x
        for _ in range(4*s.N+4):
            w = s.W(a, r)
            if w == x: return a
            a = tuple((c+d-e) % s.M for c, d, e in zip(a, x, w))
        raise ArithmeticError('no convergence')
    def law(s, x, y, r, t): return s.add(x, y, s.V(s.inverse(x, r), y, t))

def index_rule(p):
    A = Ring(p, p+1, 1, 0)
    fac = lambda j: val(j, p)
    idx = lambda j: val(j, p) if j % p == 0 else 0
    e, z = (1, 0), (0, 1)
    for t, d in ((fac, 0), (idx, 2*p**p)):
        l = A.law(A.law(e, e, idx, t), z, idx, t)
        q = A.law(e, A.law(e, z, idx, t), idx, t)
        assert (l[0]-q[0]) % A.M == 0 and (l[1]-q[1]-d) % A.M == 0
    print(f'p={p:2}: index rule has defect 2 p^p, factorial rule has none')

def power_test(A, r, t):
    X, Y = A.W((1, 0), r), (0, 1)
    q, y = (0, 0), Y
    for _ in range(A.p): q, y = A.law(X, q, r, t), A.law(X, y, r, t)
    return A.law(q, Y, r, t) == y

def rigidity(p, d, delta):
    fac = lambda j: val(j, p)
    alt = lambda j: fac(j)+(delta if j == d else 0)
    h = d+3
    N = h*d-max(fac(d), alt(d))+2
    assert power_test(Ring(p, 3, 2, 0), fac, fac) and power_test(Ring(p, 3, 2, 1), fac, fac)
    A, B = Ring(p, N, h, 0), Ring(p, N, h, 1)
    assert power_test(A, fac, fac) and power_test(B, fac, fac)
    assert not power_test(A, fac, alt) and not power_test(B, alt, fac)
    print(f'p={p:2}: a change by {delta:+} in degree {d} is detected')

if __name__ == '__main__':
    for p in (5, 7, 11, 13): index_rule(p)
    rigidity(5, 3, 1)
    rigidity(5, 5, -1)
    rigidity(7, 3, 1)
    rigidity(7, 7, -1)
    print('rank two rings: ok')
