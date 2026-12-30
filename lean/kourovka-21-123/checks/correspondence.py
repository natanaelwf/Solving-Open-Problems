"""Independent check of the correspondence (Theorem C) on matrix rings.

A = p M_2(Z/p^N) with the matrix product is a pre-Lie ring which satisfies the length conditions for
m = 2. The unit group suggests the answer: x o y = x + y + x y. The script computes both series, their
inverse and the logarithmic series term by term, with divisions made by an explicit root at the position
used in the paper, and compares the results. Only integer arithmetic is used.
"""
import random
from math import factorial
from rank_two import val, vp

class Mat:
    def __init__(s, p, N): s.p, s.N, s.M = p, N, p**N
    def mul(s, a, b): return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0, 1)) % s.M for i in (0, 1) for j in (0, 1))
    def add(s, *t): return tuple(sum(u) % s.M for u in zip(*t))
    def sc(s, k, a): return tuple(k*c % s.M for c in a)
    def rnd(s): return tuple(s.p*random.randrange(s.M//s.p) for _ in range(4))
    def root(s, x, r):
        """A root in A = p M_2, that is, a root which is divisible by p."""
        assert all(c % s.p**(r+1) == 0 for c in x)
        t = tuple(c//s.p**r + s.M//s.p**r*random.randrange(s.p**r) for c in x)
        assert all(c % s.p == 0 for c in t) and s.sc(s.p**r, t) == x
        return t
    def term(s, T, x, r, unit):
        def f(j):
            q = r(j); i = max(2*q-1, 0); y = x
            for _ in range(i): y = T(y)
            y = s.root(y, q) if q else y
            for _ in range(j-1-i): y = T(y)
            return s.sc(unit(j), y)
        return f
    def exp(s, a, x):
        u = lambda j: pow(factorial(j)//s.p**val(j, s.p), -1, s.M)
        t = s.term(lambda y: s.mul(a, y), x, lambda j: val(j, s.p), u)
        return s.add(*(t(j) for j in range(1, 4*s.N+2)))
    def log(s, T, x):
        u = lambda j: (-1)**(j-1)*pow(j//s.p**vp(j, s.p), -1, s.M)
        t = s.term(T, x, lambda j: vp(j, s.p), u)
        return s.add(*(t(j) for j in range(1, 4*s.N+2)))

def check(p, N, T=25):
    A = Mat(p, N)
    for _ in range(T):
        a, b, c = A.rnd(), A.rnd(), A.rnd()
        # W(a) = e^a - 1 and the inverse by iteration
        om = b
        for _ in range(2*N): om = A.add(om, b, A.sc(-1, A.exp(om, om)))
        assert A.exp(om, om) == b
        assert A.add(b, c, A.exp(om, A.mul(om, c))) == A.add(b, c, A.mul(b, c))
        # the logarithm of the brace recovers the inverse and the product
        star = lambda y: A.mul(b, y)
        assert A.log(star, b) == om
        assert A.log(star, star(c)) == A.mul(om, c)
    print(f'p={p} N={N}: group of flows and logarithm agree with x+y+xy')

if __name__ == '__main__':
    random.seed(2)
    for p, N in ((5, 8), (7, 9), (11, 13)): check(p, N)
    print('correspondence: ok')
