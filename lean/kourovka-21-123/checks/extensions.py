"""Independent rational and modular tests for Sections 7 and 11."""
from fractions import Fraction
from math import factorial
import random

from obstruction import Family
from rank_two import val


def short_exp(A, a):
    result = A.zero()
    term = a
    for j in range(1, A.p):
        result = A.add(result, A.sc(Fraction(1, factorial(j)), term))
        term = A.mul(a, term)
    return result


def top(A, a):
    return A.sc(Fraction(1, factorial(A.p)), A.pw(a, a, A.p - 1))


def log_translation(A, a):
    # The linear differences of both exponentials act by exp(L_a)-1.
    term = short_exp(A, a)
    result = A.zero()
    for j in range(1, A.p + 1):
        result = A.add(result, A.sc(Fraction((-1)**(j - 1), j), term))
        term = A.Vv(a, term)
    assert term == A.zero()
    return result


def check_translation(p, m):
    A = Family(p, m)
    x, y, w = A.zero(), A.zero(), A.zero()
    x[0][0] = y[2][0] = w[1][0] = 1
    xy = A.add(x, y)
    assert top(A, x) == top(A, y) == A.zero()
    assert not A.inI(A.mul(top(A, xy), w))
    for a in (xy, A.rnd()):
        delta = top(A, a)
        assert A.inL(delta) and A.mul(a, delta) == A.zero()
        assert A.add(short_exp(A, a), delta) == A.W(a)
        assert top(A, A.add(a, delta)) == delta
        assert log_translation(A, a) == A.add(a, A.sc(-1, delta))
        assert log_translation(A, A.add(a, delta)) == a
    print(f'p={p:2} m={m}: logarithmic translation and inverse substitution pass')


def check_average(p, extra):
    N, k = p + 1 + extra, 2
    q, n, M, u = p - 1, 2*N, p**N, p**k
    g = next(t for t in range(2, p) if len({pow(t, i, p) for i in range(q)}) == q)
    xi = pow(g, p**(n-1), p**n)
    assert pow(xi, q, p**n) == 1 and xi % p == g
    assert u**q % M == 0
    coeff = []
    # j-v_p(j!) >= j/2 for j >= 1, so j >= 2N cannot contribute.
    for j in range(1, 2*N):
        s = val(j, p)
        coeff.append(p**(j-s) * pow(factorial(j)//p**s, -1, M) % M)

    def star(a, b):
        return sum(c * pow(a, j, M) for j, c in enumerate(coeff, 1)) * b % M

    for a, b in [(1, 1)] + [(random.randrange(M), random.randrange(M)) for _ in range(10)]:
        terms = [star(u * pow(xi, i, M) * a, b) for i in range(q)]
        assert all(z % u == 0 for z in terms)
        roots = [z//u + random.randrange(u)*(M//u) for z in terms]
        prefactor = -sum(p**h for h in range(n+1))
        weights = [pow(xi, q-i, M) for i in range(q)]
        S = prefactor * sum(w*z for w, z in zip(weights, terms)) % M
        raw = sum(w*z for w, z in zip(weights, roots)) % M
        assert S == u*p*a*b % M
        for d in (2*k, 4*k):
            D = p**(N-d)
            assert raw % D == (p-1)*p*a*b % D
            assert prefactor*raw % D == p*a*b % D
            assert S//u % D == p*a*b % D
            assert (S//u + M//u) % D == p*a*b % D
            if a == b == 1:
                assert star(u*a, b) % D != star(a, b) % D
    print(f'p={p:2} N={N}: raw sum, pullbacks and two distinct laws pass')


if __name__ == '__main__':
    random.seed(21123)
    for prime in (7, 11, 13, 17, 19):
        for length in range(2, prime):
            if 2*length <= prime-1 and 3*length >= prime+2:
                check_translation(prime, length)
        if prime >= 11:
            for shift in (0, 4, 8):
                check_average(prime, shift)
