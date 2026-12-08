#!/usr/bin/env python3
"""Exact integer certificate for rank(E/Q) <= 3; standard library only."""
if not __debug__:
    raise RuntimeError("Run this certificate without Python optimization flags.")

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


def vp(n, p):
    assert n
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def chi(n, p):
    z = pow(n % p, (p - 1) // 2, p)
    return -1 if z == p - 1 else z


def rank2(rows):
    rows = [r[:] for r in rows]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def candidates(gens):
    return [prod(g for g, bit in zip(gens, bits) if bit)
            for bits in product((0, 1), repeat=len(gens))]


a, b, c = -F(526592, 345**2), -F(12167, 132**2), F(839673, 2530**2)
e1, e2, e3 = -a*b, -b*c, -a*c
assert (e1, e2, e3) == (-F(6256, 2025), F(2145831, 23425600), F(101507136, 174900625))
L = 115216200
U, V = L*L*(e1-e2), L*L*(e3-e2)
assert U.denominator == V.denominator == 1
U, V = int(U), int(V)
assert (U, V) == (-42226848743041375, 6488289157800609)
A, B = -(U+V), U*V
assert A == 35738559585240766
assert B == -273980004867561627760188487197375
D = A*A - 4*B
assert D == (U-V)**2 == 2373164660698051143339896137056256
facB = {3: 6, 5: 3, 7: 3, 23: 6, 137: 1, 227: 1, 659: 3, 6653: 1}
facD = {2: 20, 11: 12, 13: 6, 17: 2, 719: 2}
assert all(prime(p) for p in set(facB) | set(facD))
assert B == -prod(p**e for p, e in facB.items())
assert D == prod(p**e for p, e in facD.items())
assert (U % 8, V % 8, vp(U-V, 2)) == (1, 1, 10)
for p in (11, 13):
    assert B % p and D % p == 0 and chi(-A * pow(2, -1, p), p) == 1

gens = [-1] + list(facB)
M = [[(g-1)//2 % 2 for g in gens], [(g*g-1)//8 % 2 for g in gens]]
M += [[int(chi(g, p) == -1) for g in gens] for p in (11, 13)]
assert rank2(M) == 4 and rank2([r[:4] for r in M]) == 4
survivors = [d for d in candidates(gens)
             if d % 8 == 1 and all(chi(d, p) == 1 for p in (11, 13))]
assert len(survivors) == 32

Ap, Bp = -2*A, D
assert Ap*Ap - 4*Bp == 16*B < 0
for p in (17, 719):
    assert Ap % p and vp(Bp, p) == 2 and chi(Ap, p) == -1
for p in (3, 5, 7):
    assert Bp % p and (Ap*Ap-4*Bp) % p == 0 and chi(A, p) == 1
Mp = [[int(chi(g, p) == -1) for g in (2, 11, 13)] for p in (3, 5, 7)]
assert Mp == [[1, 1, 0], [1, 0, 1], [0, 0, 1]] and rank2(Mp) == 3
survivors_dual = [d for d in candidates([2, 11, 13])
                  if all(chi(d, p) == 1 for p in (3, 5, 7))]
assert survivors_dual == [1]
assert len(survivors)*len(survivors_dual) == 4*2**3

print("Verified: rank upper bound = 3")
print("Possible classes on the first curve:", len(survivors))
print("Possible classes on the companion:", survivors_dual)
print("Matrix ranks:", rank2(M), rank2(Mp))
