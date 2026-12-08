#!/usr/bin/env python3
"""Exact numerical certificate for the construction in Dujella's Problem 3.12.

Requires Python 3.8 or later and only its standard library. Run without -O.
The proof of infinitude is in the accompanying paper; finite calculations
here certify its explicit data, identities, and first two examples.
"""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt


a = F(-526592, 345**2)
b = F(-12167, 132**2)
c = F(839673, 2530**2)
base = (a, b, c)
r, s, t = -F(91, 45), F(8567, 13225), -F(4613, 4840)
q = a * b * c
sigma = r * s * t
alpha = a * b + a * c + b * c
beta = q * (a + b + c)
gamma = q * q
P = (F(0), q)
S = (F(1), sigma)
roots = (-a * b, -a * c, -b * c)


def square_root(z):
    """Return the nonnegative rational square root, asserting its existence."""
    z = F(z)
    assert z >= 0
    num = isqrt(z.numerator)
    den = isqrt(z.denominator)
    assert num * num == z.numerator
    assert den * den == z.denominator
    return F(num, den)


def valuation(z, prime):
    """Return the valuation at the indicated prime of a nonzero rational."""
    z = F(z)
    assert z
    num, den, value = abs(z.numerator), z.denominator, 0
    while num % prime == 0:
        num //= prime
        value += 1
    while den % prime == 0:
        den //= prime
        value -= 1
    return value


def on_curve(point):
    if point is None:
        return True
    x, y = point
    return y * y == (x + a * b) * (x + a * c) * (x + b * c)


def negative(point):
    return None if point is None else (point[0], -point[1])


def add(first, second):
    """Chord and tangent addition; None represents the point at infinity."""
    assert on_curve(first) and on_curve(second)
    if first is None:
        return second
    if second is None:
        return first
    x, y = first
    z, w = second
    if x == z and y == -w:
        return None
    if x == z:
        assert y == w and y != 0
        slope = (3 * x * x + 2 * alpha * x + beta) / (2 * y)
    else:
        slope = (w - y) / (z - x)
    new_x = slope * slope - alpha - x - z
    result = (new_x, -y + slope * (x - new_x))
    assert on_curve(result)
    return result


def multiply(integer, point):
    if integer < 0:
        return multiply(-integer, negative(point))
    result = None
    while integer:
        if integer % 2:
            result = add(result, point)
        point = add(point, point)
        integer //= 2
    return result


def check_line_identities(first, second):
    """Check both line identities, including the tangent case."""
    assert first is not None and second is not None
    total = add(first, second)
    assert total is not None
    x, y = first
    z, w = second
    if x == z:
        assert first == second and y != 0
        slope = (3 * x * x + 2 * alpha * x + beta) / (2 * y)
    else:
        slope = (w - y) / (z - x)
    intercept = y - slope * x
    assert w == slope * z + intercept
    assert -total[1] == slope * total[0] + intercept
    for root in roots:
        left = (x - root) * (z - root) * (total[0] - root)
        assert left == (slope * root + intercept) ** 2
    assert x * z * total[0] + q * q == intercept * intercept


def family(index):
    """Return the ordered six entries of the family at a positive index."""
    assert isinstance(index, int) and index >= 1
    point = multiply(2 * index + 1, P)
    translated = (add(point, negative(S)), point, add(point, S))
    assert all(item is not None for item in translated)
    return base + tuple(item[0] / q for item in translated)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: this certificate requires assertions.")

    assert len(set(base)) == 3 and all(base)
    assert len(set(roots)) == 3
    assert [isqrt(z.denominator) for z in base] == [345, 132, 2530]
    assert all(isqrt(z.denominator) ** 2 == z.denominator for z in base)
    assert (a * b + 1, a * c + 1, b * c + 1) == (r * r, s * s, t * t)
    assert r * s + r * t + s * t == 0
    assert q == F(2114732, 5218125)
    assert sigma == F(3596280961, 2880405000)
    assert 526592 == 2**8 * 11**2 * 17
    assert 12167 == 23**3
    assert gcd(abs(a.numerator), abs(b.numerator)) == 1
    assert on_curve(P) and on_curve(S)
    assert add(S, S) == negative(S)
    assert multiply(3, S) is None
    assert [valuation(z, 2) for z in base] == [8, -4, -2]
    assert [valuation(z, 2) for z in (alpha, beta, gamma)] == [-6, -2, 4]

    A, B, C = 64 * alpha, 4096 * beta, 262144 * gamma
    assert [valuation(z, 2) for z in (A, B, C)] == [0, 10, 22]
    doubled = multiply(2, P)
    assert doubled[0] == F(18579217, 4875264)
    assert doubled[1] == F(511463739824705491, 56170939207680000)
    assert valuation(64 * doubled[0], 2) == -4

    point = doubled
    for expected in (-4, -6, -8, -10):
        X = 64 * point[0]
        assert valuation(X, 2) == expected
        numerator = X**4 - 2 * B * X**2 - 8 * C * X + B**2 - 4 * A * C
        denominator = 4 * (X**3 + A * X**2 + B * X + C)
        assert valuation(numerator, 2) == 4 * expected
        assert valuation(denominator, 2) == 2 + 3 * expected
        next_point = add(point, point)
        assert next_point is not None
        assert 64 * next_point[0] == numerator / denominator
        point = next_point

    prime = 37
    assert [z.numerator * pow(z.denominator, -1, prime) % prime for z in base] == [2, 35, 13]
    for z, expected in zip(base, (5, 5, 22)):
        value = z * z + 1
        residue = value.numerator * pow(value.denominator, -1, prime) % prime
        assert residue == expected
        assert pow(residue, (prime - 1) // 2, prime) == prime - 1

    displayed_first = (
        (68843771087980887666697775625, 678652170127684),
        (-65467358697562302848, 5109284675),
        (-1128966372666982221151968629375, 446810666642916),
    )
    assert all(gcd(num, den) == 1 for num, den in displayed_first)

    examples = []
    point = P
    for index in (1, 2):
        x, y = point
        u, v = doubled
        slope = (y - v) / (x - u)
        new_x = slope * slope - alpha - x - u
        new_y = -y + slope * (x - new_x)
        point = add(point, doubled)
        assert point == (new_x, new_y)
        assert point == multiply(2 * index + 1, P)

        values = family(index)
        assert len(set(values)) == 6 and all(values)
        assert all(isqrt(z.denominator) ** 2 == z.denominator for z in values)
        all_roots = [square_root(u * v + 1) for u, v in combinations(values, 2)]
        assert len(all_roots) == 15
        x, y = point
        scalar_tail = (
            (((y + sigma) / (x - 1)) ** 2 - alpha - x - 1) / q,
            x / q,
            (((y - sigma) / (x - 1)) ** 2 - alpha - x - 1) / q,
        )
        assert values[3:] == scalar_tail
        if index == 1:
            assert values[3:] == tuple(F(num, den * den) for num, den in displayed_first)

        for j in (-1, 0, 1):
            V = add(multiply(index, P), multiply(-j, S))
            two_V = add(V, V)
            W = add(P, two_V)
            assert W == add(point, multiply(j, S))
            check_line_identities(V, V)
            check_line_identities(P, two_V)
            for root in roots:
                assert square_root(two_V[0] - root) != 0
                assert square_root((W[0] - root) / (-root)) != 0

        check_line_identities(point, S)
        check_line_identities(point, negative(S))
        check_line_identities(add(point, negative(S)), negative(S))
        examples.append(set(values))
        print("n = {}: six distinct nonzero entries, 15 square conditions, square denominators.".format(index))

    assert examples[0] & examples[1] == set(base)
    print("The first two sextuples intersect in exactly the displayed initial triple.")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
