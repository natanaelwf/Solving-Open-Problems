#!/usr/bin/env python3
"""Reconstruct and verify the 6 x 6 magic square of positive integer cubes."""

from __future__ import annotations

import argparse
import hashlib
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
from typing import Iterable, Sequence

sys.set_int_max_str_digits(0)


@dataclass(frozen=True)
class Construction:
    alpha: int
    beta: int
    gamma: int
    r: int
    t: int
    w: int
    N: int
    u: Fraction
    v: Fraction
    X: Fraction
    Y: Fraction
    epsilon: Fraction
    C: Fraction
    x1: Fraction
    y1: Fraction
    x2: Fraction
    y2: Fraction
    x3: Fraction
    y3: Fraction
    s: Fraction
    z: Fraction
    kappa: Fraction
    q: Fraction
    A: tuple[Fraction, ...]
    B: tuple[int, ...]
    rational_roots: tuple[tuple[Fraction, ...], ...]
    integer_roots: tuple[tuple[int, ...], ...]
    scale: int
    magic_sum: int


def product(values: Iterable[int]) -> int:
    result = 1
    for value in values:
        result *= value
    return result


def fraction_mod(value: Fraction, prime: int) -> int:
    denominator = value.denominator % prime
    if denominator == 0:
        raise AssertionError(f"denominator is divisible by {prime}")
    return (value.numerator % prime) * pow(denominator, -1, prime) % prime


def elliptic_add_mod(
    point_1: tuple[int, int] | None,
    point_2: tuple[int, int] | None,
    curve_a: int,
    prime: int,
) -> tuple[int, int] | None:
    if point_1 is None:
        return point_2
    if point_2 is None:
        return point_1

    x1, y1 = point_1
    x2, y2 = point_2
    if x1 == x2 and (y1 + y2) % prime == 0:
        return None

    if point_1 == point_2:
        if y1 % prime == 0:
            return None
        slope = (3 * x1 * x1 + curve_a) * pow(2 * y1, -1, prime)
    else:
        slope = (y2 - y1) * pow((x2 - x1) % prime, -1, prime)
    slope %= prime

    x3 = (slope * slope - x1 - x2) % prime
    y3 = (slope * (x1 - x3) - y1) % prime
    return x3, y3


def elliptic_mul_mod(
    scalar: int,
    point: tuple[int, int] | None,
    curve_a: int,
    prime: int,
) -> tuple[int, int] | None:
    result = None
    addend = point
    while scalar:
        if scalar & 1:
            result = elliptic_add_mod(result, addend, curve_a, prime)
        addend = elliptic_add_mod(addend, addend, curve_a, prime)
        scalar >>= 1
    return result


def exact_interval(value: Fraction, lower_numerator: int, denominator: int) -> bool:
    return Fraction(lower_numerator, denominator) < value < Fraction(
        lower_numerator + 1, denominator
    )


def digit_pair(value: Fraction) -> tuple[int, int]:
    return len(str(abs(value.numerator))), len(str(value.denominator))


def construct() -> Construction:
    alpha = 101179
    beta = 178406452
    gamma = 179002991
    r = 346019997410663
    t = 6386245077085
    w = 28503453708407

    seed_value = 4145269254257638029028622350240763695994114372713
    assert alpha * r**3 - beta * t**3 == gamma * w**3 == seed_value

    N = alpha * beta * gamma
    assert N == 3231180557336875061828

    u = Fraction(4 * alpha * beta * r * t, w**2)
    v = Fraction(-4 * alpha * beta * (alpha * r**3 + beta * t**3), w**3)
    assert v**2 == u**3 + 16 * N**2
    assert u > 0

    X = (u**3 + 64 * N**2) / u**2
    Y = v * (u**3 - 128 * N**2) / u**3
    assert Y**2 == X**3 - 432 * N**2

    epsilon = Fraction(8, 140379939)
    C = Fraction(45456067647371264, 76010890912625781)
    assert C == N * epsilon**3

    x1 = epsilon**2 * X
    y1 = epsilon**3 * Y
    assert y1**2 == x1**3 - 432 * C**2
    assert y1 != 0

    tangent_slope = 3 * x1**2 / (2 * y1)
    x2 = tangent_slope**2 - 2 * x1
    y2 = tangent_slope * (x1 - x2) - y1
    assert y2**2 == x2**3 - 432 * C**2
    assert x2 != x1

    chord_slope = (y2 - y1) / (x2 - x1)
    x3 = chord_slope**2 - x1 - x2
    y3 = chord_slope * (x1 - x3) - y1
    assert y3**2 == x3**3 - 432 * C**2

    assert exact_interval(x1, 56903, 1000)
    assert exact_interval(y1, 429072, 1000)
    assert exact_interval(x2 - x1, -42571, 1000)
    assert exact_interval(x3, 6877, 1000)
    assert exact_interval(abs(y3), 13071, 1000)
    assert exact_interval(36 * C, 21528, 1000)
    assert x3 > 0
    assert 0 < abs(y3) < 36 * C

    s = (36 * C + abs(y3)) / (6 * x3)
    z = (36 * C - abs(y3)) / (6 * x3)
    assert s > z > 0
    assert s**3 + z**3 == C

    B = (560, 70, 198, 552, 525, 315)
    V = B[0] ** 3 + B[1] ** 3
    assert V == 175959000
    assert B[2] ** 3 + B[3] ** 3 == V
    assert B[4] ** 3 + B[5] ** 3 == V

    lambdas = (
        B[0] ** 3 - B[1] ** 3,
        B[2] ** 3 - B[3] ** 3,
        B[4] ** 3 - B[5] ** 3,
    )
    assert lambdas == (175273000, -160434216, 113447250)

    kappa = Fraction(-lambdas[0], lambdas[1])
    assert kappa == Fraction(21909125, 20054277)
    assert C == Fraction(2 * lambdas[0], lambdas[2]) * (kappa**2 - 1)

    q = 6 * (kappa**2 - 1) / (s**3 - z**3)
    assert q > Fraction(567, 292) > 1

    A = (
        1 + q,
        kappa * q - 1,
        s * q,
        q - 1,
        kappa * q + 1,
        z * q,
    )
    assert all(value > 0 for value in A)

    lower_bounds = (2999336, 1184257, 1676328, 999336, 3184257, 409746)
    assert all(
        exact_interval(value, lower, 10**6)
        for value, lower in zip(A, lower_bounds, strict=True)
    )

    U = sum(value**3 for value in A[:3])
    assert U == sum(value**3 for value in A[3:])
    assert (
        lambdas[0] * (A[0] ** 3 + A[3] ** 3)
        + lambdas[1] * (A[1] ** 3 + A[4] ** 3)
        + lambdas[2] * (A[2] ** 3 + A[5] ** 3)
        == 0
    )

    rational_roots = (
        (A[0] * B[0], A[2] * B[0], A[1] * B[0], A[4] * B[1], A[5] * B[1], A[3] * B[1]),
        (A[2] * B[2], A[1] * B[2], A[0] * B[2], A[3] * B[3], A[4] * B[3], A[5] * B[3]),
        (A[1] * B[4], A[0] * B[4], A[2] * B[4], A[5] * B[5], A[3] * B[5], A[4] * B[5]),
        (A[1] * B[5], A[0] * B[5], A[2] * B[5], A[5] * B[4], A[3] * B[4], A[4] * B[4]),
        (A[2] * B[3], A[1] * B[3], A[0] * B[3], A[3] * B[2], A[4] * B[2], A[5] * B[2]),
        (A[0] * B[1], A[2] * B[1], A[1] * B[1], A[4] * B[0], A[5] * B[0], A[3] * B[0]),
    )

    flat_rational = [value for row in rational_roots for value in row]
    assert len(flat_rational) == 36
    assert len(set(flat_rational)) == 36
    assert all(value > 0 for value in flat_rational)

    floor_matrix = (
        (1679, 209, 593, 1655, 1574, 944),
        (663, 82, 234, 653, 621, 373),
        (938, 117, 331, 925, 880, 528),
        (559, 69, 197, 551, 524, 314),
        (1783, 222, 630, 1757, 1671, 1003),
        (229, 28, 81, 226, 215, 129),
    )
    assert tuple(
        tuple((A[row] * B[column]).numerator // (A[row] * B[column]).denominator for column in range(6))
        for row in range(6)
    ) == floor_matrix

    H = reduce(lcm, (value.denominator for value in flat_rational), 1)
    scaled_roots = [int(value * H) for value in flat_rational]
    common_gcd = reduce(gcd, scaled_roots)
    scale = H // common_gcd
    assert Fraction(H, common_gcd) == scale

    integer_roots = tuple(
        tuple(int(value * scale) for value in row) for row in rational_roots
    )
    flat_integer = [value for row in integer_roots for value in row]
    assert len(set(flat_integer)) == 36
    assert min(flat_integer) > 0
    assert reduce(gcd, flat_integer) == 1

    row_sums = [sum(value**3 for value in row) for row in integer_roots]
    column_sums = [
        sum(integer_roots[row][column] ** 3 for row in range(6))
        for column in range(6)
    ]
    diagonal_sums = [
        sum(integer_roots[index][index] ** 3 for index in range(6)),
        sum(integer_roots[index][5 - index] ** 3 for index in range(6)),
    ]
    all_line_sums = row_sums + column_sums + diagonal_sums
    assert len(set(all_line_sums)) == 1
    magic_sum = all_line_sums[0]
    assert Fraction(magic_sum) == scale**3 * U * V

    return Construction(
        alpha=alpha,
        beta=beta,
        gamma=gamma,
        r=r,
        t=t,
        w=w,
        N=N,
        u=u,
        v=v,
        X=X,
        Y=Y,
        epsilon=epsilon,
        C=C,
        x1=x1,
        y1=y1,
        x2=x2,
        y2=y2,
        x3=x3,
        y3=y3,
        s=s,
        z=z,
        kappa=kappa,
        q=q,
        A=A,
        B=B,
        rational_roots=rational_roots,
        integer_roots=integer_roots,
        scale=scale,
        magic_sum=magic_sum,
    )


def verify_expository_claims(construction: Construction) -> None:
    assert digit_pair(construction.X) == (98, 82)
    assert digit_pair(construction.Y) == (147, 123)
    assert digit_pair(construction.x3) == (872, 871)
    assert digit_pair(construction.y3) == (1306, 1305)
    assert digit_pair(construction.s) == (1305, 1305)
    assert digit_pair(construction.z) == (1304, 1305)
    assert digit_pair(construction.q) == (3909, 3909)

    flat_roots = [value for row in construction.integer_roots for value in row]
    root_digits = [len(str(value)) for value in flat_roots]
    assert min(root_digits) == 3912
    assert max(root_digits) == 3914

    magic_text = str(construction.magic_sum)
    assert len(magic_text) == 11741
    digest = hashlib.sha256(magic_text.encode("ascii")).hexdigest()
    assert digest == "eb99f70814caa7481996c9ab871ed9b7b1e2f15cae20788aeee41dbd8baaf8f0"

    prime = 61
    curve_b = (-432 * construction.N**2) % prime
    reduced_point = (
        fraction_mod(construction.X, prime),
        fraction_mod(construction.Y, prime),
    )
    assert reduced_point == (2, 53)
    assert (reduced_point[1] ** 2 - reduced_point[0] ** 3 - curve_b) % prime == 0
    assert elliptic_mul_mod(21, reduced_point, 0, prime) is None
    assert elliptic_mul_mod(1, reduced_point, 0, prime) is not None
    assert elliptic_mul_mod(3, reduced_point, 0, prime) is not None
    assert elliptic_mul_mod(7, reduced_point, 0, prime) is not None


def write_witness(construction: Construction, output_directory: Path) -> None:
    output_directory.mkdir(parents=True, exist_ok=True)
    roots_path = output_directory / "roots.txt"
    sum_path = output_directory / "magic_sum.txt"

    roots_path.write_text(
        "\n".join(" ".join(str(value) for value in row) for row in construction.integer_roots)
        + "\n",
        encoding="ascii",
    )
    sum_path.write_text(str(construction.magic_sum), encoding="ascii")


def parse_args(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Reconstruct and verify the exact 6 x 6 magic square of cubes."
    )
    parser.add_argument(
        "--write-witness",
        type=Path,
        metavar="DIRECTORY",
        help="write roots.txt and magic_sum.txt to DIRECTORY after verification",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    construction = construct()
    verify_expository_claims(construction)

    if args.write_witness is not None:
        write_witness(construction, args.write_witness)

    magic_text = str(construction.magic_sum)
    digest = hashlib.sha256(magic_text.encode("ascii")).hexdigest()
    flat_roots = [value for row in construction.integer_roots for value in row]

    print("All exact checks passed.")
    print(f"primitive roots: {len(flat_roots)} distinct positive integers")
    print(f"root digits: {min(len(str(value)) for value in flat_roots)} to {max(len(str(value)) for value in flat_roots)}")
    print(f"magic-sum digits: {len(magic_text)}")
    print(f"magic-sum SHA-256: {digest}")
    if args.write_witness is not None:
        print(f"witness written to: {args.write_witness}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
