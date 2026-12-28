# An Explicit 6 × 6 Magic Square of Distinct Positive Integer Cubes

## A constructive solution to Christian Boyer's Enigma 4b

**Publication date:** 19 October 2026  
**Status:** Complete constructive solution  
**Field:** Number theory, Diophantine equations, magic squares, elliptic curves

## Abstract

We construct a 6 × 6 magic square whose 36 entries are cubes of distinct positive integers. All six rows, all six columns, and both main diagonals have the same sum. The proof is exact and finite. We explain how the product structure reduces the magic-square conditions to a rational cube-sum equation, why that equation leads to an elliptic curve, how descent was used to find a rational point, and how the resulting parameters are verified. We also discuss the limits of direct brute-force searches, the non-uniqueness of the construction, and the separate problem of minimizing the resulting square.


The [Lean certificate](../lean/std/Boyer.lean) starts with the 36 integer roots obtained in Section 15. In `Boyer.enigma_4b` the common sum is the sum of the six cubes on the main diagonal. Exact integer arithmetic verifies positivity, pairwise distinctness and equality of the six row sums, the six column sums and the other diagonal sum to this value.

## Paper navigation

1. **Part I: Product construction and cube-sum reduction** (this page)
2. [Part II: Elliptic curve and descent](elliptic-curve-and-descent.md)
3. [Part III: Exact construction and proof](exact-construction-and-proof.md)
4. [Part IV: Non-uniqueness, minimization, verification, and references](discussion-and-verification.md)

## 1. Problem, convention, and main strategy

Christian Boyer's Enigma 4b asks for a 6 × 6 magic square made of cubes of 36 distinct positive integers, or a proof that no such square exists. The roots need not be consecutive, and there is no upper bound on their size. We prove existence.

Throughout this paper, a displayed root matrix means that every entry is to be cubed. Thus, if a root matrix contains $Z$, the corresponding entry of the magic square is $Z^3$.

The first strategic simplification is to work with rational roots. If every rational root is multiplied by one common positive factor, then every cube and every line sum is multiplied by the cube of that factor. Consequently, one may first construct a rational magic square and clear all denominators only at the end.

The second simplification is more important. The 36 roots are not searched for independently. Each root is made as a product of one of six rational numbers $A_1,\ldots,A_6$ and one of six positive integers $B_1,\ldots,B_6$. The identity

```math
(AB)^3=A^3B^3
```

then separates the two parts of every line sum.

## 2. The product construction: making rows and columns automatic

Split the six $A$ values into two triples,

```math
(A_1,A_2,A_3)
\qquad\text{and}\qquad
(A_4,A_5,A_6),
```

and split the six $B$ values into three ordered pairs,

```math
(B_1,B_2),
\qquad
(B_3,B_4),
\qquad
(B_5,B_6).
```

Require the two $A$ triples to have the same cube sum.

**Equation (1).**

```math
A_1^3+A_2^3+A_3^3
=
A_4^3+A_5^3+A_6^3
=:
U.
```

Require the three $B$ pairs to have the same cube sum.

**Equation (2).**

```math
B_1^3+B_2^3
=
B_3^3+B_4^3
=
B_5^3+B_6^3
=:
V.
```

A row is arranged so that the first $A$ triple is multiplied by one member of a $B$ pair, while the second $A$ triple is multiplied by the other member. Its cube sum is therefore $U(B_{\mathrm{left}}^3+B_{\mathrm{right}}^3)=UV$.

A column is arranged so that both members of each $B$ pair are multiplied by the same $A$ value. Grouping the entries by pairs gives $V$ times one of the $A$ triple sums, again $UV$.

This product construction is the decisive structural step. It settles all six rows and all six columns before any large rational point is found. This arrangement is the order-6 product construction described by Lee Morgenstern on Boyer's [Magic squares of cubes](https://www.multimagie.com/English/SquaresOfCubes.htm) page. The present construction retains that row-and-column mechanism and adds the equation needed to control both main diagonals.

## 3. The diagonals reduce to one weighted equation

The orientation of each $B$ pair matters only on the diagonals. The two main diagonals of the eventual product layout appear in the following diagonal skeleton; all off-diagonal positions are represented by dots.

```math
\begin{pmatrix}
A_1B_1 & \cdot & \cdot & \cdot & \cdot & A_4B_2\\
\cdot & A_2B_3 & \cdot & \cdot & A_5B_4 & \cdot\\
\cdot & \cdot & A_3B_5 & A_6B_6 & \cdot & \cdot\\
\cdot & \cdot & A_3B_6 & A_6B_5 & \cdot & \cdot\\
\cdot & A_2B_4 & \cdot & \cdot & A_5B_3 & \cdot\\
A_1B_2 & \cdot & \cdot & \cdot & \cdot & A_4B_1
\end{pmatrix}.
```

After cubing and grouping equal $A$ factors, the main-diagonal and anti-diagonal sums are

```math
\begin{aligned}
D_+
&=B_1^3(A_1^3+A_4^3)
+B_3^3(A_2^3+A_5^3)
+B_5^3(A_3^3+A_6^3),\\
D_-
&=B_2^3(A_1^3+A_4^3)
+B_4^3(A_2^3+A_5^3)
+B_6^3(A_3^3+A_6^3).
\end{aligned}
```

Define the relevant cube differences.

**Equation (3).**

```math
\lambda_1=B_1^3-B_2^3,
\qquad
\lambda_2=B_3^3-B_4^3,
\qquad
\lambda_3=B_5^3-B_6^3.
```

Then the difference of the diagonal sums is

**Equation (4).**

```math
D_+-D_-
=
\lambda_1(A_1^3+A_4^3)
+
\lambda_2(A_2^3+A_5^3)
+
\lambda_3(A_3^3+A_6^3).
```

The common pair sums and the equal $A$ triple sums imply $D_++D_-=2UV$. Therefore, if the expression in Equation (4) is zero, the two diagonals are equal; since they already add to $2UV$, each equals $UV$.

The original problem has now been compressed to two equations involving only six rational $A$ values: the two triples must have equal cube sums, and the single weighted diagonal expression must vanish.

## 4. A parametrization designed to cancel cubic terms

Parametrize the six $A$ values as follows.

**Equation (5).**

```math
\begin{aligned}
A_1&=q+1,&
A_2&=\kappa q-1,&
A_3&=sq,\\
A_4&=q-1,&
A_5&=\kappa q+1,&
A_6&=zq.
\end{aligned}
```

The shifts by $+1$ and $-1$ are chosen because sums and differences of their cubes collapse to only a few terms. In particular,

```math
\begin{aligned}
(x+1)^3-(x-1)^3&=6x^2+2,\\
(x+1)^3+(x-1)^3&=2x^3+6x.
\end{aligned}
```

The signs in the second shifted pair are reversed between the two triples, so the constant terms cancel when the triple sums are compared.

Substitution gives

**Equation (6).**

```math
\begin{aligned}
&(A_1^3+A_2^3+A_3^3)
-(A_4^3+A_5^3+A_6^3)\\
&\qquad
=q^2\left[6(1-\kappa^2)+(s^3-z^3)q\right].
\end{aligned}
```

The weighted diagonal expression becomes

**Equation (7).**

```math
6q(\lambda_1+\lambda_2\kappa)
+
q^3\left[2\lambda_1+2\lambda_2\kappa^3+\lambda_3(s^3+z^3)\right].
```

The linear coefficient in Equation (7) is cancelled by setting

**Equation (8).**

```math
\kappa=-\frac{\lambda_1}{\lambda_2}.
```

After this substitution, the cubic coefficient is cancelled by requiring

**Equation (9).**

```math
s^3+z^3=C,
\qquad
C=\frac{2\lambda_1(\kappa^2-1)}{\lambda_3}.
```

Finally, Equation (6) vanishes when

**Equation (10).**

```math
q=\frac{6(\kappa^2-1)}{s^3-z^3}.
```

Thus, once the $B$ pairs are chosen, $\kappa$, $C$, and $q$ are not fitted numerically. They are forced by exact cancellation. The only remaining arithmetic problem is to find suitable rational numbers $s$ and $z$ satisfying $s^3+z^3=C$.

## 5. First search: three equal sums of two cubes

The search for the $B$ values is finite and comparatively elementary. For a bound $M$, calculate every value $a^3+b^3$ with $1\le a\lt b\le M$, group equal values, and retain those having at least three distinct representations.

In the first exploratory computation, we used $M=15000$. All pairs were generated and grouped by their common value of $a^3+b^3$. This search contains

```math
\binom{15000}{2}=112492500
```

pairs. This is a substantial search, but it is realistic with hashing, sorting, or a segmented implementation. For each triple of representations, one must also try the order of the three pairs and the two orientations within each pair. There are $3!\,2^3=48$ such order-orientation choices before symmetries and common rescalings are removed.

The retained candidate was already present in a much smaller initial list.

**Equation (11).**

```math
560^3+70^3
=
198^3+552^3
=
525^3+315^3
=
175959000.
```

Retrospectively, the same candidate already appears when the bound is only 560, which requires 156520 unordered pairs.

The selected orientation is

```math
(B_1,B_2,B_3,B_4,B_5,B_6)
=
(560,70,198,552,525,315).
```

It gives

**Equation (12).**

```math
(\lambda_1,\lambda_2,\lambda_3)
=
(175273000,-160434216,113447250),
```

then

**Equation (13).**

```math
\kappa=\frac{21909125}{20054277}\gt1,
```

and

**Equation (14).**

```math
C
=
\frac{45456067647371264}{76010890912625781}
\approx
0.5980204560.
```

The six integers and their order were search choices, not uniquely forced. Another orientation changes signs of the $\lambda$ values and therefore changes $\kappa$, $C$, and the elliptic curve that follows.

## 6. Why we require $s\gt z\gt0$

The equation $s^3+z^3=C$ alone is not enough. The construction needs all six $A$ values to be positive. Since $\kappa\gt1$, the numerator in Equation (10) is positive. Choosing $s\gt z$ makes the denominator positive, so $q\gt0$.

There is also a stronger exact bound. Because

```math
0\lt s^3-z^3\lt s^3+z^3=C,
```

we have

**Equation (15).**

```math
q
\gt
\frac{6(\kappa^2-1)}{C}
=
\frac{3\lambda_3}{\lambda_1}
=
\frac{567}{292}
\gt1.
```

Therefore $q-1\gt0$ and $\kappa q-1\gt0$, so all six values in Equation (5) are positive.

Thus $s\gt z$ is not a cosmetic preference. In this fixed parametrization it makes $q$ positive, keeps $q-1$ positive, and puts the construction in the desired positive region. With the convention in Equation (5), interchanging $s$ and $z$ would make $q$ and all six $A$ values negative.

## 7. Could direct brute force find $s$ and $z$?

Write $C=P_0/Q_0$ in lowest terms. If $s=a/d$ and $z=b/d$ are written with a common positive denominator, then

**Equation (16).**

```math
Q_0(a^3+b^3)=P_0d^3.
```

A direct search must enumerate denominators and compatible numerators. A straightforward optimized common-denominator search can enumerate one numerator and test whether the complementary value is a cube. Summed over all $d\le D$, this takes on the order of $D^2$ candidate tests; a naive three-variable enumeration is on the order of $D^3$.

For the point actually used in this construction, the reduced fractions $s$ and $z$ have the same denominator, and that denominator has 1305 decimal digits. A brute-force search guaranteed to reach this pair would therefore be astronomically beyond reach. The same warning applies to a direct search on the elliptic curve: the first point eventually obtained has an $X$ coordinate with a 98-digit numerator and an 82-digit denominator.

This does not prove that no smaller rational pair exists. Bounded searches that fail are only failed searches, not impossibility proofs. The reason for using descent is that it changes the coordinates of the search. The eventual point has huge coordinates on the elliptic curve but comes from a point with five-digit coordinates on a suitable 6-covering.

```text
Exact quantity                      numerator digits   denominator digits
X on the integral elliptic curve                  98                   82
Y on the integral elliptic curve                 147                  123
x(3P) on the scaled curve                        872                  871
y(3P) on the scaled curve                       1306                 1305
s                                               1305                 1305
z                                               1304                 1305
q                                               3909                 3909
```

These digit counts are exact consequences of the rational formulas and are checked by the accompanying verifier.

---

[Continue to Part II: Elliptic curve and descent](elliptic-curve-and-descent.md)
