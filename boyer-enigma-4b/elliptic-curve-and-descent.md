# An Explicit 6 × 6 Magic Square of Distinct Positive Integer Cubes

## Part II: Elliptic curve and descent

[Part I: Product construction and cube-sum reduction](README.md) · [Part III: Exact construction and proof](exact-construction-and-proof.md)

## 8. The elliptic curve hidden in the cube-sum equation

At this stage the magic-square design has reduced the remaining arithmetic to one equation,

```math
s^3+z^3=C,
```

with the additional requirement $s\gt z\gt0$. This is a nonsingular plane cubic. The useful fact is that it can be rewritten as an elliptic curve in Weierstrass form.

Two curves are called birational when rational formulas send points in both directions and the two transformations are inverse wherever their denominators do not vanish. Birationality is exactly what is needed here: a rational point on either curve gives a rational point on the other, apart from finitely many exceptional positions.

For a solution with $s+z\ne0$, define

**Equation (17).**

```math
x=\frac{12C}{s+z},
\qquad
y=\frac{36C(s-z)}{s+z}.
```

Substitution using $s^3+z^3=C$ gives

**Equation (18).**

```math
y^2=x^3-432C^2.
```

Conversely, if $(x,y)$ satisfies Equation (18) and $x\ne0$, then

**Equation (19).**

```math
s=\frac{36C+y}{6x},
\qquad
z=\frac{36C-y}{6x}
```

recovers a solution of $s^3+z^3=C$. Direct substitution also shows that the two sets of formulas are inverse. Since $C\gt0$ and the desired $s,z$ are positive, the excluded denominator $s+z=0$ is irrelevant to this construction.

The curve

```math
E_C:
\qquad
y^2=x^3-432C^2
```

is a Mordell curve, a special Weierstrass model of an elliptic curve. Choosing the point at infinity as the identity gives its rational points the usual chord-and-tangent group law. General background on birational Weierstrass models and this group law can be found in Silverman [12, Chapter III].

Changing the sign of $y$ interchanges $s$ and $z$. A point satisfying

```math
x\gt0,
\qquad
0\lt\lvert y\rvert\lt36C
```

therefore produces, after naming the larger recovered value $s$,

```math
s\gt z\gt0.
```

Thus the positivity requirement becomes a geometric target: find a rational point on a particular open arc of the real elliptic curve.

## 9. Removing a rational cube from $C$

The coefficient $C$ is rational, but the arithmetic search is cleaner on a curve with an integer coefficient. A change of scale of the form

```math
x=\varepsilon^2X,
\qquad
y=\varepsilon^3Y
```

transforms

```math
Y^2=X^3-432N^2
```

into Equation (18) precisely when

**Equation (20).**

```math
C=N\varepsilon^3.
```

This explains why a cube is extracted from $C$: the powers 2 and 3 in the coordinate scaling match the weights of $y^2$ and $x^3$.

To compute $N$ and $\varepsilon$, factor $C$ and, for every prime exponent $e$, write

```math
e=r+3k,
\qquad
r\in\lbrace0,1,2\rbrace.
```

The factor $p^r$ is placed in $N$, while $p^k$ is placed in $\varepsilon$. Thus $N$ records the exponent left after reduction modulo 3, and $\varepsilon^3$ contains every removable rational cube. For example,

```math
2^{11}=2^2(2^3)^3,
\qquad
7^{-1}=7^2(7^{-1})^3.
```

For the present value of $C$,

```math
\begin{aligned}
\mathrm{num}(C)
&=2^{11}\cdot13\cdot37\cdot43\cdot73\cdot181\cdot241\cdot337,\\
\mathrm{den}(C)
&=3^9\cdot7\cdot59^2\cdot12589^2.
\end{aligned}
```

Reducing the exponents modulo 3 gives

**Equation (21).**

```math
\begin{aligned}
N
&=2^2\cdot7^2\cdot13\cdot37\cdot43\cdot59\cdot73\\
&\qquad\cdot181\cdot241\cdot337\cdot12589\\
&=3231180557336875061828,
\end{aligned}
```

and

**Equation (22).**

```math
\varepsilon
=
\frac{2^3}{3^3\cdot7\cdot59\cdot12589}
=
\frac{8}{140379939},
\qquad
C=N\varepsilon^3.
```

The denominator 140379939 is the exact product dictated by the prime exponents of $C$.

It is now enough to find a rational point on the integral Mordell curve

**Equation (23).**

```math
E_N:
\qquad
Y^2=X^3-432N^2,
```

because

```math
(x,y)=(\varepsilon^2X,\varepsilon^3Y)
```

maps $E_N$ to $E_C$.

## 10. Searching the integral Mordell curve by descent

We now have a precise arithmetic task: find a rational point on $E_N$.
Its image, or a suitable multiple of its image, must lie on the positive arc of $E_C$.
Searching the fractions $X$ and $Y$ directly can be ineffective because the first usable point may have very large numerator and denominator.
The special form of $E_N$ provides a more structured route.

### 10.1. The rational 3-isogeny

Consider the companion curve

**Equation (24).**

```math
E_N':
\qquad
v^2=u^3+16N^2.
```

It contains the rational point $T=(0,4N)$. The tangent at $T$ has slope zero, so the doubling formula gives $2T=(0,-4N)=-T$; hence $T$ has order 3. A rational subgroup of order 3 gives a degree-3 isogeny, meaning a rational map between elliptic curves that respects their group laws and has a finite kernel. In this case the isogeny from $E_N'$ to $E_N$ is

**Equation (25).**

```math
X=\frac{u^3+64N^2}{u^2},
\qquad
Y=\frac{v(u^3-128N^2)}{u^3},
```

for $u\ne0$. Substitution of Equation (24) verifies $Y^2=X^3-432N^2$. The constants are structural: if $b=16N^2$, the formulas contain $4b$, $8b$, and the target coefficient $-27b$.

A 3-isogeny descent does not search all fractions on $E_N'$ at once. It organizes the possible rational points into a finite collection of auxiliary cubic curves, each equipped with an explicit degree-3 map to $E_N'$. For this family, those curves can be normalized as diagonal cubics

**Equation (26).**

```math
\alpha r^3-\beta t^3=\gamma w^3,
\qquad
\alpha\beta\gamma=N.
```

This is a standard form of descent for curves with rational 3-torsion; see Cohen and Pazuki [5] for an expository treatment.

The link to Equation (24) is explicit. From a nonzero rational point $(r:t:w)$ on Equation (26), set

**Equation (27).**

```math
u=\frac{4\alpha\beta rt}{w^2},
\qquad
v=-\frac{4\alpha\beta(\alpha r^3+\beta t^3)}{w^3}.
```

Writing $A=\alpha r^3$ and $B=\beta t^3$, the cubic says $A-B=\gamma w^3$. Consequently,

```math
v^2-u^3
=
\frac{16\alpha^2\beta^2(A-B)^2}{w^6}
=
16(\alpha\beta\gamma)^2
=
16N^2,
```

so $(u,v)$ lies on $E_N'$. The diagonal cubic has Jacobian isomorphic to $E_N'$. Equation (27) defines a degree-3 isogeny covering of $E_N'$; composing it with Equation (25) gives the degree-9 3-covering of $E_N$ used below.

### 10.2. How the coefficients $\alpha,\beta,\gamma$ are obtained

Multiplying one coefficient in Equation (26) by a rational cube can be absorbed by rescaling the corresponding coordinate. Thus only coefficient classes modulo rational cubes matter. Since $N$ already has all prime exponents reduced modulo 3, the finite coefficient search amounts to distributing its eleven prime-power blocks among $\alpha$, $\beta$, and $\gamma$, while keeping $\alpha\beta\gamma=N$.

Before symmetries are removed, there are at most

```math
3^{11}=177147
```

allocations. Each proposed cubic is first tested modulo powers of small primes and over the real numbers. If it has no solution in one of these local tests, it cannot have a rational point and is discarded. Passing every local test is only a necessary condition, not a proof of rational solubility.

For this construction, the filtering left nine classes and, up to permutation, two coefficient triples. The more balanced surviving choice was

**Equation (28).**

```math
\begin{aligned}
\alpha&=13\cdot43\cdot181=101179,\\
\beta&=2^2\cdot7^2\cdot37\cdot73\cdot337=178406452,\\
\gamma&=59\cdot241\cdot12589=179002991.
\end{aligned}
```

These values are therefore not three unrelated constants. They are a particular locally admissible partition of the already determined integer $N$.

### 10.3. Why a 6-descent was used to find $r,t,w$

After Equation (28), the remaining problem was concrete: find a rational projective point $(r:t:w)$ on the selected diagonal cubic. A bounded direct search tests primitive triples only up to a chosen height. Even with congruence sieving, its search region grows rapidly, and failure below a bound says nothing about points above that bound. The point needed here was not found by the direct searches that were attempted.

A higher descent changes the coordinates in which the point is sought. In accessible terms, a covering of degree $n$ is another genus-one curve $C$, together with an explicit map $C\to E$, which becomes equivalent over an algebraic closure to the multiplication by $n$ map on the elliptic curve. A descent of degree $n$ produces a finite list of such coverings that can contain the rational points of interest. This covering viewpoint is classical [4]. The advantage is not that the point ceases to be arithmetically difficult, but that its coordinates on a suitable covering can be far smaller.

Fisher explains the height principle behind this strategy: a covering of degree $n$, represented by a genus-one model of degree $n$ with small coefficients, is expected to represent an elliptic-curve point of logarithmic height $h$ by a point of height roughly $h/(2n)$, up to an uncontrolled additive constant [8, Section 1]. This is a heuristic guide, not a theorem guaranteeing a small point on every model. For $n=6$, it suggests a reduction from about $h$ to about $h/12$ in favorable coordinates.

The composite of the maps in Equations (27) and (25) is the fixed 3-covering of $E_N$. A 2-descent computation in PARI/GP [11] supplied three basic 2-covering classes, hence seven nonzero combinations. Because 2 and 3 are coprime, each 2-covering can be combined with this fixed 3-covering to form a 6-covering. Fisher gives the explicit construction used by Magma's `SixDescent` [8, Sections 2 and 6]; Magma itself is described in [1], and the broader algorithmic framework for explicit descent is developed in [6].

A degree-6 genus-one normal curve lies in projective 5-space, so it has six homogeneous coordinates. Its homogeneous ideal is generated by

```math
\frac{6(6-3)}{2}=9
```

quadratic equations. This is why each 6-covering in the computation appears as nine quadrics in six variables, rather than as one equation in two variables; see Fisher [8, Section 6.1]. Related minimisation and reduction methods for low-degree coverings are developed in [7].

Seven such models were generated. The search on each model used the following reductions.

1. Congruences modulo powers of small primes removed residue classes that could not satisfy all nine quadrics.
2. Lifting refined the residue classes to higher prime powers.
3. The surviving linear congruence conditions were encoded as integer lattices.
4. Hermite normal form gave a controlled basis for each lattice, and the LLL algorithm replaced it by shorter, more nearly orthogonal vectors, making small-vector enumeration practical [9].
5. Every enumerated vector was substituted into all nine quadrics using exact integer arithmetic.

The computation tested 266146500 selected candidate vectors across the first six models, with possible repetitions, without finding a point. The seventh model produced

**Equation (29).**

```math
Q=(-12821,1132,13144,-2219,-577,-568).
```

The map from this 6-covering to the selected diagonal cubic is given by three quadratic forms. Evaluating them at $Q$ gives

```text
(393437885815825436194,
 7261403329958574230,
 32409509997699678466).
```

Their common divisor is 1137038. Dividing it out gives the primitive integer point

**Equation (30).**

```math
(r,t,w)
=
(346019997410663,6386245077085,28503453708407).
```

Substitution verifies $\alpha r^3-\beta t^3=\gamma w^3$. Thus the 6-descent search supplies exactly the rational point required on the 3-covering, and the explicit maps above carry it first to $E_N'$ and then to the integral Mordell curve $E_N$.

---

[Back to Part I](README.md) · [Continue to Part III: Exact construction and proof](exact-construction-and-proof.md)
