# Rational Diophantine Sextuples with Square Denominators and a Fixed Common Triple

## An affirmative answer to Dujella’s Problem 3.12

**Author:** Natanael Wildner Fraga  
**Publication date:** 8 December 2026  
**Status:** Complete solution  
**Field:** Number theory, rational Diophantine tuples, elliptic curves

## Abstract

We construct an explicit infinite sequence of rational Diophantine sextuples such that every element has a square denominator in lowest terms and any two distinct sextuples intersect in exactly the same fixed triple. This gives an affirmative answer to Problem 3.12 in Dujella’s list of open problems. The construction uses a rational elliptic curve with a specified point of order three and a specified point of infinite order. The sextuples are obtained from odd multiples of the latter point and their translates by the former. The decisive arithmetic input is an explicit initial triple with square denominators whose first two reduced numerators are coprime. A valuation argument then forces every common extension of these two entries to have a square denominator. We prove all fifteen square conditions, exclude every possible degeneration, and establish the exact pairwise intersections for all positive indices. Infinite order is proved directly by repeated duplication and valuations at two. The argument requires neither a computation of the rank nor any conjectural hypothesis. A rational recurrence and a certificate using exact integer arithmetic make the construction reproducible.

**Keywords:** rational Diophantine sextuples; square denominators; common triples; elliptic curves; rational points.

**Supplementary material.**

- [Appendix A: exact arithmetic certificates](#appendix-a-exact-arithmetic-certificates).
- [Appendices B–D](appendices-b-d.md): rational models for seeds, real distribution, and general criteria.
- [Appendices E–F](appendices-e-f.md): finiteness theorems, a family with three integer indices, and the exact rank.
- [Appendices G–H](appendices-g-h.md): uniqueness of the S3 subtriple and sufficient conditions for positive families.
- [Appendix I](appendix-i.md): complete classification of a specified positive subfamily.

## 1. The problem and the main result

A rational Diophantine sextuple is a set of six distinct nonzero rational numbers such that the product of any two distinct elements, increased by one, is a rational square. Zero is allowed as a square value. A rational number has a square denominator if its positive denominator in lowest terms is a perfect square.

Problem 3.12 in the version of Dujella’s list dated 8 December 2026 asks whether there are infinitely many pairs of rational Diophantine sextuples sharing a common triple and having square denominators for all their elements. There is no positivity requirement: the examples accompanying the problem have mixed signs.

**Theorem 1.** Define

```math
\begin{aligned}
a&=-\frac{526592}{345^2},\\
b&=-\frac{12167}{132^2},\\
c&=\frac{839673}{2530^2},
\end{aligned}
```

and put $\mathcal{T}=\lbrace a,b,c\rbrace$. There is an explicit sequence of rational Diophantine sextuples $\mathcal{A}_n$, indexed by positive integers, such that every element has a square denominator in lowest terms and

```math
\mathcal{A}_n\cap\mathcal{A}_m=\mathcal{T}
\qquad(n\ne m).
```

The sequence is defined in Section 3. Every positive index is admissible. In particular, the pairs consisting of $\mathcal{A}_1$ and $\mathcal{A}_n$, for $n\ge2$, answer Problem 3.12 affirmatively. The theorem gives a stronger conclusion because the common triple is fixed throughout an infinite family and every pairwise intersection is exactly that triple.

Once the three displayed rational numbers are given, the proof uses rational arithmetic, prime valuations, and the chord and tangent law on a nonsingular cubic. The way in which the initial triple was found plays no role in the proof.

## 2. The initial triple and two distinguished points

The fractions defining $a,b,c$ are in lowest terms. Direct calculation gives

```math
\begin{aligned}
ab+1&=\left(\frac{91}{45}\right)^2,\\
ac+1&=\left(\frac{8567}{13225}\right)^2,\\
bc+1&=\left(\frac{4613}{4840}\right)^2.
\end{aligned}
```

Choose signed square roots as follows:

```math
\begin{aligned}
r&=-\frac{91}{45},\\
s&=\frac{8567}{13225},\\
t&=-\frac{4613}{4840}.
\end{aligned}
```

They satisfy the identity

```math
rs+rt+st=0.
```

Set

```math
\begin{aligned}
q&=abc=\frac{2114732}{5218125},\\
\sigma&=rst=\frac{3596280961}{2880405000},
\end{aligned}
```

and

```math
\begin{aligned}
\alpha&=ab+ac+bc,\\
\beta&=abc(a+b+c),\\
\gamma&=q^2.
\end{aligned}
```

Consider the elliptic curve $E$ defined by $y^2=f(x)$, where

```math
\begin{aligned}
f(x)&=(x+ab)(x+ac)(x+bc)\\
&=x^3+\alpha x^2+\beta x+\gamma.
\end{aligned}
```

Its three roots are distinct because $a,b,c$ are distinct and nonzero. Thus $E$ is nonsingular. Write $O$ for its point at infinity, which is the identity for the group law. The two rational points used throughout are

```math
\begin{aligned}
P&=(0,q),\\
S&=(1,\sigma).
\end{aligned}
```

### 2.1. The point S has order exactly three

The identity $rs+rt+st=0$ gives

```math
\begin{aligned}
f'(1)&=r^2s^2+r^2t^2+s^2t^2\\
&=-2rst(r+s+t).
\end{aligned}
```

Indeed, the second equality follows by expanding the square of $rs+rt+st$. Since $\sigma\ne0$, the tangent at $S$ has slope $m=-(r+s+t)$. Moreover,

```math
\begin{aligned}
m^2&=r^2+s^2+t^2\\
&=3+\alpha.
\end{aligned}
```

The duplication formula therefore gives

```math
\begin{aligned}
x(2S)&=m^2-\alpha-2=1,\\
y(2S)&=-\sigma.
\end{aligned}
```

Consequently $2S=-S$, so $3S=O$. As $S\ne O$, the order of $S$ is exactly three.

### 2.2. The point P has infinite order

For a nonzero rational number $z$, let $v_2(z)$ denote the exponent of two in its prime factorization. For example, $v_2(3/8)=-3$. The initial triple satisfies

```math
\begin{aligned}
v_2(a)&=8,\\
v_2(b)&=-4,\\
v_2(c)&=-2.
\end{aligned}
```

It follows that

```math
\begin{aligned}
v_2(\alpha)&=-6,\\
v_2(\beta)&=-2,\\
v_2(\gamma)&=4.
\end{aligned}
```

For the first equality, $bc$ has valuation $-6$, strictly smaller than the valuations of $ab$ and $ac$. For the second, use $v_2(q)=2$ and $v_2(a+b+c)=-4$. The third follows from $\gamma=q^2$.

Make the change of coordinates

```math
X=64x,\qquad Y=512y.
```

The new equation is $Y^2=g(X)$, where

```math
\begin{aligned}
g(X)&=X^3+AX^2\\
&\quad+BX+C,
\end{aligned}
```

with

```math
\begin{aligned}
A&=64\alpha,\\
B&=4096\beta,\\
C&=262144\gamma.
\end{aligned}
```

Their valuations are $0,10,22$, respectively. In particular, these coefficients are integral at two.

**Duplication observation.** On a curve of this form with coefficients integral at two, a rational point $Q$ satisfying $v_2(X(Q))=m\lt0$ also satisfies

```math
v_2(X(2Q))=m-2.
```

To prove this, abbreviate $X=X(Q)$ and write the duplication formula as

```math
X(2Q)=\frac{N(X)}{4g(X)},
```

where

```math
\begin{aligned}
N(X)&=X^4-2BX^2-8CX\\
&\quad+B^2-4AC.
\end{aligned}
```

In $N(X)$, the term $X^4$ is the unique term of smallest valuation, namely $4m$. In $g(X)$, the term $X^3$ is the unique term of smallest valuation, namely $3m$. Thus $g(X)\ne0$, the doubling is defined and finite, and

```math
\begin{aligned}
v_2(X(2Q))
&=4m-(2+3m)\\
&=m-2.
\end{aligned}
```

It remains to find a multiple of $P$ to which the observation applies. The tangent at $P$ has slope $(a+b+c)/2$, so

```math
x(2P)=\frac{(a+b+c)^2}{4}-\alpha.
```

The two terms on the right have valuations $-10$ and $-6$. Therefore

```math
\begin{aligned}
v_2(x(2P))&=-10,\\
v_2(X(2P))&=-4.
\end{aligned}
```

The points $2P,4P,8P,\ldots$ consequently have distinct scaled abscissas, with valuations $-4,-6,-8,\ldots$. Hence $P$ has infinite order.

We shall repeatedly use the following consequence: whenever $k$ is a nonzero integer and $j$ is an integer, the point $kP+jS$ is not torsion. Otherwise $kP$ would be torsion, contrary to the infinite order of $P$.

## 3. The family

For every integer $n\ge1$, define

```math
T_n=(2n+1)P,
```

and, for $j\in\lbrace-1,0,1\rbrace$, put

```math
d_{n,j}=\frac{x(T_n+jS)}{q}.
```

Let

```math
\mathcal{D}_n
=\lbrace d_{n,-1},d_{n,0},d_{n,1}\rbrace.
```

The family in Theorem 1 is

```math
\mathcal{A}_n=\mathcal{T}\cup\mathcal{D}_n.
```

All these quantities are rational. Every point $T_n+jS$ is not torsion, and in particular is different from $O$, so each abscissa is defined. We will prove that the six entries are nonzero and distinct in Section 6.

## 4. The fifteen square conditions

### 4.1. Two identities from a line

Suppose a nonvertical rational line $y=mx+h$ intersects $E$ in $U,V,-(U+V)$, counted with multiplicity. Since $f$ is monic of degree three,

```math
\begin{aligned}
&f(x)-(mx+h)^2\\
&\quad=(x-x(U))(x-x(V))\\
&\qquad\cdot(x-x(U+V)).
\end{aligned}
```

Evaluation at any root $e$ of $f$ yields the first identity.

**Identity (1).**

```math
\begin{aligned}
&(x(U)-e)(x(V)-e)\\
&\qquad\cdot(x(U+V)-e)\\
&\quad=(me+h)^2.
\end{aligned}
```

Evaluation at $x=0$ yields the second identity.

**Identity (2).**

```math
\begin{aligned}
&x(U)x(V)x(U+V)+q^2\\
&\quad=h^2.
\end{aligned}
```

These identities include a tangent line, for which $U=V$. Below they are applied only when the line is defined and all quantities used as divisors are nonzero.

### 4.2. The nine products between the initial and new entries

Fix $n\ge1$ and $j\in\lbrace-1,0,1\rbrace$, and set

```math
\begin{aligned}
V&=nP-jS,\\
W&=P+2V.
\end{aligned}
```

Since $3S=O$, we have $W=T_n+jS$. The points $V$, $2V$, and $W$ are all not torsion.

Apply Identity (1) to the tangent at $V$. For each $e\in\lbrace-ab,-ac,-bc\rbrace$, it follows that

```math
(x(V)-e)^2(x(2V)-e)
```

is a rational square. Neither factor is zero: a point whose abscissa is a root of $f$ has order two. Dividing by $(x(V)-e)^2$ therefore shows that $x(2V)-e$ is a nonzero rational square.

Next apply Identity (1) to the line through $P$ and $2V$. This line is well defined and nonvertical. Indeed, $2V=\pm P$ would make an odd nonzero multiple of $P$ torsion. The identity shows that

```math
(-e)(x(2V)-e)(x(W)-e)
```

is a nonzero rational square. Dividing by the known square $x(2V)-e$ and then by $(-e)^2$ proves that

```math
\frac{x(W)-e}{-e}
```

is a nonzero rational square. The roots $-bc,-ac,-ab$ give, respectively,

```math
\begin{aligned}
\frac{x(W)+bc}{bc}&=1+ad_{n,j},\\
\frac{x(W)+ac}{ac}&=1+bd_{n,j},\\
\frac{x(W)+ab}{ab}&=1+cd_{n,j}.
\end{aligned}
```

This proves all nine square conditions between $\mathcal{T}$ and $\mathcal{D}_n$.

### 4.3. The three products among the new entries

Apply Identity (2) to the following pairs:

```math
\begin{aligned}
(U,V)&=(T_n,S),\\
(U,V)&=(T_n,-S),\\
(U,V)&=(T_n-S,-S).
\end{aligned}
```

Their sums are $T_n+S$,
$T_n-S$,
and $T_n+S$, respectively, because $-2S=S$.
In each case the line is nonvertical: its variable point is not torsion, whereas $S$ and $-S$ have order three.

As $x(S)=x(-S)=1$, dividing Identity (2) by $q^2$ proves that all three numbers

```math
\begin{aligned}
1+d_{n,0}d_{n,1},\\
1+d_{n,0}d_{n,-1},\\
1+d_{n,-1}d_{n,1}
\end{aligned}
```

are rational squares. Together with the three identities for $a,b,c$ in Section 2, this establishes all fifteen square conditions.

## 5. Square denominators

The following elementary observation is the arithmetic reason the construction has the required denominators.

**Lemma 2.** Let $u,v$ be nonzero rational numbers with square denominators in lowest terms and coprime reduced numerators. If both $uz+1$ and $vz+1$ are rational squares, then $z$ has a square denominator in lowest terms.

**Proof.** If the denominator of $z$ were not a square, some prime $p$ would satisfy $v_p(z)\lt0$, with this valuation odd.
Here $v_p$ denotes the usual prime valuation.
Coprimality of the numerators implies that at least one of $u,v$, say $u$, satisfies $v_p(u)\le0$.
This valuation is even because the reduced denominator of $u$ is a square.
Consequently $v_p(uz)$ is negative and odd, and

```math
\begin{aligned}
v_p(uz+1)&=v_p(uz)\\
&=v_p(u)+v_p(z).
\end{aligned}
```

This is impossible for a rational square. No prime can therefore occur to an odd exponent in the denominator of $z$. The argument also applies when $p=2$.

For the initial triple,

```math
\begin{aligned}
526592&=2^8\cdot11^2\cdot17,\\
12167&=23^3.
\end{aligned}
```

Thus the reduced numerators of $a,b$ are coprime.
Section 4 shows that each $d_{n,j}$ is a common extension of $a,b$.
Lemma 2 proves that every $d_{n,j}$ has a square denominator.
The same property already holds for $a,b,c$.

## 6. Nondegeneracy and exact intersections

We now show that each set $\mathcal{A}_n$ has six distinct nonzero elements and that no new entry occurs for two different indices.

### 6.1. No new entry is zero

The only points of $E$ with abscissa zero are $P$ and $-P$. If $d_{n,j}=0$, then

```math
(2n+1)P+jS=\pm P.
```

According to the sign, either $2nP$ or $(2n+2)P$ would be torsion. Both contradict the infinite order of $P$ because $n\ge1$.

### 6.2. No new entry equals an initial entry

If $d_{n,j}=a$, then the condition $1+ad_{n,j}$ being a square would force $1+a^2$ to be a square. The same reasoning applies to $b$ and $c$.

The denominators of the initial entries are prime to $37$, and their residues are

```math
\begin{aligned}
a&\equiv2\quad(\mathrm{mod}\,37),\\
b&\equiv-2\quad(\mathrm{mod}\,37),\\
c&\equiv13\quad(\mathrm{mod}\,37).
\end{aligned}
```

Therefore the residues of $1+a^2$, $1+b^2$, and $1+c^2$ are $5,5,22$, respectively. The two nonzero residues are nonsquares, since

```math
\begin{aligned}
5^{18}&\equiv-1\quad(\mathrm{mod}\,37),\\
22^{18}&\equiv-1\quad(\mathrm{mod}\,37).
\end{aligned}
```

A rational square whose valuation at $37$ is zero must reduce to a square modulo $37$. Hence none of $1+a^2$, $1+b^2$, or $1+c^2$ is a rational square. No new entry can equal any initial entry.

### 6.3. The new entries are distinct across all indices

Two finite points of $E$ have the same abscissa precisely when they are equal or opposite. An equality $d_{n,j}=d_{m,k}$ would therefore give

```math
\begin{aligned}
&(2n+1)P+jS\\
&\quad=\pm\bigl((2m+1)P+kS\bigr).
\end{aligned}
```

For the positive sign, $2(n-m)P$ would be torsion, forcing $n=m$. We would then have $(j-k)S=O$. Since $S$ has order three and $j,k\in\lbrace-1,0,1\rbrace$, this forces $j=k$.

For the negative sign, $2(n+m+1)P$ would be torsion. This is impossible because $n,m\ge1$.

Thus all the new entries are distinct, both within each set and between different indices. Combining Sections 4–6 gives

```math
\begin{aligned}
\lvert\mathcal{A}_n\rvert&=6,\\
0&\notin\mathcal{A}_n,
\end{aligned}
```

and

```math
\mathcal{A}_n\cap\mathcal{A}_m=\mathcal{T}
\qquad(n\ne m).
```

Every denominator is a square and all fifteen required products, increased by one, are squares. This proves Theorem 1 for every positive index, with no exceptional cases.

### A selection argument for the common triple

The [formal proof](../lean/std/Dujella312.lean) uses the same $a,b,c$ and chooses the three remaining entries by finite avoidance. Successive doublings give abscissas distinguished by their $2$-adic valuations after a fixed scaling. For each admissible abscissa $x$, the two secants through the point of abscissa $1$ and the points $(x,\pm y)$ give the two companion abscissas. The quadratic relation for a secant excludes only finitely many $x$ for each prescribed companion value. After division by $abc$ we can therefore avoid the initial triple and all entries added at earlier stages. This gives the intersections in `Sext.problem_3_12` and `Sext.infinite_pairs`.

There is also a short denominator argument. If $az+1=r^2$ and $bz+1=t^2$, then

```math
526592z=345^2-(345r)^2,\qquad 12167z=132^2-(132t)^2.
```

Both right sides have square denominators in lowest terms. Since $223543\cdot12167-5165\cdot526592=1$, the least common multiple of these two denominators is the reduced denominator of $z$. It too is a square.

## 7. A rational recurrence and an explicit example

The family can be calculated without specialized software for elliptic curves. Define

```math
\begin{aligned}
u&=\frac{(a+b+c)^2}{4}-\alpha,\\
v&=-q-\frac{a+b+c}{2}u.
\end{aligned}
```

Then $(u,v)=2P$. Their exact values are

```math
u=\frac{18579217}{4875264},
```

```math
v=\frac{511463739824705491}{56170939207680000}.
```

Start with $x_0=0$ and $y_0=q$. For $n\ge0$, use

```math
\lambda_n=\frac{y_n-v}{x_n-u},
```

```math
x_{n+1}=\lambda_n^2-\alpha-x_n-u,
```

```math
y_{n+1}=-y_n+\lambda_n(x_n-x_{n+1}).
```

Induction using the addition law gives

```math
(x_n,y_n)=(2n+1)P.
```

For $n\ge1$, the new entries are

```math
d_{n,0}=\frac{x_n}{q},
```

```math
\begin{aligned}
qd_{n,1}
&=\left(\frac{y_n-\sigma}{x_n-1}\right)^2\\
&\quad-\alpha-x_n-1,
\end{aligned}
```

and

```math
\begin{aligned}
qd_{n,-1}
&=\left(\frac{y_n+\sigma}{x_n-1}\right)^2\\
&\quad-\alpha-x_n-1.
\end{aligned}
```

There is no division by zero in these recurrences.
An equality $x_n=u$ would give $(2n+1)P=\pm2P$, which is impossible for $n\ge0$.
An equality $x_n=1$ would give $(2n+1)P=\pm S$, also impossible.
Both statements follow from the infinite order of $P$.

### 7.1. The first sextuple

For $n=1$, the three entries added to $\mathcal{T}$ are

```math
\begin{gathered}
d_{1,-1}=\\
\frac{68843771087980887666697775625}
{678652170127684^2},
\end{gathered}
```

```math
\begin{gathered}
d_{1,0}=\\
-\frac{65467358697562302848}
{5109284675^2},
\end{gathered}
```

```math
\begin{gathered}
d_{1,1}=\\
-\frac{1128966372666982221151968629375}
{446810666642916^2}.
\end{gathered}
```

All the displayed fractions are in lowest terms. The next sextuple is obtained from $5P$, and the same recurrence produces every subsequent member.

### 7.2. Exact certificate

The first two sextuples and the recurrence can be reproduced by the exact certificate described in Appendix A.1. Its finite checks establish the numerical identities and examples; the proof of infinitude is the argument in Sections 2–6.

## 8. Relation to earlier work and scope

The elliptic construction using a point of order three and odd multiples of $P$ is due to Dujella, Kazalicki, Mikić, and Szikszai (2017). Their construction produces infinitely many rational Diophantine sextuples from an appropriate triple. The proof above gives a direct account of the part of that construction needed here, including its nondegeneracy for the specified points.

Dujella, Kazalicki, and Petričević (2019) proved that there are infinitely many rational Diophantine sextuples whose denominators are perfect squares in lowest terms. That existence theorem does not itself require a common triple. For Problem 3.12, the additional arithmetic ingredient here is the explicit triple in Section 2: its square denominators and coprime first two numerators allow Lemma 2 to apply uniformly to the entire elliptic family. Section 6 then proves the stronger assertion of exact pairwise intersection.

The result concerns the rational problem as stated by Dujella, with mixed signs permitted. It does not assert the existence of an entirely positive family with the same denominator and intersection properties. No rank calculation, theorem classifying rational torsion, or conjecture is needed for Theorem 1.

### References

- A. Dujella. *Open problems on Diophantine m-tuples and elliptic curves*. Version dated 8 December 2026, Problem 3.12, printed page 10. [Problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf).
- A. Dujella, M. Kazalicki, M. Mikić, and M. Szikszai. *There are infinitely many rational Diophantine sextuples*. International Mathematics Research Notices 2017, no. 2 (2017), 490–508. DOI: 10.1093/imrn/rnv376. [Published article](https://doi.org/10.1093/imrn/rnv376). [Preprint](https://arxiv.org/abs/1507.00569).
- A. Dujella, M. Kazalicki, and V. Petričević. *Rational Diophantine sextuples with square denominators*. Journal of Number Theory 205 (2019), 340–346. DOI: 10.1016/j.jnt.2019.06.006. [Published article](https://doi.org/10.1016/j.jnt.2019.06.006). [Preprint](https://arxiv.org/abs/1903.02805).

## Appendix A. Exact arithmetic certificates

Four independent Python programs accompany the paper. Each requires Python 3.8 or later, uses only the standard library, and performs exact integer, rational, or modular arithmetic. Assertions are part of the certificates, so the interpreter must be run without the optimization options that disable them. The programs require no external data files.

The certificates verify explicit arithmetic. The arguments connecting those computations to infinitude, independence, rank bounds, and completeness are supplied in the corresponding proofs.

### A.1. The main construction

[verify_problem_3_12.py](verify_problem_3_12.py)

This program checks the initial triple, its signed roots, the point of order three, and the valuation data used to prove that the other distinguished point has infinite order. It reproduces the first two sextuples, checks the recurrence against the group law, verifies every application of the two line identities, and tests all fifteen square conditions for each example. It also checks the square reduced denominators, the displayed fractions in lowest terms, and the exact common triple. The main proof in Sections 2–6 establishes these properties for every positive index.

### A.2. The supplementary identities and examples

[verify_supplementary.py](verify_supplementary.py)

This program checks the rational reconstruction of the seed in Appendix B, the real interval and translated endpoint values used in Appendix C, and the additional points, square-class matrix, and explicit second example in Appendix F. It constructs the eight polynomials in Appendix G from their defining rational formulas, checks the exact divisions, and verifies the absence of roots in the indicated finite fields. It also checks the elementary local congruences and the discriminant of the polynomial of degree eight used in Appendix I. Its calculations use only exact arithmetic and do not presume that any displayed set of rational points is a complete group basis.

### A.3. The rank bound

[verify_rank.py](verify_rank.py)

This program checks the integral model in Appendix F.5, its prime factorizations, the local characters, and the ranks of the binary matrices. It enumerates the thirty-two classes surviving the necessary conditions on the first curve and the single surviving class on its companion. The descent argument gives a rank upper bound of three. Combined with the independent points of Appendix F.2, it proves rank exactly three, without asserting saturation of their subgroup.

### A.4. The classification of the positive subfamily

[verify_positive_subfamily.py](verify_positive_subfamily.py)

This program checks the calculations modulo 121 in Appendix I.6: good ordinary reduction of the three elliptic factors, the residue disks and both analytic sheets, the required units, the control values for logarithms and heights, and every coefficient in the table of reduced quadratics. It calculates the division-polynomial coordinates both recursively and by four successive projective duplications, and compares the results before using them. It then checks the common roots and the nonvanishing derivatives required by Hensel’s lemma. The uniform analytic degree bound in Appendix I.6.4 and the uniqueness argument in Appendix I.6.5 are the reasons these finite calculations determine the complete rational-point set of the specified curve.

### A.5. Running the certificates

From the directory containing this paper, run:

```text
python verify_problem_3_12.py
python verify_supplementary.py
python verify_rank.py
python verify_positive_subfamily.py
```

Each program can also be run separately. Successful completion means that every asserted arithmetic identity in that certificate has passed. The standard-library functions used include rational fractions, integer square roots, modular inverses, finite iteration, and cached polynomial recurrences; no approximate arithmetic enters the certificates.
