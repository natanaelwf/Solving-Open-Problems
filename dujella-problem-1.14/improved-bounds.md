# A polynomial height estimate and a bound of 99 for cubic parameters

## Proof of [Theorem 1.4](README.md) on polynomial Diophantine tuples

Let $n\in\mathbb Z[X]$ be nonzero, let $d=\deg n$, and let $S$ be a finite set of nonzero elements of $\mathbb Z[X]$. Suppose $pq+n$ is a square in $\mathbb Z[X]$ for all distinct $p,q\in S$. The square root may be zero. As in Definition 1.1, condition (ND) excludes a common polynomial scaling, meaning that there is no nonzero $g\in\mathbb Z[X]$ such that all entries are integer multiples of $g$ and $n$ is an integer multiple of $g^2$.

**Theorem.** Under (ND), for $d\ge1$,

```math
\#S\le \binom{2d+2}{d+1}+2^{d+1}(d+1)+3d^2+3d+13 .
```

For $d=0$ the bound is 12. For $d=3$ it improves to **99**. In every odd degree, (ND) is automatic.

The key step is a polynomial estimate for simultaneous square conditions. It avoids specialization at large integers. We first control the large degrees and then count the remaining elements.

### A differential estimate for a fourth element

Work over $\mathbb C[X]$ and write $E f=Xf'$ and

```math
W(f,g)=(Ef)g-f(Eg).
```

For nonzero $f,g$ of unequal degrees, $W(f,g)$ is nonzero of degree $\deg f+\deg g$. The leading coefficient is the product of the leading coefficients times the difference of the degrees.

**Lemma.** Suppose $a,b,c,x$ are nonzero and their degrees are $A,B,C_0,D$ respectively, with $A<B<C_0$ and $D>d$. Suppose

```math
r^2=ax+n,\qquad s^2=bx+n,\qquad t^2=cx+n .
```

Then

```math
D\le3A+3B+5C_0+4d .
```

**Proof.** All three roots are nonzero and $2\deg r=A+D$, with analogous identities for $s,t$. Define

```math
\begin{aligned}
P(a,r)&=2aEr-(Ea)r,\\
u&=P(a,r)ct-arP(c,t),\\
v&=P(b,s)ct-bsP(c,t).
\end{aligned}
```

The product rule and $cr^2-at^2=(c-a)n$ give

```math
urt=W((c-a)n,at^2).
```

The degrees of the two arguments are $C_0+d$ and $A+C_0+D$. They are unequal. Thus $u\ne0$, and the analogous calculation gives $v\ne0$. Writing $U=\deg u$ and $V=\deg v$ gives

```math
2U=A+3C_0+2d,\qquad 2V=B+3C_0+2d.
```

Set $M(a,u)=2aEu-3(Ea)u$ and $K=bM(a,u)v-aM(b,v)u$. A second product rule identity gives

```math
W(u^2 b^3,v^2 a^3)=a^2 b^2 u v K.
```

The degrees of the two arguments on the left differ by $2(B-A)$, so $K\ne0$ and $\deg K=A+B+U+V$.

The choice of the coefficient 3 ensures that $t$ divides $K$. Indeed,

```math
\begin{aligned}
M(a,u)={}&t\big[2acE(P(a,r))+(3aEc-3cEa)P(a,r)\big]\\
&-2a^2rE(P(c,t)).
\end{aligned}
```

Reduce this expression and its counterpart for $b,s$ modulo $t$. Since $u\equiv-arP(c,t)$ and $v\equiv-bsP(c,t)$, the remaining terms cancel in $K$. Consequently

```math
C_0+D=2\deg t\le2\deg K=3A+3B+6C_0+4d,
```

which proves the lemma. Every identity here is polynomial, including at zeros of the anchors.

### Degree growth

For three entries $a,c,x$ of degrees $d<A\le C_0\le D$, let $r^2=ac+n$, $s^2=ax+n$, $t^2=cx+n$. Put

```math
H=2acx+n(a+c+x),\qquad R(a)=(x-c-a)^2-4(ac+n).
```

The factorization underlying the gap principle is

```math
(H+2rst)(H-2rst)=n^2 R(a).
```

This is the polynomial form of the conjugate-product calculation in Dujella's gap argument. Here $\deg H=A+C_0+D$ since $A>d$. When $R(a)\ne0$ both factors are nonzero and at least one has degree at least $\deg H$, by addition. Since $\deg R(a)\le2D$, we get

```math
A+C_0\le D+2d.
```

Order any set of entries of degrees strictly above $2d$ by nondecreasing degree, retaining ties. Write these degrees as $m_i$ starting at $i=1$, and set $z_i=m_i-2d>0$. For each $i\ge5$ take $c,x$ at positions $i-1,i$. Among the three entries immediately before them at least one satisfies $R(a)\ne0$, since $R$ is monic quadratic in its argument. The preceding inequality forces $m_i>m_{i-1}$. Now every earlier entry has $R(a)\ne0$, because the term $x^2$ has strictly larger degree than every competing term. Taking position $i-2$ yields

```math
z_i\ge z_{i-1}+z_{i-2}\qquad (i\ge5).
```

In particular $z_5\ge2z_1$ and $z_6\ge3z_1$. The entries at positions $1,5,6$ have strictly increasing degrees. The differential estimate applied to any later position gives

```math
z_i\le 3z_1+3z_5+5z_6+24d.
```

If all degrees exceed $3d$ then $z_1>d$. A twelfth entry would satisfy $z_{12}\ge13z_6+8z_5$, and therefore $24d\ge8z_6+5z_5-3z_1\ge31z_1$, a contradiction. Thus **at most eleven entries have degree above $3d$**.

For $d\le4$ there are at most thirteen entries of degree above $2d$. Indeed, a fourteenth entry would require $z_{14}\ge34z_6+21z_5$, giving $24d\ge29z_6+18z_5-3z_1\ge120z_1$, which is impossible since $z_1\ge1$.

### Low degrees

For $d\ge1$ we use complex coefficients for the polynomial square tests. In the square test below one may replace the degree limit $d$ by any $m$ bounding the degrees of the entries under consideration, provided $\deg n\le2m$.

#### A square test linear in the coefficients

Let $V_j$ denote the space of polynomials of degree at most $j$, including zero. For $f\in V_{2d}$ consider the linear operator on $V_d$ with values in $V_{3d}$ given by

```math
L_f(r)=2fr'-f'r.
```

If $f=s^2\ne0$ then $s$ belongs to its kernel. If $f=0$ the entire space does. Conversely, $L_f(r)=0$ with $r\ne0$ implies $(f/r^2)'=0$, hence $f$ is a complex constant times $r^2$ and is a square. In particular, if $f_0$ is a nonsquare we can choose a linear map $B:V_{3d}\to V_d$ such that $BL_{f_0}=I$. Then

```math
D(f)=\det(BL_f)
```

has degree at most $d+1$ in the coefficients of $f$, vanishes on squares and equals 1 at $f_0$.

Consider the entries $p$ with $\deg p\le d$ and $p^2+n$ nonsquare. For each such $p$, choose the preceding determinant at $f_0=p^2+n$ and evaluate it on $pq+n$, with $q\in V_d$ variable. The resulting polynomials in the $d+1$ coordinates of $q$ have an identity evaluation matrix on the selected entries. They are linearly independent, giving at most $\binom{2d+2}{d+1}$ entries.

#### Exceptional entries

Suppose $p^2+n=r^2$ and $\deg p\le d$. We can write

```math
n=fg,\qquad 2p=zf-z^{-1}g
```

for a monic divisor $f$ of $n$ and a nonzero scalar $z$, by normalizing $r+p$. We reserve entries with $p^2$ proportional to $n$ for the next paragraph. Among the other exceptional entries, assume the set is nonempty and fix one member $b$. Then $n+b^2\ne0$, and $f,g$ cannot be proportional in a representation of an entry under consideration. For every such entry, including $p=b$, the polynomial

```math
H_z=bfz^2+2nz-bg=2z(bp+n)
```

is a square. To see that some specialization of $H_z$ is a nonsquare, write $H_z=Pz^2+Qz+R$. The discriminant $4n(n+b^2)$ is nonzero. If every specialization were a square, then at a generic complex $x$ each of the two distinct roots in $z$ of $H_z(x)=0$ would satisfy $\partial_X H_z(x)=0$. The second quadratic would be proportional to the first or zero. This implies $P'R-PR'=0$ identically, forcing $f/g$ to be constant, a contradiction. Apply the determinant above at a nonsquare specialization. Its restriction to $H_z$ has degree at most $2(d+1)$ in $z$, and is nonzero. This bounds the number of entries per divisor. The total number of monic divisors is at most $2^d$, by factoring over $\mathbb C$ with multiplicities.

If scalar entries occur, write $n=cg^2$ with $g$ a primitive integer polynomial and $c$ a nonzero integer. Each scalar entry is an integer multiple of $g$. These integral assertions follow by taking a primitive part and applying Gauss's lemma. By (ND) there is an entry $u$ not proportional to $g$. If there were three distinct scalar entries $\lambda_i g$, the pencil $n+\lambda gu$ would be square at the four distinct parameters $0,\lambda_1,\lambda_2,\lambda_3$ over $\mathbb C$.

Here is an elementary exclusion of that possibility. Suppose $P,Q$ are nonproportional and $P+\lambda_i Q=r_i^2$ at four distinct scalars. A common linear divisor of $P,Q$ divides every $r_i$, so its square divides both $P,Q$ by subtraction. Remove common squares until $P,Q$ are coprime. The $r_i$ are then pairwise coprime. The nonzero Wronskian $W=P'Q-PQ'$ satisfies

```math
(\lambda_j-\lambda_i)W=2r_i r_j(r_i'r_j-r_i r_j').
```

It follows that $\prod_i r_i$ divides $W$. On the other hand, $\deg W<2(\deg r_i+\deg r_j)$ for each pair. Adding this inequality for two complementary pairs contradicts the divisibility. Hence at most two scalar entries occur.

For cubic $n$ there are no scalar entries by parity. Replace $r$ by $-r$ if necessary so that the factor $r+p$ has degree at most one. Its monic normalization is 1 or $X-\alpha$ for a root $\alpha$ of $n$. There are at most four choices and at most eight entries per choice. The exceptional contribution is at most 32.

### The intermediate degrees

For a fixed degree $k>d$ the original Proposition 5.1 gives $2k-d+1$. One way to see the rank calculation is to reverse each degree-$k$ entry $p_i$ and choose a power-series square root $v_i$ of $X^k p_i(1/X)$. Write $j=2k-d>k$. The matrix

```math
M_{i\ell}=2v_i(0)v_\ell(0)[X^j](v_i v_\ell)
```

has rank at most $j+1$ by convolution. Its diagonal vanishes. For distinct indices $i,\ell$, the square identity gives

```math
(X^k r_{i\ell}(1/X))^2=(v_i v_\ell)^2+X^j X^d n(1/X).
```

Choose the sign of the reversed root to match the nonzero constant term of $v_i v_\ell$. Comparing through degree $j$ gives $M_{i\ell}=-\operatorname{lc}(n)$, since the reversed root has degree at most $k$. A matrix of order at least two with constant nonzero off-diagonal entries and zero diagonal is invertible in characteristic zero. The single-entry case is immediate.

Two entries of degrees $k,\ell$ with $k+\ell>d$ have $k+\ell$ even, by comparing the degree of their product plus $n$ with the degree of a square. In particular, throughout $d<k\le3d$ only one parity occurs. Pair the levels $d+1+2i,d+2+2i$ for $0\le i<d$. Each pair contributes at most $d+5+4i$ entries, using the larger possible bound. Their sum is $3d^2+3d$.

### The general estimate

For $d\ge1$ the four contributions are

```math
\binom{2d+2}{d+1},\qquad
2^{d+1}(d+1)+2,\qquad
3d^2+3d,\qquad 11.
```

This proves the asserted inequality. It implies the bounds in (1.2) and (1.3) of the original paper, since $d+1\le2^d$ and the new final constant 13 is smaller than 21.

For $d=0$, (ND) supplies a nonconstant entry $u$. If two distinct nonzero constants $a,b$ occurred, write $au+n=r^2$ and $bu+n=s^2$. Then $br^2-as^2=(b-a)n$ is a nonzero constant. Factoring over $\mathbb C$ forces $r,s$ to be constant, a contradiction. There is at most one constant entry. All nonconstant entries have degree above $3d=0$, giving the bound $1+11=12$.

### The cubic estimate

Assume $d=3$. There are at most thirteen entries of degree above six. For the others there are two cases.

**An entry of degree three occurs.** Every entry of positive degree must be of odd degree. For the entries of degree at most three, the determinant bound gives 70 nonexceptional entries. An exceptional entry must have degree at least two because otherwise $p^2+n$ would have odd degree three. Thus every exceptional entry under consideration has degree three. In $(r+p)(r-p)=n$ the two factor degrees sum to three and their maximum is at least three since their difference is $2p$. One is constant. The only monic divisor needed after the sign choice is 1, so the exceptional contribution is at most 8. Between degrees four and six only degree five is possible, contributing at most $2\cdot5-3+1=8$. Altogether the bound is

```math
70+8+8+13=99.
```

**No entry of degree three occurs.** Below degree four use the determinant estimate with $m=2$ since $3\le 2m$. This gives at most $\binom63=20$ nonexceptional entries. The four-divisor bound gives at most 32 exceptional entries. Degree four contributes at most 6 and degrees five and six together at most 10 by parity. Hence the bound in this case is $20+32+6+10+13=81$.

This proves the cubic assertion, including polynomials with multiple roots.

### Formal statements and the unrestricted problem

The declarations `D114.problem_1_14` and `D114.problem_1_14_cubic` in [`Dujella114.lean`](../lean/dujella-1-14/Dujella114.lean) state the results with all input conditions written out. The differential estimate is `D114.Height.extension`, and the growth argument is `D114.sequence_gap`. Theorem 1.2, Equation (1.3) and Corollary 1.3 of the original paper follow as `D114.theorem_1_2`, `D114.equation_1_3` and `D114.corollary_1_3`.

The general result retains (ND) in even degree. The formal statement `D114.proposition_7_1` proves the equivalence in Section 7 for every fixed even degree. In the reverse reduction, taking leading coefficients in $c p^2=r^2$ and cancelling the square of the leading coefficient of $p$ shows that the integer $c$ is itself an integer square. The positive and negative scalar entries can then be bounded separately. The equivalence leaves open the existence of an absolute bound for unrestricted integer tuples.

The earlier polynomial argument and the original proof of Theorem 1.2 are described in Natanael Wildner Fraga, *Degree-Uniform Bounds for Polynomial Diophantine Tuples*. The conjugate-product identity is related to Lemma 3 in Andrej Dujella, *On the size of Diophantine m-tuples*, Mathematical Proceedings of the Cambridge Philosophical Society 132 (2002), 23–33. This polynomial proof is independent of the integer large-element theorem in that paper.
