# 7. The obstruction for 3m ≥ p + 2

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

In this section $2m\le p-1$ and
$3m\ge p+2.$ Then
$m\ge3$ and
$p\ge7.$ Put
$k=m-2\ge1$ and
$ν=p-2m+1,$ so that
$2\leν\le m-1.$

## 7.1 A rational algebra

Let $\mathbb{V}$ be the rational vector space with basis
$x _ i,o _ i,y _ i,e _ i,f _ i$
$(i\ge0)$ and the following products of basis vectors. All products which are not listed are zero, and
$\binom{c}{h}=0$ for
$c\lt h$ or
$c\lt 0.$

**Equation (7.1).**

```math
\begin{aligned}
&x_0\cdot x_i=x_{i+1},\quad x_0\cdot y_i=y_{i+1}, \\
&x_0\cdot e_i=e_{i+1}, \\
&x_0\cdot f_i=f_{i+1}\quad(i\ge0), \\
&x_0\cdot o_i=o_{i+1}, \\
&x_i\cdot o_0=o_i\quad(i\ge1), \\
&e_i\cdot o_0=f_i\quad(i\ge0), \\
&y_j\cdot x_i=(-1)^{k-i}\binom{j-k-1}{k-i}\,e_{j-2k-1+i} \\
&(0\le i\le k), \\
&y_j\cdot o_i=(-1)^{k-i}\binom{j-k-1}{k-i}\,f_{j-2k-1+i} \\
&(1\le i\le k), \\
&y_j\cdot o_0=(-1)^k\binom{j-k-1}{k+1}\,f_{j-2k-2}.
\end{aligned}
```

In particular $x _ 0\cdot o _ 0=0,$
$e _ 0=y _ {k+1}\cdot x _ k,$ and
$L _ {y _ j}=0$ for
$j\le k.$ For
$v\in\mathbb{V}$ let
$v _ x(i),$
$v _ o(i)$ and so on be its coordinates.

### Lemma 7.1

For $a,b,c\in\mathbb{V}$ one has

```math
\begin{aligned}
&(a\cdot b)\cdot c-a\cdot(b\cdot c) \\
&-(b\cdot a)\cdot c+b\cdot(a\cdot c) \\
&= \delta(a,b)\,\big(c_x(k)\,e_0+c_o(k)\,f_0\big),
\end{aligned}
```

where $\delta(a,b)=a _ x(0)b _ y(k)-b _ x(0)a _ y(k).$

**Proof.** We compare $L _ {a\cdot b-b\cdot a}$ with
$[L _ a,L _ b]$ for basis vectors
$a,b.$ Let
$a=x _ 0,$
$b=y _ j,$ and put
$t=j-k-1.$ On
$x _ i$ with
$h=k-i\ge0,$ Pascal's rule gives

```math
\begin{aligned}
&[L_{x_0},L_{y_j}]x_i \\
&=(-1)^h\Big(\binom{t}{h}+\binom{t}{h-1}\Big)e_{t+1-h} \\
&=(-1)^h\binom{t+1}{h}e_{t+1-h} \\
&=y_{j+1}\cdot x_i\qquad(t\ge0),
\end{aligned}
```

and $(y _ j\cdot x _ 0)\cdot x _ i=0.$ For
$t=-1$ the left side is zero and the right side is
$e _ 0$ if
$h=0$ and zero otherwise. For
$t\lt -1$ both are zero. The same calculation applies to
$o _ i$ with
$i\ge1.$ On
$o _ 0$ we have
$x _ 0\cdot o _ 0=0$ and
$(y _ j\cdot x _ 0)\cdot o _ 0=(-1)^k\binom{t}{k}f _ {t-k},$ and the claim is
$\binom{t}{k+1}=\binom{t+1}{k+1}-\binom{t}{k}.$ On
$y _ i,e _ i,f _ i$ all terms vanish. For
$a=x _ i,$
$b=y _ j$ with
$i\ge1$ only
$o _ 0$ matters, where

```math
\begin{aligned}
&[L_{x_i},L_{y_j}]o_0=-y_j\cdot o_i \\
&=-(y_j\cdot x_i)\cdot o_0.
\end{aligned}
```

The pairs $(x _ 0,x _ i)$ and
$(x _ 0,e _ i)$ are checked on
$o _ 0$ in the same way. In all remaining cases the operators commute and the product
$a\cdot b-b\cdot a$ acts as zero.

**Lean** [`Obstruction.act_symm`](../lean/kourovka-21-123/Flow21123/Obstruction.lean#L212), [`Obstruction.star_shift`](../lean/kourovka-21-123/Flow21123/Obstruction.lean#L91)

## 7.2 A lattice and an ideal

Let $\Lambda\subseteq\mathbb{V}$ be the set of vectors whose coordinates satisfy the lower bounds for the p-adic valuation in the following table, and let
$I$ be defined by the bounds in the last column. The bounds refer to the ranges
$0\le i\le m-2$ for
$x _ i,o _ i,$
$0\le i\le p-1$ for
$y _ i,$ and
$0\le i\leν$ for
$e _ i,f _ i.$ There is no condition on the coordinates outside these ranges. By (7.1) these coordinates of the factors have no influence on the coordinates of a product inside the ranges.

**Equation (7.2).**

| Coordinate | $\Lambda$ | $I$ |
|---|---|---|
| $x _ i,\ o _ i$ | $0$ | $5$ |
| $y _ i$ | $-⌊\frac{i}{m-1}⌋$ | $2-⌊\frac{i}{m}⌋$ |
| $e _ i$ | $-2-⌊\frac{i}{m-1}⌋$ | $0$ |
| $f _ i$ | $-2-⌊\frac{i+1}{m-1}⌋$ | $0$ |

### Proposition 7.2

$I$ is a two-sided ideal of the ring
$\Lambda,$ and
$A=\Lambda/I$ is a finite pre-Lie ring with
$p^5A=0$ and
$\mathrm{C}(m).$

**Proof.** For $r\ge0$ let
$\Lambda _ r$ be defined by the bounds for
$\Lambda$ with
$i$ replaced by
$i-r$ (for
$x _ i$ and
$o _ i$ use
$-⌊(i-r)/(m-1)⌋$). Then
$\Lambda _ 0=\Lambda$ and
$\Lambda _ {m-1}=p\Lambda$ up to coordinates outside the ranges. We claim

**Equation (7.3).**

```math
\Lambda\cdot\Lambda_r\subseteq\Lambda_{r+1}.
```

Multiplication by $x _ 0$ raises the index by one. For the other products in (7.1) the claim follows from
$⌊\alpha⌋+⌊\beta⌋\le⌊\alpha+\beta⌋.$ For instance the coordinate
$e _ n$ of
$y _ j\cdot x _ i$ has
$j=n-1-i+2(m-1),$ and

```math
\begin{aligned}
&-⌊j/(m-1)⌋-⌊(i-r)/(m-1)⌋ \\
&=-2-⌊(n-1-i)/(m-1)⌋ \\
&\quad-⌊(i-r)/(m-1)⌋ \\
&\ge-2-⌊(n-(r+1))/(m-1)⌋.
\end{aligned}
```

The coordinate $f _ n$ of
$y _ j\cdot o _ 0$ has
$j=n+2(m-1),$ and the other cases are similar. All indices
$j$ of
$y _ j$ which occur are at most
$ν+2(m-1)=p-1.$ By (7.3),
$\Lambda$ is a ring and products of
$m-1$ left multiplications map
$\Lambda$ into
$p\Lambda+I.$ This is (1.3).

For $0\le r\le m$ let
$I _ r$ be defined by the bounds

```math
\begin{aligned}
&4-⌊(i-r)/m⌋\quad (x_i,o_i), \\
&1-⌊(i-r)/m⌋\quad (y_i), \\
&-1-⌊(i-r)/m⌋\quad (e_i,f_i).
\end{aligned}
```

Since $ν\le m-1,$ we have
$I _ m=I,$ and
$I _ 0$ contains every
$v$ with
$pv\in I.$ Moreover
$\Lambda\cdot I _ r\subseteq I _ {r+1}$ for
$r\lt m$ and
$\Lambda\cdot I\subseteq I.$ For the products
$x _ 0\cdot v$ and
$x _ i\cdot o _ 0$ this is clear. In the products of
$y _ j$ and
$e _ i$ with
$x _ i$ and
$o _ i$ a coordinate
$x _ i$ or
$o _ i$ of valuation at least
$4$ is multiplied by a coordinate of valuation at least
$-3,$ because
$p-1\le3(m-1).$ The result has valuation at least
$1,$ and the bounds for
$e _ i$ and
$f _ i$ in
$I _ {r+1}$ are at most
$1.$ Hence products of
$m$ left multiplications send every
$v\in\Lambda$ with
$pv\in I$ into
$I,$ which is (1.4) for
$i=1.$ The inclusion
$I\cdot\Lambda\subseteq I$ is checked in the same way with
$p-1\lt 3m.$

By Lemma 7.1 the pre-Lie identity holds on $\Lambda$ up to integral multiples of
$e _ 0$ and
$f _ 0,$ which belong to
$I.$ The quotient is finite, since only finitely many coordinates carry conditions, and
$p^5\Lambda\subseteq I.$ Indeed on
$x,o$ the difference of the two bounds is five, while for the remaining coordinates the lower bound for
$\Lambda$ is at least
$-3$ and that for
$I$ is at most two.

**Lean** [`Obstruction.model`](../lean/kourovka-21-123/Flow21123/Levels.lean#L280), [`Obstruction.lat_step`](../lean/kourovka-21-123/Flow21123/Levels.lean#L117), [`Obstruction.tor_step`](../lean/kourovka-21-123/Flow21123/Levels.lean#L168)

Each retained coordinate with bounds $l\le t$ contributes
$p^{t-l}$ classes, represented by
$p^l a$ for
$0\le a\lt p^{t-l},$ since reduction of
$\mathbb{Z} _ {(p)}$ modulo
$p^{t-l}$ gives
$\mathbb{Z}/p^{t-l}\mathbb{Z}.$ Thus the order is
$p^{\sum(t-l)}.$ For
$p=7,$
$m=3,$ the five contributions to the exponent in column order
$x,o,y,e,f$ are
$10,10,18,7,8,$ giving
$7^{53}.$

**Lean** [`Obstruction.order_formula`](../lean/kourovka-21-123/Flow21123/Card.lean#L102), [`Obstruction.order_seven`](../lean/kourovka-21-123/Flow21123/Card.lean#L107)

Let $a,x\in\Lambda.$ By (7.3), inside the ranges the coordinates of
$L _ a^{(m-1)s}x$ are those of an element of
$p^s\Lambda.$ Since
$2ms _ j\le j-1,$ the elements
$L _ a^{j-1}x/j!$ belong to
$\Lambda$ and induce the admissible terms of
$A.$ Therefore
$W$ and
$V$ are induced by the usual rational series on
$\Lambda,$ truncated in a sufficiently large degree.

## 7.3 Failure of associativity

Let $\sum _ {i\ge0}g _ it^i=te^t/(e^t-1).$ Then
$\frac{e^t-1}{t}\sum g _ it^i=e^t,$ that is

**Equation (7.4).**

```math
\sum_{j=0}^n\frac{g_{n-j}}{(j+1)!}=\frac{1}{n!}\qquad(n\ge0).
```

By induction $g _ i\in\mathbb{Z} _ {(p)}$ for
$i\le p-2,$ and then
$g _ {p-1}\in-\frac{1}{p!}+\mathbb{Z} _ {(p)}.$ Put

**Equation (7.5).**

```math
c=x_0+\sum_{i=0}^{p-1}g_iy_i\in\Lambda .
```

### Lemma 7.3

In $A$ one has
$W(c)=W(x _ 0)+y _ 0+V(x _ 0,y _ 0),$
$x _ 0\cdot o _ 0=y _ 0\cdot o _ 0=y _ 0\cdot y _ 0=0$ and
$c\cdot o _ 0\ne0.$

**Proof.** The right side of the first equation is $\sum _ jx _ j/(j+1)!+\sum _ ny _ n/n!.$ Let
$c'=c-x _ 0.$ Left multiplication by
$c'$ kills all
$y _ i$ and
$e _ i,$ so

```math
\begin{aligned}
&L_c^jc=x_j+\sum_ig_iy_{i+j} \\
&+\sum_{i=0}^{j-1}L_{x_0}^i(c'\cdot x_{j-1-i}) .
\end{aligned}
```

By (7.4) the coordinates of $W(c)$ at
$y _ n$ with
$n\le p-1$ are
$1/n!.$ It remains to show that the last sum, divided by
$(j+1)!,$ has integral coordinates at
$e _ n$ for
$n\leν.$ The coordinate of
$c'\cdot x _ {i'}$ at
$e _ n$ involves
$g _ q$ with

```math
\begin{aligned}
&q=n+(k-i')+k+1 \\
&\leν+2k+1=p-2
\end{aligned}
```

and is integral. A term with index $i$ contributes to
$e _ n$ only if
$i\le n$ and
$j-1-i\le k.$ Hence
$j\leν+k+1=p-m,$ and
$(j+1)!$ is prime to
$p.$

The products of $o _ 0$ with
$x _ 0$ and
$y _ 0$ and the square of
$y _ 0$ vanish by (7.1). Finally the coordinate of
$c\cdot o _ 0$ at
$f _ ν$ is
$(-1)^k\binom{p-m}{m-1}g _ {p-1}.$ The binomial coefficient is not divisible by
$p,$ and
$m-1\le p-m.$ So the valuation is
$-1,$ and
$c\cdot o _ 0\notin I.$

### Theorem 7.4 (Theorem B(b))

On $A=\Lambda/I$ the map
$W$ is bijective, and (1.2) is not associative.

**Proof.** Give $x _ i,y _ i$ the weight
$i,$
$o _ i$ the weight
$i+1,$
$e _ i$ the weight
$i+2k+2$ and
$f _ i$ the weight
$i+2k+3.$ By (7.1) the weight of a product is larger than the weight of each factor. If
$a,b\in\Lambda$ and
$a-b$ is a sum of terms of weight at least
$d,$ then all terms of
$W(a)-W(b)-(a-b)$ have weight at least
$d+1.$ Suppose
$W(a)-W(b)\in I.$ By induction on
$d,$ changing
$b$ by an element of
$I$ in each step, we find for every
$d$ an element
$\iota\in I$ such that all terms of
$a-b-\iota$ have weight at least
$d.$ For large
$d$ this gives
$a-b\in I.$ So
$W$ is injective on
$A,$ and bijective since
$A$ is finite.

By (4.3) and (5.3), which hold for $2m\le p-1,$
$V(a,b)=0$ if and only if
$a\cdot b=0.$ Since
$y _ 0\cdot y _ 0=0,$ also
$W(y _ 0)=y _ 0$ and
$\Omega(y _ 0)=y _ 0.$ Put
$u=W(x _ 0).$ By Lemma 7.3,
$u\circ y _ 0=u+y _ 0+V(x _ 0,y _ 0)=W(c),$ so

```math
\begin{aligned}
&(u\circ y_0)\circ o_0 \\
&=u+y_0+V(x_0,y_0) \\
&+o_0+V(c,o_0).
\end{aligned}
```

On the other hand $y _ 0\circ o _ 0=y _ 0+o _ 0$ and

```math
\begin{aligned}
&u\circ(y_0+o_0) \\
&=u+y_0+o_0+V(x_0,y_0) \\
&+V(x_0,o_0) \\
&=u+y_0+o_0+V(x_0,y_0).
\end{aligned}
```

If the operation were associative, then $V(c,o _ 0)=0$ and
$c\cdot o _ 0=0,$ a contradiction.

**Lean** [`Obstruction.W_bij`](../lean/kourovka-21-123/Flow21123/Threshold.lean#L503), [`Obstruction.not_associative`](../lean/kourovka-21-123/Flow21123/Threshold.lean#L538), [`obstruction`](../lean/kourovka-21-123/Flow21123/Main.lean#L124)

Theorem B is now proved. Its last statement follows from (a), (b), (c), because for a prime $p$ and
$m\ge2$ one of
$3m\le p+1,$
$2m\le p-1\lt 3m-2,$
$2m\ge p+1$ holds. (The case
$p=2m$ is excluded for
$m\ge2.$)

## 7.4 Sharpness for the inverse construction

For any brace satisfying $\mathrm{C}(m)$ in the range
$2m\le p-1,$ put
$F _ a(c,x)=(c,ca+\lambda _ a x),$
$T _ a=\lambda _ a-1.$ Even without
$3m\le p+1,$ the endomorphisms
$F _ a-1$ satisfy (3.1). Write

```math
\begin{aligned}
&(\mathrm{Log} F_a)\mathbf{e}=(0,U(a)), \\
&(\mathrm{Log} F_a)(0,b)=(0,J_a(b)).
\end{aligned}
```

These are precisely the two sums on the right of (1.6). In fact use (2.2) with $T _ a$ in place of
$L _ a,$
$v _ p(j)$ in place of
$s _ j,$ and the unit
$j/p^{v _ p(j)}$ with sign
$(-1)^{j-1}.$ The same argument as in Proposition 2.2 gives existence and uniqueness, since
$v _ p(j)\le v _ p(j!).$ All partial sums through a degree at least
$2mn$ have stabilized. For an additive map
$L:A\to\mathrm{End}(A),$ the equation
$J _ a=L _ {U(a)}$ for all
$a$ is equivalent to

**Equation (7.6).**

```math
\begin{aligned}
&\text{for every }a\text{ there exists }x\text{ with } \\
&\mathrm{Log} F_a(c,b)=(0,cx+L_x b) \\
&\text{for all }c,b .
\end{aligned}
```

Evaluation at $\mathbf{e}$ forces
$x=U(a).$ The first coordinate vanishes by factorization of the logarithm, so the two tests at
$\mathbf{e}$ and on
$0\oplus A$ suffice. In particular this criterion does not assume that
$U$ is a permutation.

**Lean** [`log_term`](../lean/kourovka-21-123/Flow21123/Series.lean#L203), [`log_series`](../lean/kourovka-21-123/Flow21123/LogSeries.lean#L15), [`LogGraph`](../lean/kourovka-21-123/Flow21123/Inverse.lean#L12), [`log_graph_iff`](../lean/kourovka-21-123/Flow21123/LogSeries.lean#L36)

### Theorem 7.5

Suppose $m\ge2$ and
$2m\le p-1.$ Every finite left brace of p-power order satisfying
$\mathrm{C}(m)$ admits a pre-Lie product with
$\mathrm{C}(m)$ satisfying (1.6) if and only if
$3m\le p+1.$ If
$3m\ge p+2,$ there is such a brace with
$p^5 A=0$ and bijective
$U$ for which (7.6) fails for every additive
$L.$

**Proof.** The positive direction is Theorem C. For the converse take precisely the ring $A=\Lambda/I$ of Proposition 7.2, and temporarily write
$P _ a$ for its original left multiplication. Use its affine operators
$\Lambda _ a$ from (5.2). We compare

```math
\begin{aligned}
&H_a=\mathrm{Exp}(\Lambda_a), \\
&K_a=1+\sum_{j=1}^{p-1}(j!)^{-1}\Lambda_a^j .
\end{aligned}
```

The difference matters even when ordinary words of length $p$ vanish.

*Vanishing of ordinary words.* Assign depth $i$ to
$x _ i,o _ i,y _ i$ and
$i+k+1$ to
$e _ i,f _ i.$ By (7.1), multiplication by an arbitrary element on the left raises the depth of the right operand by at least one in each nonzero term. For instance, a product with
$y _ j$ on the left and
$x _ i$ or
$o _ i$ on the right has output depth at least
$k+1\gt i,$ and
$x _ i\cdot o _ 0$ occurs only for
$i\ge1.$ Thus a word of length
$p-1$ in left multiplications can reach only
$y _ {p-1}$ among the retained coordinates. On an input
$v$ this coordinate equals

```math
v_y(0)\prod_{ℓ=1}^{p-1}(a_ℓ)_x(0).
```

For inputs in $\Lambda$ the coefficient is p-integral. The bound for
$I$ there is
$2-⌊(p-1)/m⌋=0.$ So all these words are zero on
$A,$ and all affine words of length
$p$ are zero on
$M.$

*A brace from the shorter exponential.* The operators $\Lambda _ a$ form a Lie ring. Modulo words of length
$p$ all terms of the exponential and logarithm have denominators prime to
$p.$ By Proposition 4.3 and purity, the logarithm of the product of two such exponentials is a sum of brackets with coefficients in
$\mathbb{Z} _ {(p)},$ since in degrees below
$p,$
$(p-1)s+1\le \vert w\vert$ forces
$s=0.$ Evaluating these ordinary polynomials gives
$K _ aK _ b=K _ c$ for some
$c.$ The inverse is
$K _ {-a},$ and the logarithm of degree
$p-1$ recovers
$\Lambda _ a.$ If
$K _ a\mathbf{e}=\mathbf{e}$ this logarithm annihilates
$\mathbf{e},$ so
$a=0.$ The orbit map
$a\mapsto(K _ a\mathbf{e}) _ 2$ is injective, hence bijective by finiteness. Label
$K _ a$ by its translation to get a regular affine group and thus a brace, as in Section 5. The differences
$K _ a-1$ are polynomials without constant term in the original letters with coefficients integral at p, so their products of length
$m$ satisfy (3.1). Testing those products on
$\mathbf{e}$ and
$0\oplus A[p]$ gives
$\mathrm{C}(m)$ for this brace.

*Agreement on additive generators.* If $a$ has a representative with
$a _ x(0)=0$ or
$a _ y(0)=0,$ the terms
$L _ a^{j-1}a$ for
$j\ge p$ vanish in the retained *rational* coordinates before division, by the depth calculation. The same holds for
$L _ a^{j-1}(a\cdot b)$ for every
$a,b,$ since
$(a\cdot b) _ y(0)=0.$ The rational evaluation on the lattice now gives
$K _ a=H _ a$ for all such
$a.$ This set generates
$A$ additively, as one sees by splitting off the y-coordinates of a representative.

*Contradiction.* Assume (7.6) for the brace just constructed. For each of these generators, the divided logarithm of $K _ a=H _ a$ equals
$\Lambda _ a.$ Its translation is
$a,$ hence
$L _ a=P _ a$ on the generators. Additivity implies
$L=P.$ Now every affine operator
$F _ b$ of this brace satisfies
$\mathrm{Log} F _ b=\Lambda _ x$ for some
$x.$ Exponentiation gives
$F _ b=H _ x,$ and evaluating at
$\mathbf{e}$ gives
$W(x)=b.$ By Theorem 7.4 the divided orbit
$W$ is bijective, hence
$F _ b=H _ {W^{-1}(b)}.$ By (5.3) the brace operation would be exactly the nonassociative operation of that theorem. This is impossible.

*The translation in this example.* Write $W _ 0(a)=(K _ a\mathbf{e}) _ 2,$
$\delta(a)=W(a)-W _ 0(a).$ For a representative
$v\in\Lambda$ of
$a,$ this difference is represented by

```math
d(v)=\frac{1}{p!}L_v^{p-1}v .
```

Indeed all degrees above $p$ vanish on retained coordinates and the lower terms agree. The only possible retained coordinate of
$d(v)$ is
$v _ x(0)^{p-1}v _ y(0)/p!$ at
$y _ {p-1}.$ In particular
$P _ a\delta(a)=0,$ and adding
$d(v)$ to
$v$ does not change either initial coordinate. Hence
$\delta(a+\delta(a))=\delta(a).$

The two operators $K _ a,H _ a$ agree on
$0\oplus A$ for every
$a,$ as proved above. The restriction
$T$ of
$H _ a-1$ to this summand kills
$\delta(a)$ by (4.3). In comparing their divided logarithms at
$\mathbf{e},$ the starting vectors for (2.2) differ by
$\delta(a).$ For every
$j\ge2$ choose a cut after at least one application of
$T$ to these vectors. Such a cut exists. For
$s=v _ p(j)\gt 0$ use
$i=\max(1,ms-1)$ and
$2ms\le j-1,$ and for
$s=0$ use
$i=1.$ The powers then agree, so the logarithms differ only in the linear term. Since
$\mathrm{Log} H _ a=\Lambda _ a,$ we obtain

```math
U(W_0(a))=a-\delta(a).
```

Substitution of $a+\delta(a)$ in this identity proves surjectivity, hence bijectivity on the finite group. The failure of (7.6) therefore persists even when the first equation of (1.6) gives a permutation. This also verifies Theorem 6.9(b) directly on these examples as far as bijectivity is concerned.

**Lean** [`Short.closed`](../lean/kourovka-21-123/Flow21123/Short.lean#L137), [`Defined.short_bounds`](../lean/kourovka-21-123/Flow21123/Orbit.lean#L187), [`Obstruction.stop`](../lean/kourovka-21-123/Flow21123/Dual.lean#L81), [`Obstruction.short_agrees`](../lean/kourovka-21-123/Flow21123/Dual.lean#L133), [`Obstruction.dual_fails`](../lean/kourovka-21-123/Flow21123/Inverse.lean#L68), [`Obstruction.log_param`](../lean/kourovka-21-123/Flow21123/Permutation.lean#L76), [`inverse_permutation`](../lean/kourovka-21-123/Flow21123/Permutation.lean#L124), [`inverse_threshold`](../lean/kourovka-21-123/Flow21123/Inverse.lean#L118)

[Previous section](groups-to-lie-rings.md) · [Contents](README.md#contents) · [Next section](division-counts.md)
