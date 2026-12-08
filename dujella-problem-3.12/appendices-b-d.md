# Appendices B–D: seed construction, real distribution, and general criteria

[Main paper](README.md) · [Appendices E–F](appendices-e-f.md)

These appendices use the notation of the main paper. They provide independent extensions of the construction in Sections 2–7. The proof of the main theorem does not depend on them.

## Appendix B. Rational models for constructing seeds

### B.1. Fixing one square root

Choose a rational number $\rho\notin\lbrace0,1,-1,1/2,-1/2\rbrace$. The three signed roots

```math
\rho,\qquad \frac{\rho}{v},\qquad -\frac{\rho}{v+1}
```

satisfy the harmonic relation. Define

```math
\begin{aligned}
A_0&=\rho^2-1,\\
B_0&=\rho^2-v^2,\\
D_0&=\rho^2-(v+1)^2.
\end{aligned}
```

**Equation (B1).** Consider the quartic

```math
z^2=A_0B_0D_0.
```

A rational point with $v\ne0,-1$ and $z\ne0$ gives

**Equation (B2).**

```math
\begin{aligned}
a&=\frac{A_0B_0(v+1)}{vz},\\
b&=\frac{A_0D_0v}{(v+1)z},\\
c&=\frac{B_0D_0}{v(v+1)z}.
\end{aligned}
```

Indeed,

```math
ab=A_0,\qquad
ac=\frac{B_0}{v^2},\qquad
bc=\frac{D_0}{(v+1)^2}.
```

Thus the pairwise products plus one are the squares of the displayed signed roots. Provided that the three entries are nonzero and distinct, the special point on the induced elliptic curve has order three. These nondegeneracy conditions must be checked when a point is converted into a seed.

Set

```math
C_0=2\rho(2\rho+1)(\rho^2-1).
```

The substitutions

```math
x=\frac{C_0}{v-\rho},\qquad
y=\frac{C_0z}{(v-\rho)^2}
```

transform Equation (B1) into

```math
y^2=
\left(x+\frac{C_0}{2\rho}\right)
(x+C_0)
\left(x+\frac{C_0}{2\rho+1}\right).
```

Away from the excluded points, the inverse formulas are

```math
v=\rho+\frac{C_0}{x},\qquad
z=\frac{yC_0}{x^2}.
```

Write $\rho=m/n$ in lowest terms. The scaling $X=n^4x$, $Y=n^6y$ gives an integral model

```math
Y^2=(X+e_1)(X+e_2)(X+e_3),
```

where the symbols $e_i$ in this subsection are the following integral constants:

```math
\begin{aligned}
e_1&=n(2m+n)(m^2-n^2),\\
e_2&=2m(2m+n)(m^2-n^2),\\
e_3&=2mn(m^2-n^2).
\end{aligned}
```

This model has the rational section

```math
\begin{aligned}
X(P_{m,n})&=2mn^2(m+n),\\
Y(P_{m,n})&=2m^2n(m+n)^2(2m-n).
\end{aligned}
```

It corresponds to

```math
v_0=2\rho^2-1,\qquad
z_0=\rho(\rho^2-1)(4\rho^2-1).
```

Every rational point supplied by this cubic can be converted by Equation (B2), after which the reduced denominators can be checked exactly. The existence of the displayed section does not assert that its multiples exhaust the rational points.

### B.2. An exact certificate for the seed

For $\rho=91/45$, the integral model is

```math
\begin{aligned}
Y^2={}&(X+63905040)\\
&\cdot(X+258460384)\\
&\cdot(X+51236640).
\end{aligned}
```

It contains

```math
Q=(-50245455,53094806895).
```

Substitution verifies the curve equation as an equality of integers. The inverse transformation gives

```math
v=-\frac{18515}{5931},\qquad
z=\frac{35409072608}{13191285375}.
```

Equation (B2) then yields exactly

```math
\begin{aligned}
a&=-\frac{526592}{119025},\\
b&=-\frac{12167}{17424},\\
c&=\frac{839673}{6400900}.
\end{aligned}
```

The section of B.1 gives another point on the same integral model:

```math
Q_0=(50122800,1888529086080).
```

Neither the use of $Q$ nor the main theorem requires a complete set of generators for this auxiliary elliptic curve.

### B.3. A homogeneous parametrization

An alternative equation for signed roots satisfying the harmonic relation is

```math
\begin{aligned}
N^2={}&(k^2-u^2)(k^2-v^2)\\
&\cdot\bigl(k^2-(u+v)^2\bigr).
\end{aligned}
```

The roots are $k/u$, $k/v$, and $-k/(u+v)$. The seed has the integral representation

```math
\begin{aligned}
k&=59969,\\
u&=29655,\\
v&=62920,\\
N&=70003736546016.
\end{aligned}
```

These roots are obtained from the signed roots of Section 2 by a permutation and simultaneous negation. This representation is a finite arithmetic certificate; it makes no assertion of minimality or uniqueness among all seeds.

### B.4. Fixing one entry

Let $a=A/B\ne0$ be in lowest terms, with $B\gt0$. Consider

```math
E_a:\quad
Y^2=X^3-2A^2X^2+A^2(A^2+B^2)X.
```

This curve contains $(0,0)$ and

```math
P_a=(A^2,A^2B).
```

To derive this model, write $u=r+s$ and $v=rs$, where $r,s$ are the signed roots adjacent to $a$. The third root is $-v/u$. The identity relating the three pairwise products is

```math
\begin{aligned}
0={}&(u^2-a^2)v^2+2u^2v\\
&+u^2(a^2+1-u^2).
\end{aligned}
```

On setting $w=u^2+(u^2-a^2)v$, this becomes

```math
w^2=u^2\bigl(u^4-2a^2u^2+a^2(a^2+1)\bigr).
```

The substitutions $X=B^2u^2$ and $Y=B^3w$ give the displayed equation of $E_a$.

Conversely, let $(X,Y)$ be a rational point of $E_a$. Require $X/B^2$ to be a nonzero rational square and choose $u$ with $u^2=X/B^2$. If $u^2\ne a^2$, put

```math
v=\frac{Y/B^3-u^2}{u^2-a^2},\qquad
\Delta=u^2-4v.
```

If $\Delta$ is a rational square, recover

```math
r,s=\frac{u\pm\sqrt{\Delta}}2,
```

and then

```math
b=\frac{r^2-1}{a},\qquad
c=\frac{s^2-1}{a}.
```

The identities prove the S3 property whenever the roots are nonzero and the entries are distinct and nonzero. The reduced denominators must also be checked if square denominators are required.

The exceptional case $u^2=a^2$ has a specific interpretation. The quadratic equation forces $v=-1/2$, and hence

```math
b+c=a-\frac1a.
```

The third signed root is $\pm1/(2a)$, and necessarily $w=a^2$. Thus only $P_a$, rather than $-P_a$, lifts in this case. The triple is regular: since $u=\pm a$ and $r+s=u$, either $c=a+b-2r$ or $c=a+b+2r$. It follows that $x(2P)=1$ on the induced elliptic curve, and therefore $2P=\pm S$. The theorem in D.5 excludes this possibility for a nondegenerate S3 seed with square denominators. The exceptional point can consequently be discarded for that particular purpose.

## Appendix C. The real distribution of the family

### C.1. A common bounded interval

Since $a\lt0\lt c$, every common extender $d$ of $a,c$ satisfies

```math
1+ad\ge0,\qquad 1+cd\ge0.
```

Consequently,

```math
-\frac1c\le d\le-\frac1a.
```

For the constructed family, equality would mean that $(2n+1)P+jS$ is a point of order two. These points are nontorsion. Therefore

```math
\begin{aligned}
d_{n,j}&\in I,\\
I&=\left(-\frac{6400900}{839673},
\frac{119025}{526592}\right),\\
I&\subset(-8,1/4).
\end{aligned}
```

The three base entries also belong to $I$. Thus every member of every constructed sextuple belongs to the same bounded interval. Since there are infinitely many distinct new entries, their reduced denominators are unbounded: a bounded interval contains only finitely many rationals whose reduced denominators are at most any prescribed bound.

### C.2. Density of each translated sequence

The three roots of the cubic defining $E$, in increasing order, are

```math
\begin{aligned}
e_1=-ab&=-\frac{6256}{2025},\\
e_2=-bc&=\frac{2145831}{23425600},\\
e_3=-ac&=\frac{101507136}{174900625}.
\end{aligned}
```

They satisfy $e_1\lt0\lt e_2\lt e_3\lt1$.
The identity component of $E(\mathbb{R})$ contains $O$ and the points with $x\ge e_3$. Its other component is the compact oval

```math
\mathcal{C}=
\{(x,y)\in E(\mathbb{R}):e_1\le x\le e_2\}.
```

The point $P$ lies on $\mathcal{C}$, whereas $S$ lies in the identity component. The latter also follows from its odd order, since the group of real components has order two.

The identity component is a circle group, isomorphic to $\mathbb{R}/\mathbb{Z}$. The nontorsion point $2P$ corresponds to an irrational angle. Positive multiples of an irrational angle are dense in the circle, and every tail of that sequence remains dense. Hence

```math
T_n=P+n(2P)
```

is dense in $\mathcal{C}$. Translation by any $jS$ preserves that conclusion. The continuous function $x/q$ maps the entire oval onto

```math
\left[\frac{e_1}{q},\frac{e_2}{q}\right]
=\left[-\frac1c,-\frac1a\right].
```

Thus, for each $j\in\lbrace-1,0,1\rbrace$, the sequence $d_{n,j}$ is dense in $I$. Every nonempty open subinterval contains infinitely many terms. Both endpoints are accumulation points but are never attained, so they are the sharp uniform bounds for this family.

### C.3. Exactly two recurrent sign patterns

The three new entries have either zero or one positive member. To prove this, consider the connected arc $x\gt0$ on the oval. Its endpoints are $P$ and $-P$. The functions

```math
T\mapsto x(T+S),\qquad T\mapsto x(T-S)
```

are finite and continuous on the whole oval, since $S,-S$ belong to the identity component. Their zeros occur only at $T=\pm P\mp S$.

The addition law gives

```math
\left\{\frac{x(P+S)}q,\frac{x(P-S)}q\right\}
=\left\{-\frac{601007}{90000},
-\frac{1724375}{1024144}\right\}.
```

Both values are negative. Since

```math
x(-P+S)=x(P-S),\qquad
x(-P-S)=x(P+S),
```

none of the zeros of the translated functions lies on the arc $x\gt0$. Their endpoint values are negative, so continuity makes both functions negative throughout that arc. Applying this observation to any positive member of an orbit under $S$ shows that the other two are negative.

Near $P$, both translated abscissas remain negative. The coordinate $x(T)$ changes sign as $T$ crosses $P$, because $y(P)=q\ne0$. There is therefore an open arc on which all three abscissas are negative, and another on which exactly one is positive. Density of every tail of $T_n$ gives infinitely many occurrences of each pattern.

| New entries | Complete sextuple | Occurrence |
|---|---|---|
| Three negative | Five negative and one positive | Infinitely often |
| Two negative and one positive | Four negative and two positive | Infinitely often |

Simultaneous negation preserves every pairwise product and every denominator. It yields corresponding families with one or two negative entries. These conclusions describe this particular construction and do not classify the signs possible in other constructions.

## Appendix D. General criteria for S3 seeds

An **S3 triple** is a rational Diophantine triple of distinct nonzero entries for which the point $S=(1,rst)$ has order three on the induced elliptic curve. An **extender** of $\lbrace a,b,c\rbrace$ is a rational number $d$ for which $1+ad$, $1+bd$, and $1+cd$ are squares. When only denominators are under discussion, an extender may temporarily be zero or equal to a base entry.

### D.1. The signed-root criterion is equivalent to order three

Section 2.1 proves that nonzero signed roots satisfying $rs+rt+st=0$ give a point of order three. Conversely, suppose $S=(1,\kappa)$ has order three. Its tangent

```math
L(X)=m(X-1)+\kappa
```

satisfies

```math
f(X)-L(X)^2=(X-1)^3.
```

If $r_0^2=1+ab$,
evaluation at $X=-ab$ gives
$L(-ab)^2=r_0^6$.
Choose the sign of $r$ so that

```math
r^3=L(-ab)=\kappa-mr^2.
```

Choose $s,t$ in the same way. The products $ab,ac,bc$ are distinct, so these are three distinct roots of

```math
Z^3+mZ^2-\kappa.
```

Vieta's formulas give $rs+rt+st=0$ and $rst=\kappa$. No root is zero, since a point of order three has nonzero ordinate. Moreover, $r+s\ne0$: otherwise the harmonic relation would imply $rs=0$.

### D.2. The three reduced numerators are collectively coprime

**Lemma.** The reduced numerators of every S3 triple have greatest common divisor one, even without the square-denominator condition.

**Proof.** Write

```math
\begin{aligned}
U&=ab+ac+bc,\\
V&=abc(a+b+c),\\
W&=(abc)^2.
\end{aligned}
```

The tangent formula and $x(2S)=1$ give

```math
(3+2U+V)^2=4(U+3)(1+U+V+W).
```

After expansion, this is

**Equation (D1).**

```math
3+4U+6V+12W+4UW-V^2=0.
```

If a prime $p$ divided all three reduced numerators, then

```math
v_p(U)\ge2,\qquad
v_p(V)\ge4,\qquad
v_p(W)\ge6.
```

The left side of Equation (D1) would be congruent to $3$ modulo $p^2$. No prime square divides $3$, which is a contradiction.

The denominator lemma in Section 5 extends to any finite list of rationals whose reduced numerators have greatest common divisor one. For each prime, choose an entry whose numerator is not divisible by that prime and apply the same valuation argument. Consequently, every rational extender of an S3 triple with square reduced denominators automatically has a square reduced denominator. The coprimality of two numerators used in the main proof is a convenient stronger property of the explicit seed.

### D.3. Every nondegenerate S3 seed with square denominators suffices

**Proposition.** Let $\lbrace a,b,c\rbrace$ be an S3 triple with square reduced denominators. On its induced curve, put $P=(0,abc)$ and let $S$ have order three. Define

```math
d_{n,j}=\frac{x((2n+1)P+jS)}{abc},
```

for $n\ge1$ and $j\in\lbrace-1,0,1\rbrace$. Then

```math
\mathcal{A}_n=
\{a,b,c,d_{n,-1},d_{n,0},d_{n,1}\}
```

is a valid sextuple after at most three indices have been omitted. Any two remaining sextuples intersect exactly in the initial triple. If none of $1+a^2$, $1+b^2$, $1+c^2$ is a square, no index need be omitted.

**Proof.** Theorem D.5 shows that $P$ has infinite order. The two line identities in Section 4 then prove all fifteen square relations. Lemma D.2 and the valuation argument prove the denominator condition. The reasoning in Section 6 shows that the new entries are nonzero and pairwise distinct, even when all indices and translations are considered simultaneously. Each base entry can therefore coincide with at most one new entry in the entire sequence. At most three indices are lost. A coincidence with $a$, for example, would require $1+a^2$ to be a square. This proves all claims.

### D.4. A single entry that forces square denominators

**Proposition.** Let $a\in\mathbb{Q}^{\times}$. Every rational $x$ such that $1+ax$ is a square has a square reduced denominator if and only if

```math
a=\pm\frac4{N^2},\qquad N\in\mathbb{Z}_{\gt0}.
```

Equivalently, the reduced denominator of $a$ is a square and the absolute value of its reduced numerator is $1$ or $4$.

**Proof of necessity.** Write $a=A/B$ in lowest terms with $B\gt0$. All its extenders have the form

```math
x=\frac{B(r^2-1)}A,\qquad r\in\mathbb{Q}.
```

Taking $r=0$ shows that $\lvert A\rvert$ is a square. If $v_p(B)$ were odd, taking $r=p^{-k}$ for sufficiently large $k$ would give the negative odd valuation

```math
v_p(x)=v_p(B)-2k.
```

Hence $B$ is a square. If an odd prime $p$ divided $A$, then $r=1+p$ would give

```math
v_p(x)=1-v_p(A)\lt0,
```

which is odd. Therefore $\lvert A\rvert=2^{2e}$. For $e\ge2$, the choice $r=3$ gives $v_2(x)=3-2e\lt0$, again odd. Only $\lvert A\rvert=1$ or $4$ remains.

**Proof of sufficiency.** When $\lvert A\rvert=1$, the denominator lemma works with just the entry $a$. When $\lvert A\rvert=4$, the same argument controls every odd prime. Since $B$ is odd, $v_2(a)=2$. A negative odd valuation $v_2(x)\le-3$ would make $v_2(1+ax)$ odd. If $v_2(x)=-1$, then $1+ax$ is congruent to $3$ or $7$ modulo $8$, which is impossible for a rational square that is a unit at $2$. These are all cases.

The classification is unchanged if zero or repeated extenders are excluded. In the necessity argument, each counterexample can be perturbed in a sufficiently small local neighborhood to preserve the offending valuation while avoiding finitely many forbidden values. Several entries may jointly force square denominators even when none does so alone; the explicit seed illustrates this distinction.

### D.5. Infinite order is automatic

**Theorem.** Let $a,b,c\in\mathbb{Q}^{\times}$ be distinct, with square reduced denominators and with $ab+1$, $ac+1$, $bc+1$ rational squares. On

```math
E:\quad y^2=(x+ab)(x+ac)(x+bc),
```

put $P=(0,abc)$. If a point $S$ with $x(S)=1$ has order three, then $P$ has infinite order.

The proof uses Mazur's classification of rational torsion, the Mordell–Weil theorem, and injectivity of torsion of order coprime to the residue characteristic under good reduction. The required descent is given explicitly below. The elementary proof for the particular seed in Section 2.2 does not require these external theorems.

#### Reduction of the torsion hypothesis

The curve is nonsingular and has full rational two-torsion. Mazur's theorem and the existence of $S$ imply

```math
E(\mathbb{Q})_{\mathrm{tors}}
\simeq\mathbb{Z}/2\mathbb{Z}
\times\mathbb{Z}/6\mathbb{Z}.
```

If $P$ were torsion, it would have order six. It is not $O$, has nonzero ordinate, and cannot have order three because the only nonidentity points of that order are $S,-S$, whose abscissa is $1$.

Permute the entries so that $3P=H=(-ac,0)$. Then $P+H=4P=-2P$ and $2P=\pm S$. The addition and doubling formulas give

```math
x(P+H)=b(b-a-c)=1,
```

and

```math
x(2P)=\frac{(a+b+c)^2}{4}-(ab+ac+bc)=1.
```

Put $r=(c-a-b)/2$. The second equality gives $r^2=ab+1$, and the first gives $-2b(a+r)=1$. Thus

**Equation (D2).**

```math
\begin{aligned}
a&=\frac{2r(1-r^2)}{2r^2-1},\\
b&=-\frac{2r^2-1}{2r},\\
c&=\frac{4r^2-1}{2r(2r^2-1)}.
\end{aligned}
```

Here $r\ne0$, since $S$ has nonzero ordinate. Simultaneously negating $a,b,c$ replaces $r$ by $-r$ and preserves the hypotheses. We may take $r=m/n$ with coprime positive integers $m,n$. Set $D=2m^2-n^2\ne0$. Then

**Equation (D3).**

```math
\begin{aligned}
a&=\frac{2m(n^2-m^2)}{nD},\\
b&=-\frac{D}{2mn},\\
c&=\frac{n(4m^2-n^2)}{2mD}.
\end{aligned}
```

#### Parity of the denominator valuations

The odd prime supports of $m,n,D$ are pairwise disjoint. An odd prime dividing $m$ or $n$ has even valuation by the denominator condition for $b$. An odd prime dividing $D$ cannot divide $2m(n^2-m^2)$, so its valuation is even by the denominator condition for $a$. The odd parts of $m,n,\lvert D\rvert$ are therefore squares.

If $n$ is odd, then $D$ is odd and

```math
v_2(b)=-1-v_2(m).
```

The square denominator forces $v_2(m)$ to be odd. Hence

```math
m=2U^2,\qquad n=V^2,\qquad \lvert D\rvert=W^2,
```

with $V$ odd. But $D=8U^4-V^4$ is congruent to $7$ or $15$ modulo $16$, so it cannot be a positive square. Thus

```math
V^4-8U^4=W^2.
```

If $n$ is even, then $m$ is odd,
$v_2(D)=1$,
and $v_2(b)=-v_2(n)$.
The valuation $v_2(n)$ must be even and at least two. Consequently,

```math
m=U^2,\qquad n=4V^2,\qquad D/2=\pm W^2,
```

with $U$ odd. Now $D/2=U^4-8V^4$ is congruent to $1$ or $9$ modulo $16$, neither of which is the negative of a square. Its sign is positive, so

```math
U^4-8V^4=W^2.
```

In either case there would be an integer solution of

**Equation (D4).**

```math
X^4-8Y^4=Z^2,\qquad Y\ne0.
```

#### A descent excluding Equation (D4)

Consider

```math
E_0:\ y^2=x^3-8x,\qquad
E_1:\ y^2=x^3+32x.
```

For the model $E_B:y^2=x^3+Bx$, an isogeny to $E_{-4B}$ and its dual are

```math
\phi(x,y)=
\left(x+\frac Bx,
y\left(1-\frac B{x^2}\right)\right)
```

and

```math
\widehat{\phi}(x',y')=
\left(\frac{x'-4B/x'}4,
\frac{y'(1+4B/x'^2)}8\right).
```

They extend at the exceptional points in the usual way and satisfy $\widehat{\phi}\phi=[2]$.

The square-class map $\delta$ sends a point with $x\ne0$ to $[x]$, sends $O$ to $1$, and sends $(0,0)$ to $[B]$. The line-intersection identity proves that it is a homomorphism; the derivative at the root $0$ gives the exceptional value $[B]$. Its kernel is the image of $\widehat{\phi}$. Indeed, the abscissa of an image is $(y'/(2x'))^2$. Conversely, if $x=k^2\ne0$, a preimage is

```math
x'=2k^2+\frac{2y}{k},\qquad y'=2kx'.
```

The same verification on the companion model gives $\ker\delta'=\phi(E_B(\mathbb{Q}))$. In the two curves under consideration, the class of $(0,0)$ is nontrivial, so it causes no additional kernel case.

For $B=-8$, the only possible classes on either curve are $1,-1,2,-2$. At every odd prime a nonzero valuation of $x$ must be even, directly from the curve equation. On $E_0$, the point $(0,0)$ has class $-2$. A point in class $-1$ would give coprime integers $U,V$ satisfying

```math
N^2=-U^4+8V^4.
```

The three possible parity patterns of $U,V$ give $7$, $15$, or $8$ modulo $16$, all nonsquares. Since the image is a group containing $-2$, the class $2$ is also excluded. Therefore

```math
\mathrm{im}\,\delta=\{1,-2\}.
```

Every finite real point on $E_1$ has $x\ge0$, and $\delta'(0,0)=2$. It follows that

```math
\mathrm{im}\,\delta'=\{1,2\}.
```

Write $G=E_0(\mathbb{Q})$ and $G'=E_1(\mathbb{Q})$. We have $[G:\widehat{\phi}G']=2$. The point $T'=(0,0)$ is not in $\phi G$, since $\delta'(T')=2$. As $[G':\phi G]=2$, this implies

```math
\phi G+\ker\widehat{\phi}=G'.
```

Consequently,

```math
\widehat{\phi}G'/2G
\simeq G'/(\phi G+\ker\widehat{\phi})=0,
```

so $[G:2G]=2$. The Mordell–Weil theorem and the fact that $E_0(\mathbb{Q})[2]$ has two elements give rank zero.

The curve has good reduction at $3$ and $5$, with respectively four and two points over the residue fields. Injectivity of torsion of order coprime to the residue characteristic shows that the rational torsion has order two. Reduction at $5$ excludes torsion of order a power of $3$, reduction at $3$ excludes torsion of order a power of $5$, and all other primary parts divide both point counts. Hence

```math
E_0(\mathbb{Q})=\{O,(0,0)\}.
```

A solution of Equation (D4), however, would give

```math
\left(\frac{X^2}{Y^2},\frac{XZ}{Y^3}\right)
\in E_0(\mathbb{Q})
```

with nonzero abscissa. Indeed, $X=0$ would make Equation (D4) impossible when $Y\ne0$. This contradiction excludes the quartic, the parametrization under the square-denominator hypothesis, and finally the assumption that $P$ is torsion.

**Corollary.** No nondegenerate S3 seed with square denominators is regular in the sense

```math
c=a+b\pm2\sqrt{ab+1}
```

after a permutation. Such an identity would give $x(2P)=1$, hence $2P=\pm S$ and $6P=O$. This notion of a regular triple is distinct from the regular extensions of an entire triple.

## References for these appendices

Barry Mazur. *Modular curves and the Eisenstein ideal*. Publications Mathématiques de l'IHÉS 47 (1977), 33–186. Theorem (8), p. 35. DOI: 10.1007/BF02684339.

Joseph H. Silverman. *The Arithmetic of Elliptic Curves*. Second edition. Graduate Texts in Mathematics 106, Springer, 2009. Chapters VI–VIII. DOI: 10.1007/978-0-387-09494-6.

The real circle-group structure, the Mordell–Weil theorem, and injectivity of prime-to-characteristic torsion under good reduction are used only where explicitly stated above. The main theorem remains independent of the general torsion argument in D.5.
