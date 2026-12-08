# Appendices E–F: finiteness theorems and the full-rank construction

[Main paper](README.md) · [Appendices B–D](appendices-b-d.md)

## Appendix E. Auxiliary finiteness theorems

The four results below use Faltings's theorem: a smooth projective curve of genus at least two over a number field has only finitely many rational points over that field. The geometric calculations needed to apply the theorem are included. These finiteness statements are ineffective; they do not themselves give complete lists of points or explicit height bounds.

### E.1. Fixing a rational entry

**Theorem.** For every $a\in\mathbb{Q}^{\times}$, only finitely many S3 triples of distinct nonzero entries contain $a$. No square-denominator hypothesis is needed.

**Proof.** Choose the signed roots from D.1 and set

```math
\xi=\frac rs,\qquad
D=\frac{\xi+1}{s},\qquad h^2=a^2+1.
```

Work over the number field $K=\mathbb{Q}(h)$. The quantities $\xi,D,\xi+1$ are nonzero, and

```math
\begin{aligned}
r&=\frac{\xi(\xi+1)}D,\\
s&=\frac{\xi+1}D,\\
t&=-\frac\xi D.
\end{aligned}
```

The identity

```math
(r^2-1)(s^2-1)=a^2(t^2-1)
```

is equivalent to

```math
h^2D^4-B(\xi)D^2+p(\xi)^2=0,
```

where

```math
\begin{aligned}
B(\xi)={}&\xi^4+2\xi^3+(h^2+1)\xi^2\\
&+2\xi+1,\\
p(\xi)={}&\xi(\xi+1)^2.
\end{aligned}
```

Define $w_\pm=hD\pm p/D$. Then

**Equation (E1).**

```math
w_\pm^2=F_\pm(\xi),
```

with

```math
\begin{aligned}
F_\pm(\xi)={}&\xi^4+2(1\pm h)\xi^3\\
&+(h^2+1\pm4h)\xi^2\\
&+2(1\pm h)\xi+1.
\end{aligned}
```

The map is reversible away from the already excluded points:

```math
\begin{aligned}
D&=\frac{w_++w_-}{2h},\\
s&=\frac{\xi+1}{D},\qquad r=\xi s,\\
b&=\frac{r^2-1}{a},\qquad c=\frac{s^2-1}{a}.
\end{aligned}
```

The sum $w_++w_-$ cannot vanish there: its vanishing would imply $F_+=F_-$, whereas

```math
F_+-F_-=4hp\ne0.
```

Direct discriminant calculations give

```math
\mathrm{disc}(F_+)=64(h-1)^3(h+1)^2(h+7)
```

and

```math
\mathrm{disc}(F_-)=64(h-7)(h-1)^2(h+1)^3.
```

Both are nonzero. The cases $h=\pm1$ require $a=0$, while $h=\pm7$ requires $a^2=48$, impossible for rational $a$. The quartics have no common root: their difference is $4h\xi(\xi+1)^2$, but their values at $0$ and $-1$ are respectively $1$ and $a^2$. Their degree is four and their leading coefficient is one, so infinity contributes no geometric ramification.

The classes of $F_+,F_-$ are independent modulo squares in the geometric function field, since their simple zeros are disjoint. The smooth projective normalization of Equation (E1) is therefore a connected cover of the projective line of degree four, with group

```math
(\mathbb{Z}/2\mathbb{Z})^2.
```

There are eight branch points on the base, each with two points of ramification index two above it. Riemann–Hurwitz gives

```math
2g-2=4(-2)+8\cdot2=8,
\qquad g=5.
```

Faltings's theorem over $K$ gives finitely many points, and the inverse formulas give finitely many triples. Equivalently, one can apply Faltings directly over $\mathbb{Q}$ to the normalization of the original equation in $\xi,D$; the extension of scalars computes the same geometric genus.

This theorem concerns S3 seeds containing the specified entry. It does not imply finiteness of the sextuples containing that entry; the main construction already gives infinitely many sextuples above a fixed triple.

### E.2. Fixing a pairwise product

**Theorem.** Fix $A\in\mathbb{Q}^{\times}$. There are only finitely many S3 triples with square reduced denominators for which the product of some pair is $A$.

**Proof.** Order the triple so that $ab=A$. If $A+1$ is not a square, there is no Diophantine triple. If $A=-1$, the special point has order two. In all remaining relevant cases, write

```math
A=\rho^2-1,\qquad \rho\notin\{0,1,-1\}.
```

The signed roots can be chosen as

```math
r=\rho,\qquad
s=\frac\rho v,\qquad
t=-\frac\rho{v+1},
```

where $v\ne0,-1$. Put

```math
B=\rho^2-v^2,\qquad
D=\rho^2-(v+1)^2.
```

With $z=abc v(v+1)$, the triple gives a rational point on

```math
C_\rho:\quad z^2=ABD.
```

The recovery formulas are

**Equation (E2).**

```math
\begin{aligned}
a&=\frac{z(v+1)}{vD},\\
b&=\frac{zv}{(v+1)B},\\
c&=\frac{z}{Av(v+1)}.
\end{aligned}
```

If $v_p(A)=0$, then $v_p(a)+v_p(b)=0$. An odd valuation of $a$ would make one of the two valuations negative and odd, contrary to the square-denominator condition. Thus

```math
a\in\delta\mathbb{Q}^{\times2},
```

where $\delta$ ranges over finitely many signed squarefree integers supported on primes dividing the reduced numerator or denominator of $A$. Each triple lifts to one of the finitely many covers

```math
\widetilde{C}_{\rho,\delta}:\quad w^2=a/\delta.
```

Suppose first that $\rho\ne\pm1/2$. The quartic has four distinct roots $\pm\rho,-1\pm\rho$, so its normalization has genus one. Its discriminant is

```math
16\rho^4(\rho^2-1)^6(4\rho^2-1)^2.
```

The divisor of the rational function $a$ has the following orders:

| Base values of v | Geometric points | Order at each point |
|---|---:|---:|
| $\rho,-\rho$ | Two in total | +1 |
| $-1+\rho,-1-\rho$ | Two in total | −1 |
| 0 | Two | −1 |
| −1 | Two | +1 |
| Infinity | Two | 0 |

At each of the four ramification points of the quartic, $z$ has order one and the corresponding linear factor in $v$ has order two. Above $v=0,-1$, the value of $z^2$ is $A^2\rho^2\ne0$, so each fiber has two unramified points. At infinity, the numerator and denominator of $a$ have poles of the same order. There are no other zeros or poles.

There are exactly eight points at which $a$ has odd order. The quadratic cover is therefore geometrically connected and ramified at eight points. Riemann–Hurwitz gives

```math
2g(\widetilde{C}_{\rho,\delta})-2=8,
\qquad g(\widetilde{C}_{\rho,\delta})=5.
```

For $\rho=\pm1/2$, the quartic has a double root at $v=-1/2$. Set $H=z/(v+1/2)$. Its normalization is the conic

```math
H^2=-\frac34
\left(v-\frac12\right)
\left(v+\frac32\right),
```

and

```math
a=-\frac{H(v+1)}{v(v+3/2)}.
```

The function $a$ has order $+1$ at the point over $v=1/2$ and order $-1$ at the point over $v=-3/2$. It has order $-1$ at each of the two points over $v=0$, and order $+1$ at each of the two points over $v=-1$. Its orders over $v=-1/2$ and at infinity are zero. The quadratic cover is connected and has six branch points over a curve of genus zero. Therefore

```math
2g-2=2(-2)+6=2,
\qquad g=2.
```

In every admissible case, only finitely many covers occur, each of genus at least two. Faltings's theorem and Equation (E2) prove finiteness. Permuting the entries only takes a finite union.

The square-denominator condition is used precisely to reduce the possibilities to finitely many square classes $\delta$. The result does not bound the number of sextuples above one seed.

### E.3. Fixing a rational isomorphism class

Fix a nondegenerate S3 triple $\lbrace a,b,c\rbrace$, with signed roots $r,s,t$ satisfying $rs+rt+st=0$. Write

```math
E:\quad y^2=(x+ab)(x+ac)(x+bc),
```

and $S=(1,rst)$.

**Theorem.** There are only finitely many rational S3 triples whose induced elliptic curves, with their origins at infinity and their special points of order three marked, are isomorphic to $(E,S)$ over $\mathbb{Q}$. No denominator condition is needed. The same conclusion holds when the point of order three is not marked.

**Proof.** An isomorphism between monic Weierstrass equations with no $xy$ or $y$ term has the form

```math
x'=u^2x+d,\qquad y'=u^3y,
\qquad u\in\mathbb{Q}^{\times}.
```

If it takes $S$ to the marked point $S'$, then $d=1-u^2$. After a suitable ordering, the products in the new triple are

```math
\begin{aligned}
A_u&=u^2r^2-1,\\
B_u&=u^2s^2-1,\\
C_u&=u^2t^2-1.
\end{aligned}
```

Thus $w=a'b'c'$ satisfies

```math
\mathcal{C}:\quad
w^2=(u^2r^2-1)(u^2s^2-1)(u^2t^2-1).
```

Conversely, a rational point with $u\ne0$ and $w\ne0$ gives

```math
a'=\frac{A_uB_u}{w},\qquad
b'=\frac{A_uC_u}{w},\qquad
c'=\frac{B_uC_u}{w}.
```

The signed roots are $ur,us,ut$, so the harmonic relation persists. The entries are distinct because $r^2,s^2,t^2$ are distinct. The displayed coordinate change gives the required isomorphism.

The polynomial defining $\mathcal{C}$ has six simple roots

```math
\pm1/r,\qquad\pm1/s,\qquad\pm1/t.
```

Its smooth projective normalization has genus two. Faltings gives finitely many rational points, and each point determines a triple, up to finitely many orderings. This proves the marked statement.

For the unmarked statement, the identity component of a real elliptic curve is a circle, and its component group has order at most two. Hence the real group has exactly three points killed by three. An isomorphism over $\mathbb{Q}$ must therefore take $S$ to $S'$ or $-S'$. Composing with negation reduces to the marked case.

#### The two elliptic quotients

The involutions $(u,w)\mapsto(-u,w)$ and $(u,w)\mapsto(-u,-w)$ have elliptic quotients. The quotient by the second is the original curve, under

```math
x=1-u^{-2},\qquad y=w/u^3.
```

The first quotient, with $v=u^2$, is

```math
w^2=(r^2v-1)(s^2v-1)(t^2v-1).
```

Lifting a rational point of either quotient requires an additional square condition. For the explicit seed, a triple produced by this mechanism can be made entirely positive by choosing the sign of $w$ if and only if

```math
\lvert u\rvert\gt\frac{13225}{8567}.
```

Indeed, positivity requires all three pairwise products to be positive, which is equivalent to this bound. Square reduced denominators impose a separate condition. The finiteness theorem is not an effective determination of all points on $\mathcal{C}$.

### E.4. Four fixed common entries are impossible in an infinite family

**Theorem.** Let $a,b,c,d$ be four distinct nonzero rational numbers. Only finitely many rational $z$ make all of

```math
1+az,\quad1+bz,\quad1+cz,\quad1+dz
```

rational squares. The four fixed entries need not form a Diophantine quadruple.

**Proof.** Choose $u\in\mathbb{Q}$ with $u^2=1+dz$. Multiplying the other three square relations gives a rational point on

```math
\mathcal{C}:\quad
v^2=\prod_{h\in\{a,b,c\}}
\left(1+\frac h d(u^2-1)\right).
```

The roots of the polynomial of degree six are specified by

```math
\begin{aligned}
u^2&=1-d/a,\\
u^2&=1-d/b,\\
u^2&=1-d/c.
\end{aligned}
```

The three right sides are nonzero and distinct. There are six simple roots, so the normalization has genus two. Faltings gives finitely many rational points, and $z=(u^2-1)/d$ gives finitely many extenders.

It follows that only finitely many Diophantine sextuples can contain one fixed quadruple: their two additional members must be chosen from a finite set. The fixed common triple in the main theorem consequently has the largest possible cardinality for an infinite family.

There is also a conclusion without fixing the common entries beforehand: every infinite family of distinct rational Diophantine sextuples contains two whose intersection has at most three elements. To see this, use the following elementary fact. Every infinite family of distinct sets of one fixed finite size has an infinite subfamily whose pairwise intersections equal the same set $K$.

The proof is by induction on the size. If an element occurs in infinitely many sets, restrict to those sets, remove that element, and apply the induction hypothesis. Otherwise each element belongs to only finitely many sets. One can then choose pairwise disjoint sets successively, since the finite union of those already chosen excludes only finitely many candidates. This proves the fact.

If every pair of sextuples in the original infinite family met in at least four entries, the common set $K$ in such a subfamily would contain a fixed quadruple, contradicting the theorem. This does not exclude infinitely many isolated pairs whose common quadruple varies with the pair.

## Appendix F. A family with three integer indices

The elliptic curve of the explicit seed has three points independent modulo torsion. They give a larger family with the same fixed triple and the same exact intersections. The independence certificate uses five square-class functionals; a separate descent proves that the rank is exactly three.

### F.1. Two further rational points

Besides $P=(0,q)$, take the points $Q,R$ with abscissas

```math
x(Q)=\frac{118865200282078346}{32641344907359375}
```

and

```math
x(R)=
\frac{715180227553163929644967691043467}
{23633060176849575897290495762200}.
```

In both cases choose the positive ordinate:

```math
y(Q)=\sqrt{f(x(Q))},\qquad
y(R)=\sqrt{f(x(R))}.
```

These square roots are rational. For example,

```math
y(Q)=
\frac{183417375632265107244875426099}
{21446028851064993812742187500}.
```

The exact numerator and denominator of $y(R)$, and the two on-curve equalities, are included in [the supplementary certificate](verify_supplementary.py). Thus the stated abscissas and the positive-ordinate convention determine the points without a sign ambiguity.

Use the roots $e_1,e_2,e_3$ in the order specified in C.2, and put $T_i=(e_i,0)$. For a finite point $U=(x,y)$ outside the two-torsion, define

```math
\delta(U)=[x-e_1,x-e_2,x-e_3]
```

in $(\mathbb{Q}^{\times}/\mathbb{Q}^{\times2})^3$. Set $\delta(O)=[1,1,1]$. At $T_i$, replace the coordinate that vanishes by

```math
\delta_i(T_i)=(e_i-e_j)(e_i-e_k),
```

and keep the other two coordinates as $e_i-e_j,e_i-e_k$.

The map $\delta$ is a homomorphism. Outside the exceptional cases, this is the line identity from Section 4.1. If the line passes through $T_i$,
let its other intersections be $V,W$, counted with multiplicity.
Differentiating the intersection identity at $e_i$ gives

```math
f'(e_i)=(e_i-x(V))(e_i-x(W)),
```

because the line has ordinate zero at $e_i$. This is precisely the stated exceptional rule for the ith coordinate. The other coordinates follow by evaluation. Vertical lines give $U+(-U)=O$, and their classes cancel. These arguments also cover lines through two points of order two.

### F.2. An independence certificate

Apply the following functionals to the classes of $T_1,T_2,P,Q,R$. The sign functional is one on negative numbers and zero on positive numbers. Every valuation is reduced modulo two.

| Functional | T1 | T2 | P | Q | R |
|---|---:|---:|---:|---:|---:|
| Sign of the second coordinate | 1 | 1 | 1 | 0 | 0 |
| Valuation at 2 of the first coordinate | 0 | 0 | 0 | 1 | 1 |
| Valuation at 3 of the second coordinate | 0 | 0 | 1 | 1 | 0 |
| Valuation at 7 of the first coordinate | 1 | 1 | 0 | 1 | 1 |
| Valuation at 13 of the first coordinate | 1 | 0 | 0 | 0 | 0 |

If $L_1,\ldots,L_5$ are the rows, the combinations

```math
\begin{aligned}
&L_5,\\
&L_2+L_4+L_5,\\
&L_1+L_2+L_4,\\
&L_1+L_2+L_3+L_4,\\
&L_1+L_3+L_4
\end{aligned}
```

are the five standard basis vectors, in order. The matrix has rank five over $\mathbb{F}_2$.

In particular, none of the three nonzero rational points of order two lies in $2E(\mathbb{Q})$: otherwise its class would be trivial, contradicting the independence of $\delta(T_1),\delta(T_2)$. Hence there is no rational point of order four, and the primary part of the torsion at two is exactly $E(\mathbb{Q})[2]$. A point of odd order maps trivially under $\delta$. The image of all torsion is therefore contained in the space spanned by $\delta(T_1),\delta(T_2)$.

Suppose a nontrivial integer combination of $P,Q,R$ were torsion. Divide its coefficients by their largest common power of two. The resulting point is still torsion, and at least one coefficient is odd. Applying $\delta$ gives a nontrivial relation among the five classes in the table, a contradiction. Thus $P,Q,R$ are independent modulo torsion and

```math
\mathrm{rank}\,E(\mathbb{Q})\ge3.
```

This lower bound is sufficient for the enlarged construction; no assertion that these points generate the full free group is needed.

### F.3. The enlarged family

For integers $m\ge0$ and $n,k\in\mathbb{Z}$ with $(m,n,k)\ne(0,0,0)$, define

```math
T_{m,n,k}=(2m+1)P+2nQ+2kR
```

and

```math
d_{m,n,k;j}=\frac{x(T_{m,n,k}+jS)}q,
\qquad j\in\{-1,0,1\}.
```

The sextuple is

```math
\begin{aligned}
\mathcal{A}_{m,n,k}=
\{&a,b,c,\\
&d_{m,n,k;-1},d_{m,n,k;0},d_{m,n,k;1}\}.
\end{aligned}
```

To apply the two line identities, put

```math
V=mP+nQ+kR-jS.
```

Since $3S=O$,

```math
P+2V=T_{m,n,k}+jS.
```

Independence of $P,Q,R$ makes $V$ nontorsion and excludes $2V=\pm P$, so all lines and divisions in Section 4 remain nondegenerate. The fifteen products plus one are squares, and the denominator lemma gives square denominators.

No new entry is zero: the equality $T_{m,n,k}+jS=\pm P$ would force $(m,n,k)=(0,0,0)$ or $m=-1$, both excluded. The obstruction modulo $37$ continues to exclude coincidences with $a,b,c$.

A coincidence between new entries of two sextuples would give

```math
T_{m,n,k}+jS
=\pm\bigl(T_{m',n',k'}+iS\bigr).
```

The positive sign forces the three indices to agree, and then $j=i$. The negative sign forces $m+m'+1=0$, which is impossible. Thus distinct index triples satisfy

```math
\mathcal{A}_{m,n,k}\cap\mathcal{A}_{m',n',k'}
=\{a,b,c\}.
```

The family of the main theorem is the subfamily $n=k=0$, $m\ge1$.

### F.4. A smaller explicit second sextuple

The point $P+2Q$, corresponding to $(m,n,k)=(0,1,0)$, adds the following three values to the fixed triple:

```math
-\frac{N_1}{D_1^2},\qquad
-\frac{N_2}{D_2^2},\qquad
-\frac{N_3}{D_3^2}.
```

The positive integers in these fractions are defined by

```math
\begin{aligned}
N_1={}&36426142763567145217\cdot10^{20}\\
&+8996195817234991375,\\
D_1={}&22076885067273555378.
\end{aligned}
```

```math
\begin{aligned}
N_2={}&38343008162824858334\cdot10^{20}\\
&+26463792972262076287,\\
D_2={}&64155388478351926480.
\end{aligned}
```

```math
\begin{aligned}
N_3={}&29019772080589414220149\cdot10^{20}\\
&+94796666003584192375,\\
D_3={}&3085856622816817252138.
\end{aligned}
```

All fractions are in lowest terms. Together with the first example in Section 7, they give an explicit pair whose exact intersection and thirty square relations are checked by [the supplementary certificate](verify_supplementary.py). The largest reduced numerator or denominator in this second example has 43 digits; the example obtained from $5P$ has 74.

### F.5. The rank is exactly three

We now prove the upper bound by necessary local conditions in a descent through a 2-isogeny. Together with F.2, this proves

```math
\mathrm{rank}\,E(\mathbb{Q})=3.
```

#### An integral model and its factorizations

In the notation of C.2, let $L=115216200$. The rational invertible transformation

```math
X=L^2(x-e_2),\qquad Y=L^3y
```

gives

```math
\begin{aligned}
F:\quad Y^2&=X(X-U)(X-V)\\
&=X^3+AX^2+BX,
\end{aligned}
```

where

```math
\begin{aligned}
U&=-42226848743041375,\\
V&=6488289157800609,\\
A&=35738559585240766,\\
B&=UV.
\end{aligned}
```

The relevant prime factorizations are

```math
\begin{aligned}
B={}&-3^6 5^3 7^3 23^6\\
&\cdot137\cdot227\cdot659^3\cdot6653
\end{aligned}
```

and

```math
\begin{aligned}
D&=A^2-4B=(U-V)^2\\
&=2^{20}11^{12}13^6 17^2 719^2.
\end{aligned}
```

The companion curve is

```math
F':\quad Y^2=X^3+A'X^2+B'X,
```

with $A'=-2A$ and $B'=D$.

#### The index computed by the descent

On a curve $F_{A,B}$ with $B(A^2-4B)\ne0$, define the square-class homomorphism by

```math
\begin{aligned}
\delta(O)&=1,\\
\delta((0,0))&=[B],\\
\delta((X,Y))&=[X]\quad(X\ne0).
\end{aligned}
```

The line-intersection identity at $X=0$ proves multiplicativity. For a line through $(0,0)$, differentiate the same identity to obtain the class $[B]$.

The isogeny to $F'$ and its dual are

```math
\phi(X,Y)=
\left(X+A+\frac BX,
Y\left(1-\frac B{X^2}\right)\right)
```

and

```math
\widehat{\phi}(X',Y')=
\left(\frac{X'-2A+D/X'}4,
\frac{Y'(1-D/X'^2)}8\right).
```

They satisfy $\widehat{\phi}\phi=[2]$. The kernel of $\delta$ is $\widehat{\phi}(F'(\mathbb{Q}))$. Indeed, the first coordinate of the dual image is $(Y'/(2X'))^2$. Conversely, write $X=u^2\ne0$ and $Y=uv$. The curve equation becomes

```math
v^2=u^4+Au^2+B.
```

A rational preimage is obtained from

```math
X'=A+2u^2\pm2v,\qquad Y'=\pm2uX',
```

with compatible signs. The point $(0,0)$ has a rational preimage precisely when $B$ is a square. The same verification on the companion curve gives $\ker\delta'=\phi(F(\mathbb{Q}))$.

Write

```math
d_F=\lvert\mathrm{im}\,\delta\rvert,
\qquad d_{F'}=\lvert\mathrm{im}\,\delta'\rvert.
```

Here $F(\mathbb{Q})[2]$ has four elements, and $(0,0)$ on $F'$ is the image of $(U,0)$. Thus the kernel of the dual isogeny lies in the image of $\phi$. The two indices multiply without an extra factor:

```math
[F(\mathbb{Q}):2F(\mathbb{Q})]=d_Fd_{F'}.
```

By Mordell–Weil, the left side is $2^{r+2}$. Consequently,

```math
2^r=\frac{d_Fd_{F'}}4.
```

Every class in the image of $\delta$ has a signed squarefree integer representative supported on the primes dividing $B$. If a prime $p$ does not divide $B$, a negative valuation of $X$ gives the unique minimum $3v_p(X)$ on the right side of the curve equation; a positive valuation gives the unique minimum $v_p(X)$. Both must be even. This also proves that the indices are finite. The same argument applies to the companion curve.

#### Two local criteria at odd primes

**Node criterion.** Suppose $p$ is odd, $v_p(B)=0$, $p$ divides $A^2-4B$, and $-A/2$ is a nonzero square modulo $p$. Then every representative $d$ of a class in the image of $\delta$ satisfies $(d/p)=1$, where the parentheses denote the Legendre symbol.

For $v_p(X)\lt0$, the dominant cubic term forces the unit part of $X$ to be a square modulo $p$.
For $v_p(X)\gt0$, the dominant term is $BX$, and $B$ is congruent to $(A/2)^2$, a nonzero square.
For $v_p(X)=0$, reduction gives

```math
Y^2=X(X+A/2)^2.
```

Away from the node, $X$ is a square. At the node, $X$ is congruent to $-A/2$, which is a square by hypothesis. The exceptional classes of $O$ and $(0,0)$ also satisfy the conclusion.

**Even-valuation criterion.** Suppose $p$ is odd, $A$ is a nonsquare unit modulo $p$, and $m=v_p(B)\gt0$ is even. Then $p$ appears in no squarefree representative of a class in the image of $\delta$.

Put $j=v_p(X)$. If $j\lt0$, the cubic term forces $j$ to be even. If $0\lt j\lt m$, the term $AX^2$ has strictly smallest valuation and nonsquare unit part, which is impossible. If $j\gt m$, the term $BX$ forces $m+j$ to be even. The cases $j=0,m$ already have even valuation, as do the exceptional classes. This proves the criterion.

#### At most 32 classes on the first curve

The integral roots satisfy

```math
U\equiv V\equiv1\quad(\mathrm{mod}\,8),
```

and $v_2(U-V)=10$.
These facts force every class in the image of $\delta$ to be trivial in the square-class group of $\mathbb{Q}_2$.

To prove this, take $X\ne0,U,V$. Since $B$ is odd, $v_2(X)$ is even. When this valuation is nonzero,

```math
v_2(X-U)=\min(v_2(X),0).
```

Hence the ratio

```math
\frac{X-V}{X-U}=1+\frac{U-V}{X-U}
```

is a unit congruent to one modulo eight, and is therefore a square in $\mathbb{Q}_2$.
When $v_2(X)=0$ but $X$ is not a square, its residue modulo eight is $3$, $5$, or $7$.
Then $v_2(X-U)\le2$, and the same ratio is again a square. In either case,

```math
Y^2=X(X-U)^2\frac{X-V}{X-U}
```

forces $X$ to be a square, giving the claimed conclusion. The exceptional classes are $1,U,V,B=UV$, which are also squares in $\mathbb{Q}_2$.

The node criterion applies at $p=11,13$. The valuations of $D$ are respectively $12,6$, and $-A/2$ is a square in both residue fields. Every signed squarefree representative therefore satisfies

```math
d\equiv1\quad(\mathrm{mod}\,8),
\qquad(d/11)=(d/13)=1.
```

On the nine generators

```math
(-1,3,5,7,23,137,227,659,6653),
```

these conditions give the binary matrix

```math
M=\begin{pmatrix}
1&1&0&1&1&0&1&1&0\\
0&1&1&0&0&0&1&1&1\\
1&0&0&1&0&0&1&1&0\\
0&0&1&1&0&1&1&0&0
\end{pmatrix}.
```

The first two rows are the characters $(d-1)/2$ and $(d^2-1)/8$ modulo two; together they impose the residue one modulo eight. The last two are the quadratic characters at $11,13$. The minor consisting of the first four columns is invertible over $\mathbb{F}_2$.
There are at most $2^{9-4}=32$ possible classes, so $d_F\le32$.

#### Only one class on the companion curve

Since

```math
A'^2-4B'=16B\lt0,
```

the quadratic polynomial $X^2+A'X+B'$ is positive on the real line. Every finite point of $F'$ has $X\ge0$. Its square classes are positive and supported on $2,11,13,17,719$.

At $17$ and $719$, the valuation of $B'$ is two and $A'$ is a nonsquare unit. The even-valuation criterion excludes these primes. Hence any remaining representative is

```math
d'=2^{e_2}11^{e_{11}}13^{e_{13}},
\qquad e_i\in\{0,1\}.
```

The node criterion applies on the companion curve at $p=3,5,7$: none divides $B'$, each divides $A'^2-4B'$, and $-A'/2=A$ is a square in each residue field. The columns headed 2, 11, and 13 give their Legendre symbols at the prime in the first column.

| Prime | 2 | 11 | 13 |
|---:|---:|---:|---:|
| 3 | −1 | −1 | +1 |
| 5 | −1 | +1 | −1 |
| 7 | +1 | +1 | −1 |

Thus, over $\mathbb{F}_2$,

```math
\begin{aligned}
e_2+e_{11}&=0,\\
e_2+e_{13}&=0,\\
e_{13}&=0.
\end{aligned}
```

All exponents vanish. The identity class occurs, so $d_{F'}=1$. It follows that

```math
2^r\le\frac{32\cdot1}{4}=8,
\qquad r\le3.
```

The independent points in F.2 give the reverse inequality, proving rank exactly three. The points $P,Q,R$ therefore form an independent set of full rank. This does not assert that their subgroup is saturated or has index one in the free part.

#### Integer certificate

[The rank certificate](verify_rank.py) uses Python 3.8 or later, the standard library, and enabled assertions. It checks the coordinate transformation, the integer coefficients, prime factorizations, local characters, and ranks of both binary matrices. It also enumerates the 32 surviving classes on the first curve and the single surviving class on the companion curve.

```text
python verify_rank.py
```

Only necessary local conditions are used for the upper bound. It is not necessary to prove separately that all 32 surviving classes have rational representatives: the independent points already force equality in the final rank bound. The mathematical implications of the finite calculations are the descent and local arguments proved above.

## References for these appendices

Gerd Faltings. *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*. Inventiones Mathematicae 73 (1983), 349–366. DOI: 10.1007/BF01388432. Used for the four finiteness theorems in Appendix E.

Joseph H. Silverman. *The Arithmetic of Elliptic Curves*. Second edition. Graduate Texts in Mathematics 106, Springer, 2009. Chapters II, VI, and VIII. DOI: 10.1007/978-0-387-09494-6. Used for standard facts on smooth curves, real elliptic groups, and the Mordell–Weil theorem. The particular descent formulas and the local conditions used here are proved explicitly.
