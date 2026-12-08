# Appendix I. A complete classification of a positive subfamily

[Main paper](README.md) · [Appendices G–H](appendices-g-h.md)

This appendix concerns positive S3 triples in which one member equals a regular extension of the triple itself. The parametrization in Section I.1 is complete for this subfamily after permuting the members. It does not parametrize all positive S3 seeds, or all seeds containing a strong member.

## I.1. Parametrization, positivity, and degeneracy

Let $z\gt1$
 and $W\gt0$
 be rational numbers satisfying

```math
\begin{aligned}
W^2&=9z^2+2z+9,\\
\tau&=\frac{z+1+W}{4(z-1)}.
\end{aligned}
```

Define

```math
\begin{aligned}
a&=(z-z^{-1})/2,\\
h&=(z+z^{-1})/2,\\
b&=z(1+\tau),\\
c&=(\tau-1)/z.
\end{aligned}
```

Then $h^2-a^2=1$
, and

```math
\begin{aligned}
F={}&2(z-1)^2\tau^2\\
&-(z^2-1)\tau-(z^2+1)=0.
\end{aligned}
```

The signed roots

```math
\begin{aligned}
r&=\tau(z-1),\\
s_1&=-\tau(z-1)/z,\\
t_1&=\tau
\end{aligned}
```

satisfy

```math
\begin{aligned}
r^2&=ab+1,\\
s_1^2&=ac+1,\\
t_1^2&=bc+1,\\
rs_1+rt_1+s_1t_1&=0.
\end{aligned}
```

Whenever the members are distinct, the triple is Diophantine and S3. More explicitly, put

```math
\begin{aligned}
f(x)&=(x+ab)(x+ac)(x+bc),\\
L(x)&=rs_1t_1-(r+s_1+t_1)(x-1).
\end{aligned}
```

The identity $f(x)-L(x)^2=(x-1)^3$
 shows that the tangent has triple intersection at $S=(1,rs_1t_1)$
. In addition,

```math
b+c+2abc+2rs_1t_1=-\tau F/z=0,
```

so $a$
 equals a regular extension of its own triple.

The inequality

```math
W^2-(3z-5)^2=16(2z-1)\gt0
```

implies $\tau\gt1$
. Thus all three members are positive. We have $b\gt a$
 and $b\gt c$
. Equality $a=c$
 requires $\tau=(z^2+1)/2$
, and

```math
F\left(z,\frac{z^2+1}{2}\right)
=\frac{z(z-2)(z^2+1)^2}{2}.
```

The unique degeneracy is therefore $z=2$
, giving $(a,b,c)=(3/4,7,3/4)$
.

**Completeness within the stated subfamily.** Conversely, suppose a positive S3 triple satisfies

```math
\begin{aligned}
a={}&a+b+c+2abc\\
&\pm2\sqrt{(1+ab)(1+ac)(1+bc)}.
\end{aligned}
```

The regular-extension identity gives

```math
\begin{aligned}
1+a^2
=\bigl(&a\sqrt{1+bc}\\
&\pm\sqrt{1+ab}\sqrt{1+ac}\bigr)^2.
\end{aligned}
```

Hence $h=\sqrt{1+a^2}$
 is rational. Put $\tau=\sqrt{1+bc}\gt1$
. Squaring the regular-extension condition and simplifying yields

```math
(b+c-2a)^2=4h^2\tau^2.
```

The negative sign would give $b+c=2a-2h\tau\lt0$
, which is impossible. Consequently $b+c=2a+2h\tau$
. The discriminant of the quadratic with roots $b,c$
 is $4(h+a\tau)^2$
, and, after interchanging these roots,

```math
\begin{aligned}
b&=(a+h)(1+\tau),\\
c&=(h-a)(\tau-1).
\end{aligned}
```

These are the displayed formulas with $z=a+h\gt1$
.

The magnitudes of the roots of $1+ab$
 and $1+ac$
 have ratio $z$
. If their signs in the harmonic relation were equal, solving that relation would give

```math
\tau=\frac{z-1\pm\sqrt{9z^2-2z+9}}
 {4(z+1)}.
```

Both values lie strictly between $-1$
 and $1$
, contrary to $\tau\gt1$
. The signs must be opposite. The harmonic relation then gives $F=0$
, whose unique positive root is the formula for $\tau$
 above. This proves completeness.

## I.2. A genus-three model and square denominators

First impose the branch

```math
z=2s^2,\qquad z-1=k^2.
```

The conic $2s^2-k^2=1$
 has the complete rational parametrization

```math
\begin{aligned}
s&=\frac{t^2-2t+2}{t^2-2},\\
k&=\frac{-t^2+4t-2}{t^2-2}.
\end{aligned}
```

It comes from the lines $k-1=t(s-1)$
. The value $t=2$
 is the tangent at the base point; $t=\infty$
 gives $(s,k)=(1,-1)$
. The conic forces $z\gt1$
, since $k=0$
 would require $s^2=1/2$
.

With $Z=W(t^2-2)^2$
, the remaining equation becomes

```math
\begin{aligned}
\mathcal{C}:\quad Z^2={}&49t^8-304t^7+1096t^6\\
&-2848t^5+5016t^4\\
&-5696t^3+4384t^2\\
&-2432t+784.
\end{aligned}
```

The discriminant is $2^{96}3^8 5^6$
, so the smooth projective curve has genus three. Eight rational points are immediately visible:

```math
\begin{gathered}
(0,\pm28),\qquad(1,\pm7),\\
(2,\pm28),\qquad\infty_+,\infty_-.
\end{gathered}
```

At the two points at infinity, $Z/t^4$
 tends to $7$
 and $-7$
. These eight points are exactly the points above $z=2$
, because

```math
\begin{aligned}
&(t^2-2t+2)^2-(t^2-2)^2\\
&\qquad=-4t(t-1)(t-2).
\end{aligned}
```

Any other rational point would, on taking $W=\lvert Z\rvert/(t^2-2)^2$
, give a positive nondegenerate triple of Section I.1.

To determine its reduced denominators, write $\lvert s\rvert=m/n$
 in lowest terms, with $m,n$
 positive integers. There are integers $h_0\ne0$
 and $K\gt0$
 such that

```math
\begin{aligned}
h_0^2&=2m^2-n^2,\\
W&=K/n^2,\\
K^2&=36m^4+4m^2n^2+9n^4.
\end{aligned}
```

Primitivity and the first equation modulo eight imply that $m,n,h_0$
 are odd and pairwise coprime. The members are

```math
a=\frac{4m^4-n^4}{4m^2n^2},
```

```math
b=\frac{m^2(10m^2-3n^2+K)}{2n^2h_0^2},
```

```math
c=\frac{n^2(-6m^2+5n^2+K)}{8m^2h_0^2}.
```

No odd prime cancels from any denominator. If $p\mid m$
, the parenthesis in the numerator of $c$
 is congruent to $2n^2$
 or $8n^2$
 modulo $p$
. If $p\mid n$
, the parenthesis in the numerator of $b$
 is congruent to $4m^2$
 or $16m^2$
. If $p\mid h_0$
, both parentheses are congruent to $K+4m^2$
. Cancellation would then require both

```math
\begin{aligned}
K^2&\equiv16m^4\quad(\mathrm{mod}\ p),\\
K^2&\equiv80m^4\quad(\mathrm{mod}\ p),
\end{aligned}
```

which is impossible for an odd prime. The numerator of $a$
 is coprime to its denominator.

At two, $K^2\equiv1$
 modulo sixteen, so $K\equiv1$
 or $7$
 modulo eight. Each parenthesis is divisible by eight in the first case and congruent to six modulo eight in the second. Thus the reduced denominators are exactly as follows.

| Member or case | Reduced denominator |
|---|---|
| $a$ | $(2mn)^2$ |
| $b$ | $(nh_0)^2$ |
| $c$, with $K\equiv1$ modulo eight | $(mh_0)^2$ |
| $c$, with $K\equiv7$ modulo eight | $(2mh_0)^2$ |

## I.3. Complete exclusion of the other denominator branches

Write $z=u/v\gt1$
 in lowest terms. Since

```math
a=\frac{u^2-v^2}{2uv},
```

no odd prime dividing $uv$
 cancels. A square reduced denominator for $a$
 forces the odd parts of $u$
 and $v$
 to be squares. If both are odd, $z=s^2$
; if one is even, its valuation at two is odd, giving $z=2s^2$
. These are the only possibilities.

For the second branch write $\lvert s\rvert=m/n$
 in lowest terms and set $D=2m^2-n^2\gt0$
. The formulas of Section I.2 remain valid with $D$
 in place of $h_0^2$
. An odd prime dividing $D$
 does not divide $mn$
, and the same simultaneous congruences with coefficients sixteen and eighty rule out cancellation. The odd part of $D$
 must therefore be a square. If $n$
 is odd, $D$
 is a square; if $n$
 is even, $v_2(D)=1$
 and $D$
 is twice a square. Hence the only remaining alternatives are

```math
z-1=k^2\qquad\text{or}\qquad z-1=2k^2.
```

The first was treated in Section I.2. We now exclude the other alternatives completely.

### A descent lemma

For integers $A,B$
 with $B(A^2-4B)\ne0$
, define

```math
\begin{aligned}
F_{A,B}:&\quad y^2=x^3+Ax^2+Bx,\\
F'&=F_{-2A,A^2-4B}.
\end{aligned}
```

The square-class homomorphism $\delta$
 takes the value $[x]$
 at a point with $x\ne0$
, the value $1$
 at $O$
, and the value $[B]$
 at $(0,0)$
. Every image class has a signed squarefree representative $d\mid B$
. Such a class requires coprime integers $u,v$
 satisfying

**Equation (I.1).**

```math
N^2=du^4+Au^2v^2+(B/d)v^4.
```

The isogeny is

```math
\phi(x,y)
=\left(x+A+B/x,\ y(1-B/x^2)\right).
```

The dual isogeny is the corresponding map for $F'$
, followed by $(x,y)\mapsto(x/4,y/8)$
. The line-intersection identity proves that $\delta$
 is a homomorphism, and the formulas give

```math
\begin{aligned}
\ker\delta&=\widehat\phi(F'(\mathbb{Q})),\\
\ker\delta'&=\phi(F_{A,B}(\mathbb{Q})),\\
\widehat\phi\phi&=[2].
\end{aligned}
```

For completeness, the abscissa of a dual image is $(Y/(2X))^2$
. Conversely, if $x=k^2\ne0$
, a preimage of $(x,y)$
 is obtained by setting

```math
\begin{aligned}
X&=2k^2+A+2y/k,\\
Y&=2kX.
\end{aligned}
```

If $(0,0)$
 has trivial square class, use $(A+2\sqrt B,0)$
 as a preimage. The kernel and image indices yield

```math
\begin{aligned}
&[F_{A,B}(\mathbb{Q}):2F_{A,B}(\mathbb{Q})]\\
&\quad=\frac{
 \lvert\mathrm{im}\,\delta\rvert
 \lvert\mathrm{im}\,\delta'\rvert
 \lvert F_{A,B}[2](\mathbb{Q})\rvert}{4}.
\end{aligned}
```

By the Mordell–Weil theorem,

```math
2^{\mathrm{rank}\,F_{A,B}}
=\frac{\lvert\mathrm{im}\,\delta\rvert
 \lvert\mathrm{im}\,\delta'\rvert}{4}.
```

### The two required rank computations

The following local obstructions to Equation (I.1) apply to primitive pairs.

The model column gives the pair of coefficients. The column d gives the square class, and m is the modulus. The entry "See text" refers to the valuation argument immediately below.

| Model | d | m | Residues |
|---|---:|---:|---|
| $(-1,-20)$ | 2 | 8 | $2,6,7$ |
| $(2,81)$ | 3 | 81 | See text |
| $(10,45)$ | 3 | 16 | $3,7,11,12,15$ |
| $(-20,-80)$ | $-1$ | 3 | $2$ |
| $(-20,-80)$ | 2 | 16 | $2,6,8$ |
| $(-20,-80)$ | $-2$ | 16 | $2,8,14$ |

For the second row the equation is

```math
N^2=3u^4+2u^2v^2+27v^4.
```

If neither $u$
 nor $v$
 is divisible by three, the right-hand side is two modulo three. If $3\mid v$
, its valuation is one. If $v_3(u)=1$
, division by nine leaves a residue of two modulo three. If $v_3(u)\ge2$
, its valuation is three. All cases are excluded.

The points of order two provide known image classes. Multiplication by those classes reduces every remaining candidate to one of the excluded classes. For the models $(2,81)$
 and $(10,45)$
, the quadratic factor is positive on the real line, excluding negative abscissas and hence negative classes. We obtain

Both curves have rank zero. The first column gives the model coefficients; the other columns give the square-class images for the curve and its companion, respectively.

| Model | $\delta$ | $\delta'$ |
|---|---|---|
| $(-1,-20)$ | $\lbrace 1,-1,5,-5\rbrace$ | $\lbrace 1\rbrace$ |
| $(10,45)$ | $\lbrace 1,5\rbrace$ | $\lbrace 1,-5\rbrace$ |

For the first curve, reduction at each of seven and eleven has eight points. Its three nonzero points of order two have nontrivial square classes $-5,5,-1$
, so none is twice a rational point. There is no rational torsion of order four, and the reduction bounds give

```math
F_{-1,-20}(\mathbb{Q})
=\{O,(-4,0),(0,0),(5,0)\}.
```

For the second curve, the reductions at eleven and thirteen have eight and fourteen points. Injectivity of torsion of order prime to the residue characteristic gives

```math
F_{10,45}(\mathbb{Q})=\{O,(0,0)\}.
```

**The square branch.** The equation is

```math
W^2=9s^4+2s^2+9.
```

For $s\ne0$
, put

```math
U=2+\frac{6(W+3)}{s^2},\qquad V=6U/s.
```

Then $(U/4,V/8)$
 belongs to $F_{-1,-20}(\mathbb{Q})$
. Every finite point in the displayed list with $U\ne0$
 has $V=0$
, contradicting $V=6U/s$
. If $U=0$
, substituting $W=-3-s^2/3$
 into the quartic forces $s=0$
. This branch is impossible.

**The remaining twice-square branch.** The equation is

```math
W^2=36k^4+40k^2+20.
```

If $k\ne0$
, the point $(9k^2,9kW/2)$
 would lie on $F_{10,45}(\mathbb{Q})$
 with a nonzero abscissa, which is impossible. If $k=0$
, the equation requires $W^2=20$
. This branch is also impossible.

These exclusions concern only the subfamily parametrized in Section I.1.

## I.4. The remaining rational-point problem

It remains to determine whether $\mathcal{C}(\mathbb{Q})$
 contains a point beyond the eight listed in Section I.2. One additional point would produce a nondegenerate positive S3 seed with square reduced denominators. Section I.6 proves that there are no additional points. The structural calculations in Section I.5 supply the rank information needed for that proof. This auxiliary classification is independent of the affirmative solution to Problem 3.12.

## I.5. The Jacobian and its elliptic factors

Write

```math
\begin{aligned}
N&=t^2-2t+2,\\
D&=t^2-2,\\
K&=-t^2+4t-2.
\end{aligned}
```

Then $s=N/D$
, $k=K/D$
, $W=Z/D^2$
, and $2N^2-K^2=D^2$
.

### Three elliptic factors

Put $q_1=k/s$
 and $w_1=W/s^2$
. The following three maps have degree four:

```math
\begin{aligned}
E_A:&\quad y^2=x^3+4x^2+324x,\\
P_A&=(36s^2,36sW),
\end{aligned}
```

```math
\begin{aligned}
E_B:&\quad y^2=x^3+20x^2+180x,\\
P_B&=(9k^2,9kW),
\end{aligned}
```

```math
\begin{aligned}
E_C:&\quad y^2=x^3-10x^2+45x,\\
P_C&=(9q_1^2/4,9q_1w_1/8).
\end{aligned}
```

Their defining identities follow from

```math
\begin{aligned}
W^2&=36s^4+4s^2+9\\
&=9k^4+20k^2+20,\\
w_1^2&=9q_1^4-40q_1^2+80.
\end{aligned}
```

The pullbacks of the invariant differentials are nonzero constant multiples of

```math
\begin{aligned}
\frac{ds}{W}&=-2K\frac{dt}{Z},\\
\frac{dk}{W}&=-4N\frac{dt}{Z},\\
\frac{dq_1}{w_1}&=-2D\frac{dt}{Z}.
\end{aligned}
```

The determinant of the coefficient vectors of $N,K,D$
 is eight. Thus these three differentials are independent, and the induced homomorphism

```math
J(\mathcal{C})\longrightarrow E_A\times E_B\times E_C
```

is an isogeny over $\mathbb{Q}$
.

Each factor has rank at least one. On $E_A$
, the point $G_A=(6,48)$
 satisfies $x(4G_A)=729/196$
. On $E_B$
, the point $G_B=(9,63)$
 satisfies $x(2G_B)=121/196$
. Both abscissas have valuation $-2$
 at two, so the duplication argument of Section 2.2 proves infinite order. On $E_C$
, reduction at the good primes eleven and thirteen has sixteen and fourteen points. The torsion bounds therefore allow only order two, whereas $G_C=(5,10)$
 is not a point of order two. It follows that the Jacobian has rank at least three, equal to its genus.

### All three ranks are exactly one

The descent lemma of Section I.3 gives the following complete images.

A prime marks the companion curve. Each row lists the coefficients and the square-class image of the indicated factor.

| Factor | Model | Image |
|---|---|---|
| $E_A$ | $(4,324)$ | $\lbrace 1,6\rbrace$ |
| $E_A'$ | $(-8,-1280)$ | $\lbrace 1,-2,-5,10\rbrace$ |
| $E_B$ | $(20,180)$ | $\lbrace 1,5\rbrace$ |
| $E_B'$ | $(-40,-320)$ | $\lbrace 1,-1,5,-5\rbrace$ |
| $E_C$ | $(-10,45)$ | $\lbrace 1,5\rbrace$ |
| $E_C'$ | $(20,-80)$ | $\lbrace 1,-1,5,-5\rbrace$ |

The known classes come from $G_A$
, the points of order two, and the point $(-4,24)$
 on each of the last two companion curves. The first companion has points of order two at abscissas $0,40,-32$
, giving the classes $-5,10,-2$
. On all three original models the quadratic factor is positive on the real line, so negative classes are impossible. Among the signed squarefree divisors of $B$
 and $B'$
, the following exclusions suffice; multiplication by the known classes accounts for every other class.

As in Section I.3, d denotes the excluded square class and m the modulus.

| Model | d | m | Residues |
|---|---:|---:|---|
| $(4,324)$ | 2 | 16 | $2,8$ |
| $(-8,-1280)$ | $-1$ | 3 | $2$ |
| $(20,180)$ | 2 | 25 | $2,7,12,15,17,22$ |
| $(20,180)$ | 3 | 16 | $3,12$ |
| $(20,180)$ | 6 | 16 | $6,8,14$ |
| $(-40,-320)$ | 2 | 25 | $2,7,12,15,17,22$ |
| $(-10,45)$ | 3 | 16 | $3,7,8,11,15$ |
| $(20,-80)$ | 2 | 16 | $2,8,14$ |

For primitive pairs, every residue set is disjoint from the squares modulo the stated modulus. In either case modulo twenty-five, reduction modulo five gives $N^2\equiv2u^4$
. Thus $5\mid u$
 and $5$
 does not divide $v$
. The final term $(B/2)v^4$
 has valuation one at five, while the other terms have valuation at least three, contradicting a square.

The accompanying file `verify_supplementary.py` checks every local obstruction. The descent formula gives

```math
2^{\mathrm{rank}}=2\cdot4/4=2
```

for each elliptic factor. Hence

```math
\mathrm{rank}\,J(\mathcal{C})(\mathbb{Q})=3.
```

The usual sufficient inequality for classical Chabauty, rank strictly less than genus, does not apply. This does not prevent a determination of the rational points by other methods.

### A single quartic over a quadratic field

Let $\omega=\sqrt2$
, $L=\mathbb{Q}(\sqrt2)$
, and

```math
G=6N^2+4\omega ND+3D^2.
```

If $f(t)$
 is the degree-eight polynomial of Section I.2, then $G\overline G=f(t)$
. At every rational point of $\mathcal{C}$
, the value $G(t)$
 is a square in $L$
. Thus its coordinate $t$
 lifts to the single genus-one quartic

```math
V^2=G(t)\qquad\text{over }L.
```

Here is a justification accounting for all square classes. Homogenize $N,D$
 at a primitive integer pair. For any $a\in L$
 with norm $b^2$
, the identity

```math
a=\frac{(a+b)^2}{a+\overline a+2b}
```

shows that its square class has a rational representative; choose the sign of $b$
 to avoid a zero denominator. Both real embeddings of $G$
 are positive, so the representative may be chosen positive. The ideals generated by $G$
 and $\overline G$
 are coprime away from two and three: their difference is $8\omega ND$
, and the resultant of $N,D$
 is eight. At three both homogeneous polynomials are units for every primitive pair, and $G\equiv\omega ND$
 is a unit. Its square norm and this coprimality imply even valuations at every odd prime ideal. Since odd primes are unramified in $L$
, the positive rational representative has square class one or two. Both are squares in $L$
.

The leading coefficient is $9+4\sqrt2=(1+2\sqrt2)^2$
, so the points at infinity also lift. Explicitly, the quartic is

```math
\begin{aligned}
V^2={}&(9+4\omega)t^4-(24+8\omega)t^3\\
&+36t^2+(-48+16\omega)t\\
&+36-16\omega.
\end{aligned}
```

It has the point $(0,2-4\omega)$
. For a quartic $At^4+Bt^3+Ct^2+Dt+E$
, use the invariants

```math
\begin{aligned}
I&=12AE-3BD+C^2,\\
J&=72ACE+9BCD-27AD^2\\
&\quad-27B^2E-2C^3.
\end{aligned}
```

In this case $I=960$
 and $J=0$
. The Jacobian model $y^2=x^3-27Ix-27J$
, scaled by $(x,y)=(36x',216y')$
, becomes

```math
E_*:\quad y^2=x^3-20x.
```

Its rank over $L$
 is at least two. The rational point $P_1=(-4,4)$
 has $x(2P_1)=81/4$
. On the quadratic twist $y^2=x^3-80x$
, the point $P_2=(-4,16)$
 has $x(4P_2)=25921/36$
. The same valuation argument at two shows that both have infinite order. The latter point maps to $(-2,4\sqrt2)$
 on $E_*(L)$
 and changes sign under conjugation, whereas $P_1$
 is fixed. Applying conjugation to any relation and subtracting proves independence modulo torsion.

Thus the usual sufficient inequality for elliptic Chabauty on this cover, namely

```math
\mathrm{rank}\,E_*(L)\lt[L:\mathbb{Q}],
```

also fails. The reduction to this single cover remains valid.

### The quadratic Chabauty inequality

The isogeny decomposition gives a Néron–Severi rank over $\mathbb{Q}$
 of at least three. Together with the exact Mordell–Weil rank, it satisfies the finiteness criterion of Balakrishnan and Dogra, Lemma 3.2:

```math
r=3\lt g+\rho-1,
\qquad g=3,\quad\rho\ge3.
```

That abstract criterion alone does not list the rational points. The next section performs the calculation explicitly. Two differences of elliptic local heights isolate every rational point using arithmetic modulo $11^2$
.

## I.6. Classification by two height equations

**Theorem I.6.** The eight points of Section I.2 are the complete rational-point set:

```math
\begin{aligned}
\mathcal{C}(\mathbb{Q})
=\{&(0,\pm28),(1,\pm7),\\
&(2,\pm28),\infty_+,\infty_-\}.
\end{aligned}
```

Consequently there is no nondegenerate positive S3 triple with square reduced denominators in which one member is a regular extension of the triple itself. Sections I.1–I.3 identify exactly this scope. Positive seeds outside this subfamily are not excluded.

The proof uses the exact ranks of Section I.5, cyclotomic 11-adic heights, and a finite certificate modulo $121$
. The analytic argument below explains why that finite calculation determines all rational points without a height bound. The external height-theoretic ingredients are the quadratic and local properties of canonical heights and the integral ordinary sigma function; the latter and its multiplication identity are given by Mazur, Stein, and Tate, Theorem 1.3 and equation (1.2) of the published version.

### I.6.1. Models, maps, and normalization

Use the following minimal equations, obtained from Section I.5 by integral translations:

```math
\begin{aligned}
E_A:&\quad y^2=x^3+x^2+319x-321,\\
E_B:&\quad y^2=x^3-x^2+47x-623,\\
E_C:&\quad y^2=x^3-x^2+12x+72.
\end{aligned}
```

The images in these coordinates are

```math
\begin{aligned}
P_A&=(36s^2+1,36sW),\\
P_B&=(9k^2+7,9kW),\\
P_C&=\left(\frac{9k^2}{4s^2}-3,
 \frac{9kW}{8s^3}\right).
\end{aligned}
```

Write $\log=\log_{11}$
 with $\log(11)=0$
, and let $L_i$
 be the elliptic logarithm associated with $dx/(2y)$
. Normalize the global height $H_i$
 as the sum of doubled local heights. For $p\ne11$
, the first identity below applies to points having nonsingular reduction in a minimal model. The duplication identity applies whenever both $P$
 and $2P$
 are different from $O$
.

**Equation (I6.1).**

```math
\begin{aligned}
\lambda_{i,p}(P)
&=-\min\{v_p(x(P)),0\}\log p,\\
\lambda_{i,p}(2P)
&=4\lambda_{i,p}(P)\\
&\quad+2v_p(2y(P))\log p.
\end{aligned}
```

At eleven, on the formal group, $\lambda_{i,11}(P)=-2\log\sigma_i(P)$
, where $\sigma_i$
 is the canonical ordinary sigma function. Its multiplication identity is as follows; the sign convention for the division polynomial does not affect the logarithm.

**Equation (I6.2).**

```math
\sigma_i(nP)=\sigma_i(P)^{n^2}\psi_n(P).
```

These normalizations give a quadratic global height: $H_i(nP)=n^2H_i(P)$
. Since each factor has rank one, there is a constant $\alpha_i\in\mathbb{Q}_{11}$
 such that

**Equation (I6.3).**

```math
H_i(P)=\alpha_i L_i(P)^2
\qquad(P\in E_i(\mathbb{Q})).
```

A saturated generator is unnecessary. Any rational point with nonzero logarithm determines $\alpha_i$
. We use

**Equation (I6.4).**

```math
\begin{aligned}
Q_A&=(37,252),\\
Q_B&=(16,63),\\
Q_C&=(-3/4,63/8).
\end{aligned}
```

### I.6.2. Contributions away from eleven

Set $L_p=\log_{11}p$
. The duplication abscissas in this subsection are calculated on the original models of Section I.5; integral translations preserve the local heights away from eleven.

**Minimality.** The discriminants are

```math
\begin{aligned}
\Delta_A&=-2^{16}3^8\cdot5,\\
\Delta_B&=-2^{14}3^4 5^3,\\
\Delta_C&=-2^8 3^4 5^3.
\end{aligned}
```

Their fourth invariants are

```math
\begin{aligned}
c_{4,A}&=-2^6\cdot239,\\
c_{4,B}&=-2^6\cdot35,\\
c_{4,C}&=-2^4\cdot35.
\end{aligned}
```

At three these are units; at five their valuations are zero, one, and one. At two, a smaller scale for the first or second model would require an integral equation with $v_2(c_4)=2$
. This is impossible because $c_4=b_2^2-24b_4$
 is either odd or divisible by sixteen for an integral Weierstrass equation. For the third model, $v_2(\Delta_C)\lt12$
 already prevents a smaller scale. All three models are therefore minimal.

The displayed equations use $X_A=x_A+1$
, $X_B=x_B+7$
, and $X_C=x_C-3$
, with the ordinates unchanged. In particular, the translated coordinate for the third image is $X_C=9k^2/(4s^2)-3$
.

**Local integrality.** At two, a pole of $s$
 would give a negative odd valuation for $2s^2$
, incompatible with $k^2=2s^2-1$
. Reduction modulo eight then forces $s,k$
 to be odd; the equation for $W$
 forces $W$
 to be odd. At three and five, a pole would require two to be a square in the residue field, which it is not. At three, $s\equiv0$
 would force $k^2\equiv-1$
, so $s,k,W$
 are units. At five, $k\equiv0$
 would require $s^2\equiv3$
, so $k$
 is a unit. Projective poles would likewise require $\sqrt2$
 in these local fields and supply no additional cases.

**The prime two.** Duplication gives

```math
x(2P_A)
=\frac{81(4s^4-1)^2}{4s^2W^2}.
```

Thus $v_2(x(2P_A))=-2$
 and $v_2(2y(P_A))=3$
. Equation (I6.1) gives $\lambda_{A,2}=-L_2$
. The original abscissa of $P_B$
 is odd, and the derivative of its cubic is a unit, so $\lambda_{B,2}=0$
. Finally $v_2(X_C)=-2$
, giving $\lambda_{C,2}=2L_2$
.

**The prime three.** Put $h=v_3(4s^4-1)\ge1$
. On the first factor,

```math
\begin{aligned}
v_3(x(2P_A))&=4+2h,\\
v_3(y(2P_A))&=4+h,\\
v_3(x(4P_A))&=-2h.
\end{aligned}
```

The middle identity follows from the dominant term $324x$
; the last follows by duplication. Applying Equation (I6.1) twice gives $\lambda_{A,3}=-3L_3/2$
. Continuity extends this constant to local points with $4s^4-1=0$
.

On the other original models,

```math
x(2P_B)
=\frac{(9k^4-20)^2}{4k^2W^2},
```

```math
x(2P_C)
=\frac{(9k^4-80s^4)^2}{16s^2k^2W^2}.
```

Both doubled images have nonsingular reduction at three: their abscissas are units and the cubic derivatives are nonzero. Since $v_3(2y(P_B))=v_3(2Y_C)=2$
, Equation (I6.1) yields

```math
\lambda_{B,3}=\lambda_{C,3}=-L_3.
```

In the translated third model $v_3(X_C)=1$
; translation does not change the conclusion.

**The prime five.** The unique singularity of the original first model is $(3,0)$
, whereas the abscissa of its image reduces to a square. The original second and third models are singular only at $(0,0)$
. Because $k$
 is a unit,

```math
\lambda_{A,5}=\lambda_{B,5}=0.
```

If $r=v_5(s)=0$
, then $\lambda_{C,5}=0$
 as well. If $r\gt0$
, then $v_5(X_C)=-2r$
 and $\lambda_{C,5}=2rL_5$
. Its contribution to the compensated difference $\lambda_A-\lambda_C+2rL_5$
 is zero.

**All other primes.** Away from two, three, five, and eleven, the curves have good reduction. Writing $r=v_p(s)$
, the exhaustive possibilities are:

The columns A, B, and C give the local heights divided by the corresponding logarithm, in the same order as the three elliptic factors.

| Case | $v_p(k)$ | A | B | C |
|---|---:|---:|---:|---:|
| $r\lt0$ | $r$ | $-2r$ | $-2r$ | 0 |
| $r=0$ | $\ge0$ | 0 | 0 | 0 |
| $r\gt0$ | 0 | 0 | 0 | $2r$ |

Thus the first local difference vanishes, as does the second compensated difference:

```math
\begin{aligned}
\lambda_{A,p}-\lambda_{B,p}&=0,\\
\lambda_{A,p}-\lambda_{C,p}
+2rL_p&=0.
\end{aligned}
```

The compensated differences extend across common zeros and poles. No other prime contributes. Summing away from eleven gives the two constants

```math
\begin{aligned}
\Omega_{AB}&=-L_2-\tfrac{1}{2}L_3,\\
\Omega_{AC}&=-3L_2-\tfrac{1}{2}L_3.
\end{aligned}
```

For the control points, where $s^2=k^2=1$
 and $W^2=49$
, the individual sums away from eleven are

```math
\begin{aligned}
c_{A,0}&=-L_2-\tfrac{3}{2}L_3,\\
c_{B,0}&=-L_3,\\
c_{C,0}&=2L_2-L_3.
\end{aligned}
```

### I.6.3. Two functions vanishing at every rational point

The local identities and Equation (I6.3) show that every rational point of $\mathcal{C}$
 satisfies the following two equations.

**Equation (I6.5).**

```math
\begin{aligned}
F_{AB}={}&\alpha_A L_A(P_A)^2
-\alpha_B L_B(P_B)^2\\
&-\lambda_{A,11}(P_A)
+\lambda_{B,11}(P_B)\\
&-\Omega_{AB}=0,
\end{aligned}
```

```math
\begin{aligned}
F_{AC}={}&\alpha_A L_A(P_A)^2
-\alpha_C L_C(P_C)^2\\
&-\lambda_{A,11}(P_A)
+\lambda_{C,11}(P_C)\\
&+2\log s-\Omega_{AC}=0.
\end{aligned}
```

Here we use, for rational $s\ne0$
,

```math
\log s=\sum_{p\ne11}v_p(s)\log p.
```

The polynomials $N,K,D$
 do not vanish at rational points of the conic: a zero would require, respectively, a square root of $-1$
, two, or two in $\mathbb{Q}$
. Their leading coefficients are also nonzero, so the points at infinity cause no additional exception.

All three elliptic factors have good ordinary reduction at eleven. Each has sixteen points over $\mathbb{F}_{11}$, and its trace is negative four, which is not divisible by eleven.

The curve $\mathcal{C}$ has twenty-four residue disks. Twenty-two of these use the finite coordinates

```math
\begin{aligned}
r&=0,\ldots,10,\\
t&=r+11u,\\
u&\in\mathbb{Z}_{11}.
\end{aligned}
```

Each finite chart has two analytic choices of $Z$.

The remaining two disks use

```math
\begin{aligned}
\tau&=1/t=11u,\\
\widetilde Z&=Z/t^4.
\end{aligned}
```

The polynomial $f$
 is a nonzero square at every residual value of $t$
, and its leading coefficient is forty-nine. The certificate checks these statements, as well as the fact that $N,D,K,Z$
 are units in the appropriate coordinates throughout all twenty-four disks. Consequently every elliptic image is integral at eleven and has unit ordinate.

### I.6.4. Why arithmetic modulo 121 is sufficient

Fix one residue disk and let $\delta=11u$
 be its local coordinate, with $\delta=t-r$
 in a finite chart and $\delta=\tau$
 at infinity. All coordinates of the elliptic maps are integral power series in $\delta$
. Put $n=16$
. Every image $P$
 satisfies $nP\equiv O$
 modulo eleven. The division polynomials give

```math
\begin{aligned}
x(nP)&=\frac{\phi_n(P)}{\psi_n(P)^2},\\
y(nP)&=\frac{\omega_n(P)}{\psi_n(P)^3},\\
z(nP)&=-\frac{x(nP)}{y(nP)}\\
&=-\frac{\phi_n(P)\psi_n(P)}{\omega_n(P)}.
\end{aligned}
```

On the disk, $\phi_n$
 and $\omega_n$
 are units. The certificate also verifies this at every residual image. Set $\eta=-\phi_n/\omega_n$
. The ordinary sigma function is integral and odd, so

```math
\sigma_i(z)/z\in1+z^2\mathbb{Z}_{11}[[z]].
```

It follows that even when $\psi_n(P)=0$
, the quotient below extends as an integral analytic unit.

**Equation (I6.6).**

```math
\frac{\sigma_i(z(nP))}{\psi_n(P)}
=\frac{\sigma_i(z(nP))}{z(nP)}\eta(P).
```

The local height is therefore given by

**Equation (I6.7).**

```math
\lambda_{i,11}(P)
=-\frac2{256}\log\left(
 \frac{\sigma_i(z(16P))}{\psi_{16}(P)}\right).
```

This also defines the continuation through points with $16P=O$
. No singularity occurs inside a residue disk.

The logarithm of an integral analytic unit, after substituting $\delta=11u$
 and dividing by eleven, is an integral restricted power series whose reduction modulo eleven has degree at most one. To see this, the constant logarithm lies in $11\mathbb{Z}_{11}$
. In degree $j\ge2$
, integration or the logarithmic expansion can introduce denominators, but the coefficient valuation after division by eleven is at least $j-1-e_j$
, where $e_j$
 is the largest integer satisfying $11^{e_j}\le j$
. For $j\ge2$
 this gives

```math
j-1-e_j\ge1.
```

The same conclusion holds for $L_i(P)/11$
: its derivative in $\delta$
 is the integral pullback of $dx/(2y)$
, and

```math
L_i(P)=L_i(16P)/16\in11\mathbb{Z}_{11}.
```

It also holds for $\log(s)/11$
.

The control computations below give $v_{11}(\alpha_i)=-1$
. Hence

```math
F_{AB}/11,\ F_{AC}/11
\in\mathbb{Z}_{11}\langle u\rangle,
```

and their reductions have degree at most two. Only the terms $\alpha_iL_i^2/11$
 can contribute a quadratic term. This is a uniform analytic degree bound; it does not follow merely from finite interpolation.

To compute the reductions, it is unnecessary to calculate sigma coefficients or invoke a numerical height routine. The formal logarithm begins with $z$
 and has no quadratic term because $a_1=a_3=0$
. Since $z(16P)\in11\mathbb{Z}_{11}$
, Equation (I6.6) and the oddness of sigma yield the following congruences modulo eleven.

**Equation (I6.8).**

```math
\begin{aligned}
\frac{\lambda_{i,11}(P)}{11}
&\equiv-\frac2{256}\frac{\log\eta(P)}{11},\\
\frac{L_i(P)}{11}
&\equiv\frac{z(16P)}{16\cdot11}.
\end{aligned}
```

For a unit $v$
 known modulo $121$
, the required logarithm is

**Equation (I6.9).**

```math
\frac{\log v}{11}
\equiv10^{-1}\frac{v^{10}-1}{11}
\quad(\mathrm{mod}\ 11).
```

The numerator in the quotient is represented by an integer divisible by eleven. The resulting class modulo eleven is independent of that representative.

The control computations give

```math
\frac{\log2}{11}\equiv6,\qquad
\frac{\log3}{11}\equiv0
\quad(\mathrm{mod}\ 11),
```

and

| Factor | $L_i(Q_i)/11$ modulo eleven | $\lambda_{i,11}(Q_i)/11$ modulo eleven |
|---|---:|---:|
| A | 9 | 10 |
| B | 1 | 4 |
| C | 3 | 8 |

The exact formula

```math
11\alpha_i
=\frac{\lambda_{i,11}(Q_i)/11+c_{i,0}/11}
 {(L_i(Q_i)/11)^2}
```

and the constants from Section I.6.2 give

**Equation (I6.10).**

```math
\begin{aligned}
(11\alpha_A,11\alpha_B,11\alpha_C)
&\equiv(1,4,1),\\
(\Omega_{AB}/11,\Omega_{AC}/11)
&\equiv(5,4)
\end{aligned}
```

modulo eleven. In particular the height coefficients are nonzero and have valuation exactly $-1$
; no conjecture about a height regulator is being used.

### I.6.5. The finite table and uniqueness

The entries below are coefficient triples $(a,b,c)$
 for $au^2+bu+c$
 over $\mathbb{F}_{11}$
. Both analytic choices of $Z$
 give the same pair of polynomials in each chart.

The columns AB and AC give the two functions divided by eleven, in their displayed order. The last column lists their common roots.

| Chart | AB | AC | Roots |
|---|---|---|---|
| 0 | $(8,7,0)$ | $(6,9,0)$ | 0 |
| 1 | $(10,8,0)$ | $(2,4,0)$ | 0 |
| 2 | $(8,7,0)$ | $(6,9,0)$ | 0 |
| 3 | $(8,5,8)$ | $(3,2,8)$ | None |
| 4 | $(2,3,8)$ | $(9,10,8)$ | None |
| 5 | $(1,2,5)$ | $(1,5,1)$ | None |
| 6 | $(7,5,6)$ | $(4,1,2)$ | None |
| 7 | $(5,3,5)$ | $(5,4,6)$ | None |
| 8 | $(8,1,10)$ | $(3,6,7)$ | None |
| 9 | $(3,9,8)$ | $(3,2,7)$ | None |
| 10 | $(1,7,8)$ | $(1,10,6)$ | None |
| $\infty$ | $(10,3,0)$ | $(2,7,0)$ | 0 |

A rational point must therefore lie in one of the eight disks above $0,1,2,\infty$
, and must satisfy $u\equiv0$
 modulo eleven. The derivatives of the first reduced polynomial at zero are, respectively, $7,8,7,3$
, all units. Hensel's lemma for the integral restricted series $F_{AB}/11$
 gives at most one zero in each of these classes. The known rational point at the center is an exact zero of both functions by Equation (I6.5). It is therefore the only possible rational point in that disk. This proves Theorem I.6.

### I.6.6. The exact computational certificate

The accompanying file `verify_positive_subfamily.py` uses Python 3.8 or later, with assertions enabled, and only the standard library. It contains the three equations, the maps, the division-polynomial recurrences, and every expected coefficient in the table. It checks good ordinary reduction, all residual points, both analytic sheets, every required unit, and all eleven values of each reduced quadratic.

As a second arithmetic verification, it obtains the same division-polynomial coordinates by four successive duplications in projective coordinates. For a model

```math
y^2=x^3+Ax^2+Bx+C,
```

represent an affine point by $(X,Y,Z)$
 with $x=X/Z^2$
 and $y=Y/Z^3$
. The duplication formulas are

```math
\begin{aligned}
m&=3X^2+2AXZ^2+BZ^4,\\
Z'&=2YZ,\\
X'&=m^2-A(Z')^2-8XY^2,\\
Y'&=m(4XY^2-X')-8Y^4.
\end{aligned}
```

Starting from $(x,y,1)$
, four duplications produce $(\phi_{16},\omega_{16},\psi_{16})$
. The script checks agreement with the recursively evaluated division polynomials modulo $121$
 before calculating the logarithms and local heights. This second calculation introduces no inversion at a singular intermediate affine denominator.

The analytic degree bound in Section I.6.4 is essential: the arithmetic certificate verifies the stated quadratic reductions, while that bound and Hensel's lemma make the conclusion global. The result excludes the whole regular-self-extension subfamily of positive S3 triples with square reduced denominators and distinct members. It does not settle the existence of positive S3 seeds outside that subfamily.
