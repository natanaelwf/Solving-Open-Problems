# Appendices G–H. Orbit subtriples and positivity criteria

[Main paper](README.md) · [Appendices E–F](appendices-e-f.md) · [Appendix I](appendix-i.md)

These appendices use the fixed triple, elliptic curve, and points defined in Sections 2–3. The term S3 has the meaning specified in Appendix D: the distinguished point above $x=1$
 has order three. The positivity criteria in Appendix H apply to a general S3 seed, subject to their stated additional hypotheses.

## Appendix G. The unique S3 subtriple in the constructed sextuples

**Proposition G.1.** In every valid sextuple formed from the fixed triple and the three abscissas of $T,T+S,T-S$
, divided by $q$
, the fixed triple is the only S3 subtriple.

The assertion concerns subtriples of these orbits on the fixed elliptic curve. In particular, selecting three negative members and changing all their signs cannot produce a new positive S3 seed. It makes no assertion about other curves or other transformations.

### G.1. The necessary condition and the orbit cubic

For a triple with elementary symmetric functions $s,t,p$
, the order-three condition of Appendix D is

```math
\begin{aligned}
\Phi(s,t,p)
&=3+4t+6ps+12p^2\\
&\quad+4tp^2-p^2s^2=0.
\end{aligned}
```

Set

```math
\begin{aligned}
\kappa&=3+4\alpha+2\beta,\\
\eta&=-2\beta-4q^2.
\end{aligned}
```

Let $x_0,x_+,x_-$
 be the three orbit abscissas, and put $U=x_0+x_++x_-$
. The addition formulas give, for any of these abscissas $x$
,

```math
\begin{aligned}
U
&=x+2+\frac{2f'(1)}{x-1}
  +\frac{4\sigma^2}{(x-1)^2}\\
&=\frac{x^3+\kappa x-\eta}{(x-1)^2}.
\end{aligned}
```

Since $S$
 has order three, translation by $S$
 permutes the orbit. Its three distinct abscissas are therefore the roots of the following cubic.

**Equation (G.1).**

```math
\begin{aligned}
0={}&X^3-UX^2+(2U+\kappa)X\\
&-(U+\eta).
\end{aligned}
```

In a valid sextuple none of these abscissas is zero or one. Zero would give a zero member. An abscissa equal to one would put a point at $S$
 or $-S$
, whose orbit contains $O$
.

### G.2. Eight explicitly defined polynomials

For two fixed members $u,v$
, let $w$
 be the remaining member of the base. Define

```math
\begin{aligned}
s_z&=u+v+z,\\
t_z&=uv+(u+v)z,\\
p_z&=uvz,\\
Q_{uv}(z)&=\frac{\Phi(s_z,t_z,p_z)}{z-w}.
\end{aligned}
```

The division is exact because the base is S3, and the quotient is cubic. If $Q_{uv}$
 has no rational root, the only possible third member is $w$
, which is not one of the new entries.

Next fix a base member $u$
 and omit one of the three new abscissas, denoting it by $x$
. Equation (G.1) gives the sum and product of the other two new members:

```math
\begin{aligned}
L(x)&=\frac{2x^2+(\kappa-1)x-\eta}
 {q(x-1)^2},\\
M(x)&=\frac{x^2+\eta x+\kappa-2\eta}
 {q^2(x-1)^2}.
\end{aligned}
```

For this triple, set

```math
\begin{aligned}
s_x&=u+L(x),\\
t_x&=uL(x)+M(x),\\
p_x&=uM(x).
\end{aligned}
```

The corresponding necessary condition is the vanishing of the polynomial

```math
H_u(x)=q^6(x-1)^8\Phi(s_x,t_x,p_x).
```

It has degree eight.

If all three members are new, their elementary symmetric functions are

```math
\begin{aligned}
s_U&=U/q,\\
t_U&=(2U+\kappa)/q^2,\\
p_U&=(U+\eta)/q^3.
\end{aligned}
```

Define

```math
\begin{aligned}
U_*&=2\beta+3q^2\\
&=-\frac{13350337630012289}
 {3757578335156250},\\
G(U)&=\frac{q^8\Phi(s_U,t_U,p_U)}{U-U_*},\\
J(X)&=X^3-U_*X^2+(2U_*+\kappa)X\\
&\quad-(U_*+\eta).
\end{aligned}
```

The division defining $G$
 is exact and gives a cubic. If $G$
 has no rational root, the only remaining possibility is $U=U_*$
, in which case every new abscissa would be a rational root of $J$
.

### G.3. Finite certificates excluding rational roots

Normalize each polynomial to be monic. Its coefficients are integral at the prime shown below, and its reduction has the listed coefficients, ordered from the leading coefficient to the constant term.

| Polynomial | Degree | Prime |
|---|---:|---:|
| $Q_{ab}$ | 3 | 19 |
| $Q_{ac}$ | 3 | 19 |
| $Q_{bc}$ | 3 | 17 |
| $H_a$ | 8 | 41 |
| $H_b$ | 8 | 31 |
| $H_c$ | 8 | 31 |
| $G$ | 3 | 19 |
| $J$ | 3 | 41 |

The coefficient vectors are as follows.

| Polynomial | Coefficients |
|---|---|
| $Q_{ab}$ | $(1,12,2,8)$ |
| $Q_{ac}$ | $(1,8,17,7)$ |
| $Q_{bc}$ | $(1,8,15,4)$ |
| $H_a$ | $(1,25,4,35,8,10,32,3,31)$ |
| $H_b$ | $(1,3,17,30,18,14,19,29,9)$ |
| $H_c$ | $(1,7,19,15,22,0,30,17,22)$ |
| $G$ | $(1,9,10,13)$ |
| $J$ | $(1,12,22,31)$ |

Substitution of every residue from zero to $p-1$
 shows that none of these reductions has a root. A rational root of a monic polynomial whose coefficients are integral at $p$
 must itself be integral at $p$
: otherwise its highest power has strictly smaller valuation than every other term. Reduction would then give a root over the residue field, a contradiction.

The three polynomials $Q_{uv}$
 exclude the nine subtriples with two base members. The three polynomials $H_u$
 exclude the nine subtriples with one base member. Finally, $G$
 and $J$
 exclude the subtriple of three new members. Together with the base, these are all twenty subtriples. This proves Proposition G.1.

The accompanying file `verify_supplementary.py` constructs the eight polynomials from the displayed rational formulas, checks the exact divisions, and checks every residue at the indicated primes. No numerical approximation or height bound is involved.

## Appendix H. Sufficient conditions for entirely positive families

The following results are conditional on finding a seed with the specified properties. The concrete seed of Section 2 has two negative members and no member $g$
 for which $1+g^2$
 is a rational square.

### H.1. A positive seed suffices

**Proposition H.1.** A positive S3 triple with square reduced denominators produces infinitely many entirely positive rational Diophantine sextuples with square reduced denominators whose pairwise intersections are exactly that triple.

**Proof.** Appendix D.5 shows that $P$
 has infinite order. All three roots of the induced cubic are negative, so $P=(0,abc)$
 lies in the identity component of the real elliptic curve. The odd multiples $T_n=(2n+1)P$
 are dense in that component. As $T$
 approaches $O$
,

```math
\begin{aligned}
x(T)&\longrightarrow+\infty,\\
x(T+S)&\longrightarrow1,\\
x(T-S)&\longrightarrow1.
\end{aligned}
```

Thus an open region has all three abscissas positive, and the sequence visits this region infinitely often. Since $abc$
 is positive, all three extensions are positive. Appendix D.3 gives square denominators and exact triple intersections after at most three indices are removed.

The recurrence in Section 7, with the constants recomputed for the chosen seed, gives a deterministic enumeration: retain the indices for which all six rational members are positive and distinct. Density proves that infinitely many indices are retained. No computation of a real period or an angle is needed.

### H.2. A mixed seed with a strong isolated member also suffices

Call a rational number $g$
 **strong** if $1+g^2$
 is a rational square. Suppose an S3 seed with square reduced denominators has

```math
g\gt0,\qquad b\lt0,\qquad c\lt0,
```

and $g$
 is strong. Appendix D.5 again implies that $P=(0,gbc)$
 has infinite order. Define

```math
\begin{aligned}
J_g(z)&=\frac{g-z}{1+gz},\\
b'&=J_g(b),\qquad c'=J_g(c).
\end{aligned}
```

The triple $\lbrace g,b',c'\rbrace$
 is positive and has distinct members. Indeed, the denominators $1+gb$
 and $1+gc$
 are nonzero squares, the numerators are positive, $J_g$
 is injective, and $J_g(z)=g$
 would imply $z=0$
. The identities

```math
1+gJ_g(z)=\frac{1+g^2}{1+gz}
```

and

```math
1+J_g(z)J_g(w)
=\frac{(1+g^2)(1+zw)}
 {(1+gz)(1+gw)}
```

show that the transformation, wherever defined, preserves all Diophantine conditions for a set containing $g$
, with $g$
 itself left fixed.

**Preservation of square denominators.** Write $g=A/U^2$
 and $z=B/V^2$
 in lowest terms. There are integers $h_0,R_0$
 such that

```math
\begin{aligned}
h_0^2&=A^2+U^4,\\
R_0^2&=AB+U^2V^2.
\end{aligned}
```

Away from a pole,

```math
\begin{aligned}
J_g(z)&=N/R_0^2,\\
N&=AV^2-BU^2,\\
AN&=h_0^2V^2-U^2R_0^2.
\end{aligned}
```

If a prime divides both $N$
 and $R_0$
, it divides none of $A,U,V$
. For example, if it divided $A$
, the equation for $R_0^2$
 would force it to divide $V$
, whereas $B,U$
 would be units; then $N$
 would be a unit, a contradiction. The arguments for $U$
 and $V$
 are the same. Consequently,

```math
\begin{aligned}
&\min\{v_p(N),2v_p(R_0)\}\\
&\qquad=\min\{2v_p(h_0),2v_p(R_0)\}.
\end{aligned}
```

The exponent cancelled from the square denominator is always even. The reduced denominator of $J_g(z)$
 is therefore a square. The case $N=0$
 is immediate.

**Transport of the orbit.** Choose signed roots satisfying

```math
\begin{aligned}
r^2&=1+gb,\qquad s^2=1+gc,\\
t^2&=1+bc,\qquad h^2=1+g^2,
\end{aligned}
```

with $rs+rt+st=0$
, and put $\lambda=h/(rs)$
. The old and new induced curves are isomorphic under

```math
\phi(x,y)
=(\lambda^2x+1-\lambda^2,\,\lambda^3y).
```

This follows from

```math
\begin{aligned}
gb'&=\lambda^2gc+\lambda^2-1,\\
gc'&=\lambda^2gb+\lambda^2-1,\\
b'c'&=\lambda^2bc+\lambda^2-1.
\end{aligned}
```

The isomorphism takes $S$
 to the new distinguished point $S'$
, with signed roots $h/r,h/s,ht/(rs)$
. Hence the new triple is S3.

Write $q=gbc$
, $q'=gb'c'$
, and $H=(-bc,0)$
. Addition of this point of order two gives

```math
x(T+H)
=-bc+\frac{bc(g-b)(g-c)}{x(T)+bc}.
```

Substitution into $\phi$
 proves the orbit identity below.

**Equation (H.1).**

```math
\frac{x(\phi(T+H))}{q'}
=J_g\left(\frac{x(T)}q\right).
```

Set $R=\phi(P)$
 and $H'=\phi(H)$
. The transformed sequence is

```math
\begin{aligned}
T_n'&=(2n+1)R+H'\\
&=(R+H')+2nR.
\end{aligned}
```

On the old real curve both $P$
 and $H$
 lie in the bounded component: $-bc$
 is its smallest root, and the other two roots are positive. Their sum therefore lies in the identity component. The same is true of $R+H'$
 on the new curve. Since $R$
 has infinite order, the sequence $T_n'$
 is dense in that identity component. Near $O$
, all three abscissas $x(T_n'+jS')$
, for $j=-1,0,1$
, are positive. Equation (H.1) then produces infinitely many entirely positive transformed sextuples.

There are no poles on the sequence. A pole would require $d=-1/g$
, corresponding to the point $H$
 of order two, whereas every point in the sequence is nontorsion. Injectivity of $J_g$
 and the implication $J_g(z)=g\Rightarrow z=0$
 preserve exact triple intersections, after the degenerate indices already described in Appendix D.3 have been removed.

The image $\phi(P)$
 need not be the new marked point $(0,q')$
. The argument uses $R$
 and the translate $H'$
, so it does not require a separate order calculation for that marked point.

If the isolated sign is negative and its member is strong, changing all signs first reduces to the case above. This is a sufficient criterion; no seed satisfying its additional strong-member condition is asserted here. Enumeration uses the old rational recurrence, applies $J_g$
, and retains the positive sets.
