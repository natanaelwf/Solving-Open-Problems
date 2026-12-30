# 8. The number of divisions

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

Let $r(j),t(j)\ge0$ be given for
$j\ge1.$ In this section
$W$ and
$V$ are formed as in (2.2) and (2.3), but with
$r(j)$ respectively
$t(j)$ in place of
$s _ j$ for the number of divisions. The units
$\gamma _ j$ are unchanged. Terms need not exist. If they exist for all inputs, then
$m\thinspace r(j)\le j-1$ and
$m\thinspace t(j)\le j-1.$ Let
$p\ge5$ and
$m\ge2.$

## 8.1 Rings of rank two

Let $h,N\ge1,$
$\varepsilon\in\lbrace 0,1\rbrace,$
$R=\mathbb{Z}/p^N\mathbb{Z}$ and

**Equation (8.1).**

```math
A=R^2,\qquad a\cdot b=p^ha_1\,(\varepsilon b_1,b_2).
```

The operators $L _ a$ commute and the first coordinate of
$a\cdot b-b\cdot a$ is zero, so this is a pre-Lie ring. It satisfies
$\mathrm{C}(2),$ and hence
$\mathrm{C}(m),$ because
$L _ aA\subseteq pA$ and
$L _ aA[p]=0.$ For numbers
$r$ as above put

```math
\begin{aligned}
&g_r(x) \\
&=\sum_{j=1}^{2N+1}\gamma_j^{-1}p^{h(j-1)-r(j)}x^{j-1}, \\
&G_r(x)=x\,g_r(x), \\
&F_r(x)=1+p^hG_r(x)
\end{aligned}
```

for $x\in R.$ Since
$2r(j)\le j-1,$ the exponents are at least
$(j-1)/2.$

### Lemma 8.1

If the series with $r,t$ are defined on (8.1), then

```math
\begin{aligned}
&W(a)=(\varepsilon G_r(a_1) \\
&+(1-\varepsilon)a_1,\ g_r(a_1)a_2), \\
&V(a,b)=(F_t(a_1)-1)(\varepsilon b_1,b_2).
\end{aligned}
```

The map $W$ is bijective. If
$F _ t(x)=F _ t(y),$ then
$F _ {r}(x)=F _ {r}(y).$ Finally
$F _ s(x+y)=F _ s(x)F _ s(y)$ for
$s(j)=v _ p(j!).$

**Proof.** Put $\pi b=(\varepsilon b _ 1,b _ 2).$ For
$i\ge1$ we have
$L _ a^ib=p^{hi}a _ 1^i\thinspace \pi b.$ Let
$j\ge2$ and let
$\gamma _ jz=L _ a^{l}y$ with
$p^{r(j)}y=L _ a^{i}b$ and
$l=j-1-i.$ If
$r(j)\gt 0,$ then
$l\ge2r(j)\gt 0$ and

```math
\begin{aligned}
&L_a^ly=p^{hl-r(j)}a_1^l\,\pi\big(p^{r(j)}y\big) \\
&=p^{h(j-1)-r(j)}a_1^{j-1}\pi b .
\end{aligned}
```

The result is the same for $r(j)=0.$ Terms with
$j\ge2N+2$ vanish. This gives the formulas. Each
$g _ r(x)$ lies in
$1+pR$ and is a unit, and
$G _ r(x)-G _ r(y)=(x-y)v$ with
$v\in1+pR,$ by the factorization of
$x^j-y^j.$ Hence
$W$ is bijective, and
$F _ t(x)=F _ t(y)$ is equivalent to
$p^h(x-y)=0$ for every
$t.$ The last statement is the associativity in Theorem 5.6, applied with
$m=2$ and
$\varepsilon=0$ to
$W(x,0),$
$W(y,0)$ and
$(0,1).$

**Lean** [`Test.local_formulas`](../lean/kourovka-21-123/Flow21123/TestRings.lean#L207), [`Test.orbit_bij`](../lean/kourovka-21-123/Flow21123/TestRings.lean#L258), [`Test.F_mul`](../lean/kourovka-21-123/Flow21123/TestRings.lean#L283)

## 8.2 The rule which tests the index

**Proof of Theorem E(b).** Take $h=1,$
$N=p+1,$
$\varepsilon=0,$ and let
$t(j)=v _ p(j!)$ if
$p\mid j$ and
$t(j)=0$ otherwise. By Lemma 8.1,
$W$ and hence
$\Omega$ preserve the first coordinate, and
$a\circ b=(a _ 1+b _ 1,a _ 2+F _ t(a _ 1)b _ 2).$ The second coordinate of the associator of
$e,e,z$ is
$F _ t(2)-F _ t(1)^2.$ We compare
$t$ with
$s(j)=v _ p(j!).$ They differ in degree
$p+1$ for the first time. In degrees
$j\ge p+2$ both terms of
$F$ vanish modulo
$p^{p+1},$ since
$j-v _ p(j!)\ge p+1.$ Therefore

```math
\begin{aligned}
&F_s(x)-F_t(x)=\kappa x^{p+1}, \\
&\kappa=\gamma_{p+1}^{-1}p^p .
\end{aligned}
```

Here

```math
\begin{aligned}
&\gamma_{p+1}=(p-1)!\,(p+1) \\
&\equiv-1\;(\mathrm{mod}\,p)
\end{aligned}
```

by Wilson's theorem, so $\kappa=-p^p.$ Since
$F _ s(2)=F _ s(1)^2,$
$F _ s(1)\equiv1\thinspace (\mathrm{mod}\thinspace p),$
$p\kappa=\kappa^2=0$ and
$2^{p+1}\equiv4\thinspace (\mathrm{mod}\thinspace p),$

```math
\begin{aligned}
&F_t(2)-F_t(1)^2 \\
&=-2^{p+1}\kappa+2\kappa F_s(1)-\kappa^2 \\
&=-2\kappa=2p^p .
\end{aligned}
```

**Lean** [`Test.index_defect`](../lean/kourovka-21-123/Flow21123/Index.lean#L139), [`Test.index_exists`](../lean/kourovka-21-123/Flow21123/Index.lean#L159), [`mixed_index`](../lean/kourovka-21-123/Flow21123/Readings.lean#L29)

For $p=11$ this is the ring
$(\mathbb{Z}/11^{12}\mathbb{Z})^2,$ with associator
$(0,2\cdot11^{11}).$ The rule fails already for the identity
$(e\circ e)\circ z=e\circ(e\circ z),$ so the operation is not even a pseudobrace in the sense of Section 9.

## 8.3 Rigidity

For an operation $\circ$ let
$ℓ _ X(Y)=X\circ Y.$ In a group
$ℓ _ X^k(0)$ is the k-th power of
$X.$

### Theorem 8.2

Let $p\ge5,$
$m\ge2,$ and let
$r,t$ be arbitrary. Suppose that for all rings (8.1) with
$h\ge2,$
$N\ge1,$
$\varepsilon\in\lbrace 0,1\rbrace$ the series are defined and there is a right inverse
$\Omega$ of
$W$ such that

**Equation (8.2).**

```math
\begin{aligned}
&ℓ_{ℓ_X^p(0)}(Y)=ℓ_X^p(Y) \\
&\text{for }X=W(1,0),\ Y=(0,1).
\end{aligned}
```

Then $r(j)=t(j)=v _ p(j!)$ for all
$j\ge1.$ If
$2m\le p-1,$ the converse also holds.

**Proof.** Let $s(j)=v _ p(j!).$ Suppose that
$u(j)$ are numbers with
$2u(j)\le j-1$ and that
$d$ is the first degree with
$u(d)\ne s(d).$ Then
$d\ge2.$ Take

**Equation (8.3).**

```math
\begin{aligned}
&h=d+3, \\
&N=hd-\max(u(d),s(d))+2 .
\end{aligned}
```

For $j\gt d$ we have

```math
\begin{aligned}
&hj-u(j)\ge(h-1)j+1 \\
&\ge hd+3\gt N,
\end{aligned}
```

and the same holds for $s.$ Hence

**Equation (8.4).**

```math
\begin{aligned}
&F_u(x)-F_s(x)=Cx^d, \\
&C=\gamma_d^{-1}\big(p^{hd-u(d)}-p^{hd-s(d)}\big), \\
&p^2C=0,\quad pC\ne0 .
\end{aligned}
```

*A recursion.* Let $v\in\lbrace u,s\rbrace.$ We claim that there is no sequence
$(S _ k)$ in
$R$ with

**Equation (8.5).**

```math
\begin{aligned}
&S_0=1, \\
&S_{k+1}=F_u(1)+F_v(1)(S_k-1), \\
&S_p=F_u(p).
\end{aligned}
```

Put $B _ k=F _ s(k)=F _ s(1)^k.$ Then
$B _ {k+1}=F _ s(1)+F _ s(1)(B _ k-1),$ and

```math
\begin{aligned}
&S_{k+1}-B_{k+1} \\
&=C+F_v(1)(S_k-B_k) \\
&+(F_v(1)-F_s(1))(B_k-1).
\end{aligned}
```

Here $F _ v(1)-F _ s(1)\in\lbrace 0,C\rbrace,$ and
$F _ v(1)-1$ and
$B _ k-1$ are divisible by
$p^2$ and annihilate
$C.$ By induction
$S _ k-B _ k=kC.$ So
$S _ p-B _ p=pC\ne0,$ whereas
$F _ u(p)-F _ s(p)=Cp^d=0.$ This is a contradiction.

*The action.* Let $\varepsilon=0,$
$ℓ _ X^k(0)=(q _ k,0)$ and
$z=(\Omega(q _ p,0)) _ 1.$ The second coordinate of
$ℓ _ X^k(Y)$ is
$F _ t(1)^k,$ so (8.2) says
$F _ t(z)=F _ t(1)^p.$ By Lemma 8.1,
$q _ k=k$ and
$z=p.$ Hence
$S _ k=F _ t(1)^k$ satisfies (8.5) with
$u=v=t,$ for all
$h$ and
$N.$ Therefore
$t=s.$

*The orbit.* Let $\varepsilon=1.$ Now
$q _ {k+1}=G _ r(1)+F _ s(1)q _ k,$
$G _ r(z)=q _ p$ and
$F _ s(z)=F _ s(1)^p=F _ s(p).$ By Lemma 8.1,
$F _ r(z)=F _ r(p).$ Hence
$S _ k=1+p^hq _ k$ satisfies (8.5) with
$u=r,$
$v=s,$ and
$r=s.$

If $r=t=s$ and
$2m\le p-1,$ then the series are defined for
$\mathrm{C}(m).$ They agree with the series for
$\mathrm{C}(2),$ because an admissible term for
$m$ is an admissible term for
$2.$ By Theorem 5.6 with
$m=2$ the operation is associative.

**Lean** [`prime_rigidity`](../lean/kourovka-21-123/Flow21123/Rigidity.lean#L230), [`single_test`](../lean/kourovka-21-123/Flow21123/Main.lean#L219)

**Proof of Theorem E(a).** If the construction with $r,t$ is defined and associative for all rings in question, then (8.2) holds on (8.1), since
$X\circ0=X$ there. By Theorem 8.2 the numbers are factorial, and
$3m\le p+1$ by Theorem B. The converse is Theorem B(a).

[Previous section](obstruction.md) · [Contents](README.md#contents) · [Next section](pseudobraces.md)
