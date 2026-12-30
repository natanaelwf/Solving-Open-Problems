# 3. Division of words on a torsion module

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

In this section $M$ is an abelian group with
$p^nM=0,$ and
$2m\le p-1.$ Let
$(X _ \iota)$ be a family of letters acting on
$M$ by endomorphisms
$E(X _ \iota).$ For a word
$w$ let
$\vert w\vert$ be its length and
$E(w)$ the product of its letters. We assume that

**Equation (3.1).**

```math
\begin{aligned}
&\vert w\vert =m \\
&\Rightarrow\ E(w)M\subseteq pM, \\
&E(w)M[p]=0 .
\end{aligned}
```

As in Lemma 2.1 it follows that $E(w)M\subseteq p^sM$ and
$E(w)M[p^s]=0$ if
$\vert w\vert \ge ms.$

### Lemma 3.1

Let $\vert w\vert \ge2ms.$ For a factorization
$w=uv$ with
$\vert u\vert ,\vert v\vert \ge ms$ and
$x\in M$ choose
$y$ with
$p^sy=E(v)x.$ Then
$D _ s(w)x=E(u)y$ defines an endomorphism
$D _ s(w)$ of
$M$ which does not depend on the factorization or on
$y.$ It satisfies

**(a)** $D _ 0(w)=E(w)$ and
$p^{s-t}D _ s(w)=D _ t(w)$ for
$0\le t\le s,$

**(b)** $D _ s(w)M\subseteq p^rM$ if
$mr+ms\le\vert w\vert,$

**(c)** $D _ {s+t}(uv)=D _ s(u)D _ t(v)$ if
$\vert u\vert \ge2ms$ and
$\vert v\vert \ge2mt.$

**Proof.** Two roots differ by an element of $M[p^s],$ which
$E(u)$ kills. For two factorizations write
$w=ucv.$ If
$p^sy=E(v)x,$ then
$p^sE(c)y=E(cv)x,$ and both factorizations give
$E(uc)y.$ Additivity and (a) are clear. For (b) use a factorization with
$\vert v\vert =ms.$

(c) Let $t\le s.$ By (b),
$D _ t(v)x=p^ty$ for some
$y.$ Write
$u=ab$ with
$\vert a\vert =m(s+t),$ so that
$\vert b\vert \ge m(s-t),$ and choose
$z$ with
$p^{s-t}z=E(b)y.$ By (a),

```math
\begin{aligned}
&D_s(u)D_t(v)x=p^tD_s(u)y \\
&=D_{s-t}(u)y=E(a)z.
\end{aligned}
```

On the other hand

```math
\begin{aligned}
&p^{s+t}z=p^{2t}E(b)y \\
&=E(b)\,p^tD_t(v)x=E(bv)x,
\end{aligned}
```

so that $D _ {s+t}(uv)x=E(a)z$ by the factorization
$a\thinspace \vert \thinspace bv.$ Now let
$s\le t.$ Write
$v=cdb$ with
$\vert c\vert =m(t-s),$
$\vert d\vert =ms,$
$\vert b\vert \ge mt,$ and choose
$p^ty=E(b)x$ and
$p^sz=E(d)y.$ Then
$D _ t(v)x=E(cd)y=p^sE(c)z,$ and the left factor gives
$D _ s(u)p^sE(c)z=E(uc)z.$ Since
$p^{s+t}z=E(db)x,$ this is
$D _ {s+t}(uv)x$ by the factorization
$uc\thinspace \vert \thinspace db.$

Let $\mathbb{Z} _ {(p)}\subset\mathbb{Q}$ be the ring of fractions with denominators prime to
$p.$ It acts on
$M$ through
$\mathbb{Z}/p^n.$ For
$i\ge0$ let
$\mathcal{E} _ i$ be the set of all
$f=\sum q _ ww\in\mathbb{Q}\langle X\rangle$ such that for every word
$w$ with
$q _ w\ne0$ there is
$s\ge0$ with
$2ms+i\le\vert w\vert$ and
$p^sq _ w\in\mathbb{Z} _ {(p)}.$ Put

**Equation (3.2).**

```math
[\![f]\!]=\sum_w(p^sq_w)\,D_s(w).
```

### Proposition 3.2

The value $[[f]]$ of
$f\in\mathcal{E} _ 0$ is well defined and additive in
$f.$

**(a)** If $f\in\mathcal{E} _ i$ and
$g\in\mathcal{E} _ j,$ then
$fg\in\mathcal{E} _ {i+j}$ and
$[[fg]]=[[f]][[g]].$

**(b)** If $f\in\mathcal{E} _ 0$ contains no words of length less than
$2mn,$ then
$[[f]]=0.$

**(c)** If $f\in\mathcal{E} _ {ms},$ then
$[[f]]M\subseteq p^sM$ and
$[[f]]M[p^s]=0.$

**(d)** If $f,g\in\mathcal{E} _ {ms},$ then
$p^{-s}fg\in\mathcal{E} _ 0,$ and
$[[p^{-s}fg]]x=[[f]]y$ whenever
$p^sy=[[g]]x.$

**(e)** Let $\sigma _ \kappa\in\mathcal{E} _ 1$ and
$U _ \kappa=[[\sigma _ \kappa]].$ Letters
$Y _ \kappa$ acting by
$U _ \kappa$ again satisfy (3.1). If
$F$ is a polynomial in the
$Y _ \kappa$ belonging to
$\mathcal{E} _ 0,$ then
$F(\sigma)\in\mathcal{E} _ 0$ and
$[[F(\sigma)]]=[[F]],$ where the right side is formed with the letters
$Y _ \kappa.$

**Proof.** Lemma 3.1(a) shows that (3.2) does not depend on the numbers $s,$ and additivity follows by using the largest
$s$ for each word. Part (a) is Lemma 3.1(c). For (b), let
$\vert w\vert \ge2mn$ and
$2ms\le\vert w\vert.$ Then
$mn+ms\le\vert w\vert$ and
$D _ s(w)M\subseteq p^nM=0.$ For (c) let
$2mt+ms\le\vert w\vert.$ The first inclusion is Lemma 3.1(b). Write
$w=ab$ with
$\vert a\vert =2mt.$ Then
$D _ t(w)=D _ t(a)E(b),$ and
$E(b)$ kills
$M[p^s].$

(d) By (c) the element $[[f]]y$ does not depend on
$y,$ so by additivity we may take
$f=qu$ and
$g=rv$ with words satisfying
$2ma+ms\le\vert u\vert,$
$2mb+ms\le\vert v\vert,$
$p^aq,p^br\in\mathbb{Z} _ {(p)}.$ Write
$u=u _ 1u _ 2$ with
$\vert u _ 1\vert =2ma$ and
$v=v _ 1v _ 2$ with
$\vert v _ 1\vert =ms.$ Then

```math
\begin{aligned}
&D_{a+s+b}(uv) \\
&=D_a(u_1)\,D_s(u_2v_1)\,D_b(v_2).
\end{aligned}
```

If $p^sy=E(v _ 1)D _ b(v _ 2)x=D _ b(v)x,$ then
$D _ s(u _ 2v _ 1)D _ b(v _ 2)x=E(u _ 2)y,$ and the right side applied to
$x$ equals
$D _ a(u _ 1)E(u _ 2)y=D _ a(u)y.$

(e) A word $w$ in the
$Y _ \kappa$ acts by the value of the corresponding product
$\sigma _ w\in\mathcal{E} _ {\vert w\vert },$ by (a), and (c) gives (3.1). If
$w=uv$ with
$\vert u\vert ,\vert v\vert \ge ms,$ then (d) shows that
$p^{-s}\sigma _ w$ has the value
$D _ s(w)$ formed with the letters
$Y _ \kappa.$

**Lean** [`System.product`](../lean/kourovka-21-123/Flow21123/Words.lean#L170), [`System.transfer`](../lean/kourovka-21-123/Flow21123/Eval.lean#L176), [`System.Eval.cross`](../lean/kourovka-21-123/Flow21123/Eval.lean#L309), [`System.Eval.subst`](../lean/kourovka-21-123/Flow21123/Eval.lean#L382)

By (b), two elements of $\mathcal{E} _ 0$ which agree in all lengths less than
$2mn$ have the same value. We write
$\equiv$ for agreement in lengths less than
$N=2mn+2.$ All identities below are identities of rational polynomials modulo
$\equiv,$ and they are evaluated only at the end. We never divide an identity of endomorphisms of
$M$ by
$p.$

[Previous section](series.md) · [Contents](README.md#contents) · [Next section](lie-polynomials.md)
