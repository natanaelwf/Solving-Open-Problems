# 5. From Lie rings to groups

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

## 5.1 Division of brackets

### Lemma 5.1

If $3m\le p+1,$
$2m\le p-1$ and
$s\ge1,$ then
$m(2s+1)\le(p-1)s+2.$

**Proof.** For $s=1$ this is
$3m\le p+1.$ When
$s$ increases by one, the left side grows by
$2m$ and the right side by
$p-1.$

### Lemma 5.2 (Division under outer brackets)

Let $\psi\in\mathcal{E} _ {ms}$ and suppose
$[[\psi]]=p^sQ$ with
$Q\in\mathrm{End}(M).$ Let
$X _ 1,\ldots,X _ k$ be letters with
$k+1\ge m(s+1).$ Then
$p^{-s}[X _ 1,[\ldots,[X _ k,\psi]]]\in\mathcal{E} _ 0$ and

```math
\begin{aligned}
&[\![p^{-s}[X_1,[\ldots,[X_k,\psi]]]]\!] \\
&=[E(X_1),[\ldots,[E(X_k),Q]]].
\end{aligned}
```

**Proof.** Expanding the brackets, it suffices to show $[[p^{-s}u\psi v]]=E(u)QE(v)$ for words with
$\vert u\vert +\vert v\vert =k.$ There are
$l,r\ge0$ with
$l+r=s,$
$ml\le\vert u\vert$ and
$mr\le\vert v\vert.$ If
$\vert v\vert \ge ms$ take
$r=s.$ Otherwise take
$r=⌊\vert v\vert /m⌋\lt s.$ Then
$\vert v\vert \le mr+m-1$ and

```math
\begin{aligned}
&\vert u\vert \ge m(s+1)-1-(mr+m-1) \\
&=m(s-r).
\end{aligned}
```

For $x\in M$ write
$E(v)x=p^ry.$ By Proposition 3.2(d),

```math
\begin{aligned}
&[\![p^{-r}\psi v]\!]x=[\![\psi]\!] y \\
&=p^sQy=p^lQE(v)x .
\end{aligned}
```

Since $p^{-r}\psi v\in\mathcal{E} _ {ml},$ the same proposition applied to
$u$ and
$p^{-r}\psi v$ gives
$[[p^{-l}u\thinspace p^{-r}\psi v]]x=E(u)QE(v)x.$

**Lean** [`System.sandwich`](../lean/kourovka-21-123/Flow21123/Sandwich.lean#L92), [`Base.balance`](../lean/kourovka-21-123/Flow21123/Calculus.lean#L50)

### Definition 5.3

A *Lie family* is an additive subgroup $\mathcal{H}\subseteq\mathrm{End}(M)$ which is closed under commutators, such that products of
$m$ elements of
$\mathcal{H}$ map
$M$ into
$pM$ and kill
$M[p],$ and such that

**Equation (5.1).**

```math
\begin{aligned}
&U\in\mathcal{H},\ UM\subseteq p^sM \\
&\Rightarrow\quad U=p^sQ\text{ for some }Q\in\mathcal{H} .
\end{aligned}
```

### Proposition 5.4

Let $\mathcal{H}$ be a Lie family and
$3m\le p+1,$
$2m\le p-1.$

**(a)** If the letters act by elements of $\mathcal{H}$ and
$f\in\mathcal{L} _ {1,1},$ then
$[[f]]\in\mathcal{H}.$

**(b)** The set $\lbrace \mathrm{Exp}(U):U\in\mathcal{H}\rbrace$ is a subgroup of
$\mathrm{Aut}(M).$

**Proof.** (a) It suffices to consider $p^{-s}\langle w\rangle$ with
$\vert w\vert \ge(p-1)s+1,$ since
$\mathbb{Z} _ {(p)}$ acts on
$\mathcal{H}$ through
$\mathbb{Z}.$ For
$s=0$ the claim is closure under commutators. For
$s\ge1$ write
$w=uv$ with
$\vert v\vert =ms.$ Then
$[[\langle v\rangle ]]\in\mathcal{H}$ maps
$M$ into
$p^sM,$ so
$[[\langle v\rangle ]]=p^sQ$ with
$Q\in\mathcal{H}$ by (5.1). By Lemma 5.1,

```math
\begin{aligned}
&\vert u\vert +1\ge(p-1)s+2-ms \\
&\ge m(s+1),
\end{aligned}
```

and Lemma 5.2 shows that $[[p^{-s}\langle w\rangle ]]$ is an iterated commutator of elements of
$\mathcal{H}$ with innermost entry
$Q.$

(b) Let $U,V\in\mathcal{H}$ and let
$X,Y$ act by
$U,V.$ By (4.4) and (a),

```math
\begin{aligned}
&\mathrm{Log}(\mathrm{Exp}(U)\mathrm{Exp}(V)) \\
&=U+V+[\![r]\!]\in\mathcal{H}.
\end{aligned}
```

Moreover $\mathrm{Exp}(U)\mathrm{Exp}(-U)=1.$

**Lean** [`Base.lie_value`](../lean/kourovka-21-123/Flow21123/LieToGroup.lean#L123), [`Base.exp_closed`](../lean/kourovka-21-123/Flow21123/LieToGroup.lean#L185)

## 5.2 The affine operators

Let $A$ be a pre-Lie ring with
$p^nA=0$ and
$\mathrm{C}(m).$ Put
$M=\mathbb{Z}/p^n\oplus A,$
$\mathbf{e}=(1,0)$ and

**Equation (5.2).**

```math
\begin{aligned}
&\Lambda_a(c,x)=(0,ca+L_ax) \\
&(a\in A).
\end{aligned}
```

### Lemma 5.5

$\lbrace \Lambda _ a:a\in A\rbrace$ is a Lie family, and
$[\Lambda _ a,\Lambda _ b]=\Lambda _ {a\cdot b-b\cdot a}.$

**Proof.** The map $a\mapsto\Lambda _ a$ is additive, and the formula for the commutator is (1.1) on
$A$ and clear on
$\mathbf{e}.$ A product
$\Lambda _ {a _ 1}\cdots\Lambda _ {a _ m}$ sends
$(c,x)$ to
$(0,L _ {a _ 1}\cdots L _ {a _ {m-1}}(ca _ m+L _ {a _ m}x))\in pM$ by (1.3). If
$p(c,x)=0,$ then the part with
$x$ vanishes by (1.4), and the part with
$c$ is
$c$ times an element of
$pM,$ hence zero. If
$\Lambda _ aM\subseteq p^sM,$ then
$a\in p^sA$ by evaluation at
$\mathbf{e},$ say
$a=p^sb,$ and
$\Lambda _ a=p^s\Lambda _ b.$

Let $2m\le p-1.$ Put
$H _ a=\mathrm{Exp}(\Lambda _ a).$ On
$\mathbf{e}$ and on
$(0,b)$ the first multiplication gives
$(0,a)$ and
$(0,a\cdot b),$ and afterwards
$\Lambda _ a$ acts as
$L _ a.$ Comparing (2.2) with the last statement of Lemma 4.1 we get

**Equation (5.3).**

```math
\begin{aligned}
&H_a\mathbf{e}=\mathbf{e}+(0,W(a)), \\
&H_a(0,b)=(0,b+V(a,b)).
\end{aligned}
```

### Theorem 5.6 (Theorem B(a))

Let $3m\le p+1$ and
$2m\le p-1.$ Then
$W$ is bijective and (1.2) defines a left brace.

**Proof.** By Proposition 5.4, $\lbrace H _ a:a\in A\rbrace$ is a group. An element
$H _ a$ with
$H _ a\mathbf{e}=\mathbf{e}$ satisfies
$\Lambda _ a\mathbf{e}=0$ by (4.3), so
$a=0.$ If
$W(a)=W(b),$ then
$H _ b^{-1}H _ a$ fixes
$\mathbf{e}$ and is therefore the identity, so
$\Lambda _ a=\mathrm{Log} H _ a=\mathrm{Log} H _ b=\Lambda _ b$ and
$a=b.$

For surjectivity let the letter $X _ a$ act by
$\Lambda _ a.$ For
$i\ge1$ let
$A _ i$ be the set of
$z\in A$ with
$(0,z)=[[f]]\mathbf{e}$ for some
$f\in\mathcal{E} _ 1$ without words of length less than
$i.$ Then
$A _ 1=A$ and
$A _ i=0$ for
$i\ge2mn.$ We show by descending induction on
$i$ that every
$z\in A _ i$ belongs to
$W(A).$ Let
$z\in A _ i$ and
$f$ be as above, and write
$X=X _ z.$ Since
$[[X]]\mathbf{e}=(0,z)=[[f]]\mathbf{e},$

```math
\begin{aligned}
&H_{-z}(1,z)=[\![e(-X)(1+f)]\!]\mathbf{e} \\
&=\mathbf{e}+[\![(e(-X)-1+X) \\
&+(e(-X)-1)f]\!]\mathbf{e} .
\end{aligned}
```

Here $e(-X)-1+X=G(X)X$ with
$G(X)=\sum _ {k\ge2}(-1)^kX^{k-1}/k!\in\mathcal{A} _ 0$ by (2.1), and
$[[G(X)X]]\mathbf{e}=[[G(X)f]]\mathbf{e}.$ Both
$G(X)f$ and
$(e(-X)-1)f$ have no words of length less than
$i+1.$ Hence
$H _ {-z}(1,z)=(1,z')$ with
$z'\in A _ {i+1}.$ By induction
$(1,z')=H _ b\mathbf{e},$ and
$(1,z)=H _ zH _ b\mathbf{e}=H _ c\mathbf{e}$ for some
$c,$ so
$z=W(c).$

Let $\Omega=W^{-1}$ and
$\Phi _ a=H _ {\Omega(a)}.$ This is the unique element of the group with
$\Phi _ a\mathbf{e}=(1,a).$ By (5.3),

```math
\begin{aligned}
&\Phi_a\Phi_b\mathbf{e}=\Phi_a(1,b) \\
&=(1,a+b+V(\Omega(a),b)).
\end{aligned}
```

Hence $\Phi _ {a\circ b}=\Phi _ a\Phi _ b,$ and
$\circ$ is a group law with neutral element
$0.$ Finally
$b\mapsto a\circ b-a$ is the additive map given by
$\Phi _ a$ on
$0\oplus A.$

**Lean** [`Setup.W_inj`](../lean/kourovka-21-123/Flow21123/Group.lean#L206), [`Setup.W_surj`](../lean/kourovka-21-123/Flow21123/Group.lean#L218), [`Setup.brace`](../lean/kourovka-21-123/Flow21123/Group.lean#L275), [`group_of_flows`](../lean/kourovka-21-123/Flow21123/Main.lean#L61)

If $p\gt 2$ and
$3m\le p+1,$ then
$2m\le p-1.$ This is clear for
$p=3$ and
$m=1,$ and for
$p\ge5$ it follows from
$2(p+1)/3\le p-1.$ For
$m\ge2$ the inequality
$3m\le p+1$ forces
$p\ge5.$ For
$m=1$ condition (1.3) gives
$A=pA=0.$ This completes the proof of Theorem B(a), and Theorem A follows with Propositions 2.2 and 2.3, since
$3⌊(p-1)/4⌋\le p+1$ and
$⌊(p-1)/4⌋\ge1$ for
$p\gt 3.$

[Previous section](lie-polynomials.md) · [Contents](README.md#contents) · [Next section](groups-to-lie-rings.md)
