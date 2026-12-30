# 9. Pseudobraces

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

We use the sign convention in Smoktunowicz (2025a, M, Definition 7), $a\circ b=a\ast b+a+b.$ This specifies the sign in the corresponding display of P, Definition 48. The source calls
$(A,+,\circ)$ a *pseudobrace* if
$(A,+)$ is an abelian group of order
$p^n,$ the maps
$b\mapsto a\ast b=a\circ b-a-b$ are additive,
$A^{n+1}=0$ where
$A^1=A$ and
$A^{i+1}=A\ast A^i,$ every
$a$ has an element
$a^{\circ-1}$ with
$a\circ a^{\circ-1}=0,$ and the powers defined by
$a^{\circ(i+1)}=a\circ a^{\circ i}$ and
$a^{\circ-(i+1)}=a^{\circ-1}\circ a^{\circ-i}$ satisfy

```math
\begin{aligned}
&a^{\circ i}\circ a^{\circ j}=a^{\circ(i+j)}, \\
&(a^{\circ i}\circ a^{\circ j})\circ b=a^{\circ(i+j)}\circ b, \\
&a^{\circ i}\circ b=a\circ(\cdots(a\circ b))
\end{aligned}
```

for all integers $i,j,$ with
$i\gt 0$ in the last identity. Every brace of order
$p^n$ is a pseudobrace, and Question 3 of M asks for the converse.

### Theorem 9.1

**(a)** Let $A$ be a finite pre-Lie ring of p-power order with
$\mathrm{C}(m)$ and
$2m\le p-1.$ Then (1.2) is a pseudobrace.

**(b)** For every prime $p$ there is a pseudobrace of order
$p^2$ which is not a brace.

**(c)** For $3m\ge p+2$ and
$2m\le p-1$ there are pseudobraces of the form (1.2) which are not braces.

**Proof.** (a) By Theorem 6.9 we may write $a=W(u).$ By Lemma 4.1,
$H _ {iu}H _ {ju}=H _ {(i+j)u}$ for
$u\in A$ and
$i,j\in\mathbb{Z}.$ By (5.3),
$H _ u(1,b)=(1,W(u)\circ b)$ for all
$b.$ It follows that
$a^{\circ i}=W(iu),$ and the identities for powers hold. Additivity is clear. The operators
$b\mapsto a\ast b$ are the restrictions of
$\mathrm{Exp}(\Lambda _ {\Omega(a)})-1$ to
$0\oplus A.$ By Lemma 10.1 below, a product of
$i$ of them kills every element which is killed by all products of
$i$ left multiplications. Finally all products of
$n$ left multiplications vanish if
$\vert A\vert =p^n,$ by the argument of Lemma 6.7 for
$0\subseteq A.$

(b) On $A=(\mathbb{Z}/p)^2$ put
$x\circ y=(x _ 1+y _ 1+x _ 1y _ 2,\thinspace y _ 2)$ if
$x _ 2=0,$ and
$x\circ y=x+y$ otherwise. Then
$x\ast y=(x _ 1y _ 2,0)$ or
$0,$ so
$b\mapsto a\ast b$ is additive and
$A\ast (A\ast A)=0.$ For all
$a$ one has
$(ia)\circ(ja)=(i+j)a,$ so
$a^{\circ i}=ia.$ If
$a _ 2=0,$ then
$(ia)\circ b=(ia _ 1+b _ 1+ia _ 1b _ 2,b _ 2)$ is obtained by applying
$b\mapsto a\circ b$
$i$ times. If
$a _ 2\ne0,$ then
$(ia)\circ b=ia+b,$ also when
$p\mid i.$ So
$A$ is a pseudobrace. But

```math
\begin{aligned}
&(0,1)\circ\big((1,-1)\circ(0,1)\big) \\
&=(0,1)\circ(1,0)=(1,1)
\end{aligned}
```

and

```math
\begin{aligned}
&\big((0,1)\circ(1,-1)\big)\circ(0,1) \\
&=(1,0)\circ(0,1)=(2,1).
\end{aligned}
```

(c) Apply (a) to the rings of Theorem 7.4.

**Lean** [`pseudobraces`](../lean/kourovka-21-123/Flow21123/Main.lean#L153), [`orbit_pseudo`](../lean/kourovka-21-123/Flow21123/Isometry.lean#L106), [`Pseudo.example_of_order_sq`](../lean/kourovka-21-123/Flow21123/Pseudobrace.lean#L130)

[Previous section](division-counts.md) · [Contents](README.md#contents) · [Next section](brace-structure.md)
