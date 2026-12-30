# 10. Structure of the brace

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

Let $3m\le p+1,$
$2m\le p-1,$ and let
$A$ be a pre-Lie ring with
$p^nA=0$ and
$\mathrm{C}(m),$ with its group of flows. Theorem C allows one to translate properties. We record those which hold for each element or each subgroup without a change of coordinates.

### Lemma 10.1

In the setting of Section 3 let $x\in M$ be killed by all words of length
$i.$ Then
$[[f]]x=0$ for all
$f\in\mathcal{E} _ i.$

**Proof.** Let $2ms+i\le\vert w\vert$ and
$w=ab$ with
$\vert b\vert =i.$ Then
$D _ s(w)=D _ s(a)E(b).$

### Proposition 10.2

**(a)** $W(ia)\circ W(ja)=W((i+j)a),$ and
$W(ia)\circ x$ is obtained from
$x$ by
$i$ applications of
$y\mapsto W(a)\circ y,$ for
$i,j\ge0.$

**(b)** $x^{\circ i}=0$ if and only if
$ix=0.$ In particular every element has the same order in
$(A,+)$ and in
$(A,\circ).$

**(c)** $a\ast x=0$ for all
$x$ if and only if
$a\cdot x=0$ for all
$x.$

**(d)** For every $i$ an element
$x$ is killed by all products of
$i$ operators
$L _ a$ if and only if it is killed by all products of
$i$ operators
$b\mapsto a\ast b.$ If
$\vert A\vert =p^k,$ all products of
$k$ such operators vanish.

**Proof.** (a) follows from $H _ {ia}=H _ a^i$ and (5.3). For (b) let
$x=W(a).$ Then
$x^{\circ i}=W(ia)$ is zero if and only if
$ia=0,$ and by (4.3) for the vector
$i\mathbf{e}$ this is equivalent to
$iW(a)=0.$ (c) If
$a\cdot x=0$ for all
$x,$ then
$W(a)=a$ by (2.2), so
$\Omega(a)=a$ and
$a\ast x=V(a,x)=0.$ Conversely let
$a\ast x=0$ for all
$x.$ By (4.3),
$\Omega(a)\cdot x=0$ for all
$x,$ so
$a=W(\Omega(a))=\Omega(a).$ (d) By Lemma 10.1, applied to the letters
$\Lambda _ a$ and to
$\mathrm{Exp}(\Lambda _ a)-1,$ and conversely to the letters
$\mathrm{Exp}(\Lambda _ a)-1$ and their logarithms, the two kinds of words of length
$i$ kill the same elements of
$A.$ The last statement follows as in Lemma 6.7.

**Lean** [`Setup.powers`](../lean/kourovka-21-123/Flow21123/Structure.lean#L77), [`Setup.same_order`](../lean/kourovka-21-123/Flow21123/Structure.lean#L95), [`Setup.socle`](../lean/kourovka-21-123/Flow21123/Structure.lean#L116), [`Setup.same_layers`](../lean/kourovka-21-123/Flow21123/Structure.lean#L52), [`nilpotency`](../lean/kourovka-21-123/Flow21123/Main.lean#L77)

### Proposition 10.3

Let $K$ be a two-sided ideal of the pre-Lie ring such that
$A/K$ satisfies
$\mathrm{C}(m).$ Then
$K$ is an ideal of the brace, and
$A/K$ with the induced operations is the group of flows of the pre-Lie ring
$A/K.$ This applies to
$K=p^iA$ and to
$K=A[p^i]$ for all
$i\ge0.$

**Proof.** The first statement follows from the proof of Theorem C(c) for the projection $A\to A/K,$ which does not use finiteness in this direction. Condition (1.3) passes to quotients. By Lemma 2.1 it remains to show that a product
$T$ of
$m$ left multiplications sends
$x$ into
$K$ if
$px\in K.$ For
$K=A[p^i]$ this is (1.4) for
$i+1.$ Let
$K=p^iA$ with
$i\ge1$ and
$px=p^iy.$ Then
$x-p^{i-1}y\in A[p],$ so
$Tx=p^{i-1}Ty\in p^iA.$

**Lean** [`descent`](../lean/kourovka-21-123/Flow21123/Quotients.lean#L138), [`standard_bounds`](../lean/kourovka-21-123/Flow21123/Quotients.lean#L84)

Put $\lambda _ x(y)=x\circ y-x.$ By Rump (2007) the map
$(x,y)\mapsto(z,\lambda _ z^{-1}(x)),$
$z=\lambda _ x(y),$ is an involutive nondegenerate set-theoretic solution of the Yang–Baxter equation. It is therefore attached to every pre-Lie ring in Theorem B(a), and the solutions of
$A$ and of its quotients in Proposition 10.3 are compatible. The formalization contains a direct verification for arbitrary left braces ([`IsBrace.yang_baxter`](../lean/kourovka-21-123/Flow21123/YangBaxter.lean#L141)).

[Previous section](pseudobraces.md) · [Contents](README.md#contents) · [Next section](factor-braces.md)
