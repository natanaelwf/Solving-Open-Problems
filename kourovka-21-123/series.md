# 2. The two series

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

Throughout, $p$ is a prime,
$m\ge1,$ and
$A$ is a pre-Lie ring with
$p^nA=0$ and
$\mathrm{C}(m).$

## 2.1 Consequences of the length conditions

Legendre's formula gives, for $j\ge1,$

**Equation (2.1).**

```math
(p-1)\,s_j\le j-1,\qquad v_p(j)\le s_j .
```

### Lemma 2.1

Given (1.3), condition (1.4) is equivalent to its case $i=1,$ which says that products of
$m$ left multiplications kill
$A[p].$ For
$s\ge0$ every product of at least
$ms$ left multiplications kills
$A[p^s],$ and for
$s\ge1$ every product of at least
$ms-1$ left multiplications maps
$A$ into
$p^sA.$

**Proof.** Let $T$ be a product of
$m$ left multiplications. By (1.3),
$Tx=py$ for some
$y,$ where
$y=L _ {a _ 1}y'$ if the last
$m-1$ factors send
$x$ to
$py'.$ If
$p^ix=0$ and the case
$i=1$ holds, then
$p^iy=T(p^{i-1}x)=0.$ This proves the first assertion. By (1.4),
$TA[p^s]\subseteq A[p^{s-1}]$ for
$s\ge1,$ and the second assertion follows by induction. For the third, write a product of
$ms-1$ operators as
$T'T''$ with
$m$ operators in
$T'$ and
$m(s-1)-1$ in
$T'',$ if
$s\ge2.$ By induction
$T''x=p^{s-1}y,$ and
$T'y\in pA.$

## 2.2 Admissible terms

Let $a,x\in A$ and
$j\ge1.$ We call
$z\in A$ an *admissible term* of degree
$j$ for
$(a,x)$ if there are
$i\ge0$ and
$y\in A$ with

**Equation (2.2).**

```math
\begin{aligned}
&i+ms_j\le j-1, \\
&p^{s_j}y=L_a^{\,i}x, \\
&\gamma_jz=L_a^{\,j-1-i}y .
\end{aligned}
```

Thus $z$ is obtained by
$i$ multiplications, a division by
$p^{s _ j}$ with any available root, at least
$ms _ j$ further multiplications, and a division by the unit
$\gamma _ j.$ The series are

**Equation (2.3).**

```math
\begin{aligned}
&W(a)=\sum_{j\ge1}z_j\quad\text{for }x=a, \\
&V(a,b)=\sum_{j\ge1}z_j\quad\text{for }x=a\cdot b,
\end{aligned}
```

with an admissible term $z _ j$ in each degree. Since
$\gamma _ j$ is invertible modulo
$p^n,$
$z$ is determined by
$i$ and
$y.$

### Proposition 2.2

Suppose $2m\le p-1.$ For all
$a,x\in A$ and
$j\ge1$ there is exactly one admissible term of degree
$j,$ and it is zero for
$j\gt 2mn.$ Hence
$W$ and
$V$ are well-defined maps.

**Proof.** By (2.1), $2ms _ j\le j-1.$ If
$s _ j=0$ take
$i=0$ and
$y=x.$ If
$s _ j\gt 0$ take
$i=ms _ j-1.$ By Lemma 2.1 the element
$L _ a^ix$ has a root
$y,$ and
$j-1-i\ge ms _ j+1.$ For uniqueness let
$(i,y)$ and
$(i',y')$ satisfy (2.2) with
$i\le i'.$ Then
$p^{s _ j}(L _ a^{i'-i}y-y')=0,$ and the remaining
$j-1-i'\ge ms _ j$ multiplications kill this difference. If
$j\gt 2mn,$ then
$ms _ j\le (j-1)/2,$ so in that position at least
$mn$ multiplications follow the division, and they kill
$A=A[p^n].$

**Lean** [`Defined.all_terms`](../lean/kourovka-21-123/Flow21123/Terms.lean#L38), [`Defined.canonical`](../lean/kourovka-21-123/Flow21123/Series.lean#L140), [`Flexible`](../lean/kourovka-21-123/Flow21123/Series.lean#L31)

## 2.3 How the formulas of the source are read

Let $\rho^{-1}: pA\to A$ be a map with
$p\thinspace \rho^{-1}(x)=x.$ A *legal calculation* starting at
$x$ is a sequence of multiplications by
$a$ and applications of
$\rho^{-1},$ in any order, in which
$\rho^{-1}$ is applied to elements of
$pA$ only. If it contains
$i$ multiplications and
$s$ divisions and gives
$y,$ then
$p^sy=L _ a^ix,$ by induction. Hence a legal calculation with
$s _ j$ divisions, followed by at least
$ms _ j$ multiplications, gives the admissible term.

### Proposition 2.3

Suppose $2m\le p-1.$

**(a)** For every map $\rho^{-1}$ the calculation with
$m-1$ multiplications before the first division and
$m$ multiplications between consecutive divisions is legal.

**(b)** There is a map $\rho^{-1}$ for which the literal formula (1.5), with
$s _ j$ consecutive divisions, is legal in all degrees and on all arguments.

**(c)** Part (b) fails for some maps with $\rho^{-1}(0)=0.$ For
$m\ge2$ there are such examples in degree
$2p$ on nonzero arguments.

**Proof.** (a) follows from (1.3). For (b) put $\rho^{-1}(0)=0.$ For
$0\ne x\in pA$ let
$h$ be maximal with
$x\in p^hA,$ write
$x=p^hv$ and put
$\rho^{-1}(x)=p^{h-1}v.$ Then
$\rho^{-1}(p^{i+1}A)\subseteq p^iA$ for all
$i,$ and
$L _ a^{ms _ j-1}x\in p^{s _ j}A.$ For (c) take
$A=\mathbb{Z}/p\oplus\mathbb{Z}/p^{2p}$ with
$x\cdot y=(0,p\thinspace x _ 2y _ 2).$ This product is commutative and associative, and
$\mathrm{C}(2)$ holds. For
$0\ne x=(0,pu)\in pA$ put
$\rho^{-1}(x)=(1,u),$ with some choice of
$u.$ Let
$a=(0,1).$ In degree
$2p$ one has
$s _ {2p}=2,$ and the first division is applied to
$(0,p^{2m-1})\ne0.$ Its result has first coordinate
$1$ and is not in
$pA.$ The admissible term is nonzero, since
$L _ a^{2p-2m}(0,p^{2m-3})=(0,p^{2p-3}).$

**Lean** [`Defined.block`](../lean/kourovka-21-123/Flow21123/Source.lean#L126), [`Defined.consecutive`](../lean/kourovka-21-123/Flow21123/Source.lean#L197), [`consecutive_failure`](../lean/kourovka-21-123/Flow21123/Main.lean#L112)

Here are the precise distinctions used in applying these results.

**(i)** *Prime-to-p part.* In P, Definition 64, and M, Definition 23, the equations $j!=p^{s _ j}\gamma _ j$ and
$p∤\gamma _ j$ determine
$s _ j$ uniquely. In both sums we bind the degree of
$E$ to the index of summation, so that the summand is
$\sigma _ j E _ {j,a}.$ Leaving
$j$ free in a sum over
$i$ does not define the stated map. M, Remark 24, also gives
$p^{s _ j}E _ {j,a}(b)=L _ a^j b.$ This last equality alone does not select a root on a group with torsion. Formula (1.5) does.

**(ii)** *Branch condition.* P, Definition 60, tests divisibility of $s _ j$ by
$p$ in one clause and nondivisibility of
$j$ in the other. In degree
$p$ neither clause applies. M, Definition 19, tests
$p\mid j$ and
$p∤ j.$ Its latter clause puts
$s _ j=0$ and
$E _ {j,a}=L _ a^j,$ although
$s _ {p+1}=1.$ If one changes
$s _ {p+1}$ in the factorial decomposition as well, there is no unit
$\gamma _ {p+1}.$ If one keeps the factorial unit and follows the clause for
$E,$ Theorem E(b) applies. It allows either convention in the orbit series.

**(iii)** *Unit.* Iteration on the unit means $L _ a^{i+1}\mathbf{e}=L _ a(L _ a^i\mathbf{e}).$ The self-referential equation
$y=L _ a y$ would force
$y=0$ by nilpotency. We use
$\eta _ j=ms _ j$ as the cut for both inputs. Taken literally, the nested subscript
$\eta _ {s _ j}$ in the display for the unit would give
$\eta _ 1=0$ in degree
$p.$ It would require a pullback of the unit itself. For instance, in
$\mathbb{Z}/p^n\oplus A,$
$n\gt 0,$ its first coordinate is
$1,$ which is not divisible by
$p.$ The unit here only records the first multiplication.

**(iv)** *Iterates.* M, Section 3.1, assumes an iterated pullback on $p^kA.$ This can be imposed simultaneously for every
$k$ by the construction in (b). It is extra information about the choice in M, Definition 18. If division by
$p^k$ is instead a single choice of a preimage under multiplication by
$p^k,$ (2.2) applies directly. For
$j\gt 0,$
$j-2ms _ j\ge1,$ so every legal consecutive calculation has enough multiplications left. In (a) the counts start after the first multiplication, which produces
$x=a$ or
$x=L _ a b.$

**(v)** *Moving divisions.* For a given left multiplication $T,$ if
$p^s x=b,$
$p^s y=Tb,$ then
$T^iy=T^{i+1}x$ for
$i\ge ms$ since
$y-Tx\in A[p^s].$ This proves the commutation used in M, Remark 22, with the pre-Lie product and legal roots. The number here counts the divisions actually made. In P, Remark 63, the display uses
$j$ divisions with only
$\eta _ j$ multiplications left on one side. For
$j=1,$
$\eta _ 1=0.$ In (c), take
$b=(0,p)$ and
$T=L _ a.$ Then
$Tb=(0,p^2)\ne0,$ so
$\rho^{-1}(Tb)$ has first coordinate
$1$ whereas
$T\rho^{-1}(b)$ has first coordinate
$0.$ Neither the stronger identity nor a claim of additivity of
$\rho^{-1}$ is used here.

**Lean** [`nested_cut`](../lean/kourovka-21-123/Flow21123/Readings.lean#L51), [`Defined.fixed_zero`](../lean/kourovka-21-123/Flow21123/Terms.lean#L95), [`move_root`](../lean/kourovka-21-123/Flow21123/Readings.lean#L68), [`Mixed.move_failure`](../lean/kourovka-21-123/Flow21123/Terms.lean#L65)

These are comparisons with P and M. The typeset version of record was unavailable for line-by-line comparison. Nothing in the mathematical statements depends on which numbering or notation was used there.

## 2.4 The series for large m

### Proposition 2.4 (Theorem B(c))

Let $m\ge2$ and
$2m\ge p+1.$ There are a finite pre-Lie ring with
$p^2A=0$ and
$\mathrm{C}(m)$ and an element
$a\in A$ such that no admissible term of degree
$p$ exists for
$(a,a).$ Moreover, for every
$i\le p-1$ and every
$y$ with
$py=L _ a^ia$ there is
$y'$ with
$py'=L _ a^ia$ and
$L _ a^{p-1-i}y'\ne L _ a^{p-1-i}y.$

**Proof.** Let $R=\mathbb{Z}/p^2\mathbb{Z}$ and let
$D$ be the shift
$(f _ 0,\ldots,f _ {m-1})\mapsto(0,f _ 0,\ldots,f _ {m-2})$ on
$R^m.$ Let
$K\subseteq R^m$ consist of the vectors with
$pf _ i=0$ for
$i\lt m-1.$ Then
$DK\subseteq K.$ Put
$A=R\oplus K$ with
$(r,f)\cdot(s,g)=(0,r\thinspace Dg).$ Both sides of (1.1) are zero, because
$L _ {(0,f)}=0$ and the operators
$L _ {(r,f)}$ commute. A product of
$m-1$ left multiplications sends
$(s,g)$ to a multiple of
$(0,D^{m-1}g)=(0,(0,\ldots,0,g _ 0)),$ which lies in
$pA,$ since
$g _ 0\in pR.$ A product of
$m$ left multiplications is zero. Hence
$\mathrm{C}(m)$ holds.

Let $t=(p,0,\ldots,0)\in K$ and
$a=(1,t).$ Then
$L _ a^ia=(0,D^it)$ for
$i\ge1.$ If
$i\le m-2,$ then
$L _ a^ia\notin pA.$ For
$m-1\le i\le p-1$ and any root
$y$ the element
$y'=y+(0,t)$ is another root, and
$L _ a^{p-1-i}(0,t)=(0,D^{p-1-i}t)\ne0,$ because
$p-1-i\le p-m\le m-1.$ An admissible term would require a root for some
$i\le p-1-m\le m-2.$

**Lean** [`undefined`](../lean/kourovka-21-123/Flow21123/Main.lean#L140), [`Domain.ambiguous`](../lean/kourovka-21-123/Flow21123/Domain.lean#L177)

[Previous section](README.md) · [Contents](README.md#contents) · [Next section](divided-words.md)
