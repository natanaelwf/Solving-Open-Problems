# Groups of flows of pre-Lie rings

## The exact range and the correspondence with braces

**On Problem 21.123 of the Kourovka Notebook**

**Author:** Natanael Wildner Fraga  
**First public version:** [28 August 2026](https://doi.org/10.20944/preprints202608.2109.v1)  
**Revised:** 30 December 2026  
**Status:** Solution under the factorial convention and counterexamples for the alternative readings  
**Field:** Nonassociative algebra, finite groups, braces

[Full paper (PDF)](flows.pdf) · [LaTeX](flows.tex) · [Lean proofs](../lean/kourovka-21-123/) · [Sources](sources.md)

## Abstract

Problem 21.123 of the Kourovka Notebook asks whether the extension of the group of flows to finite pre-Lie rings proposed by Smoktunowicz produces groups. For $p\gt 3$ the answer depends on how two conflicting prescriptions for division by
$p$ are read. For Property 3 and
$v _ p(j!)$ divisions in degree
$j,$ the answer is yes. A compatible choice of roots makes every required iterate legal, and every legal calculation with the specified number of remaining multiplications gives the same left brace. An arbitrary right inverse of multiplication by
$p$ need not admit these iterates. Omitting the divisions in the action when
$p∤ j$ can destroy associativity, even with a bijective orbit map.

For the two length conditions with parameter $m\ge2,$ the universal group construction works exactly when
$3m\le p+1.$ In the domain
$2m\le p-1$ of the series, the inverse logarithmic construction has the same sharp threshold. Both coordinate maps are bijective and preserve all congruences modulo
$p^s$ in both directions throughout this wider domain. Beyond the threshold the logarithmic formulas can be incompatible with every biadditive product. In the positive range the two constructions are mutually inverse and preserve homomorphisms. On a finite abelian p-group with
$\vert A[p]\vert =p^r$ this includes all left nilpotent pre-Lie products and all left braces if
$3r+1\le p,$ independently of the order. If
$\vert A\vert \le p^{r+2},$ the exact uniform bound for the prescribed cuts is
$2r+3\le p.$ We also compute the weighted average used on factor braces and determine the effect of its normalization. The factorial division counts are forced even on the resulting normalized quotients. The proofs and counterexamples are formalized in Lean 4.

**Keywords.** Pre-Lie ring, left brace, group of flows, Lazard correspondence, Yang–Baxter equation.

**2020 Mathematics Subject Classification.** 17D25, 16T25, 20D15, 17B60.

## Contents

1. [Introduction](#1-introduction)
2. [The two series](series.md)
3. [Division of words on a torsion module](divided-words.md)
4. [Exponentials and Lie polynomials](lie-polynomials.md)
5. [From Lie rings to groups](lie-rings-to-groups.md)
6. [From groups to Lie rings](groups-to-lie-rings.md)
7. [The obstruction for 3m ≥ p + 2](obstruction.md)
8. [The number of divisions](division-counts.md)
9. [Pseudobraces](pseudobraces.md)
10. [Structure of the brace](brace-structure.md)
11. [The weighted sum on factor braces](factor-braces.md)
12. [Lifting beyond the universal range](lifting.md)
13. [The formal verification and references](verification.md)

## 1. Introduction

## 1.1 The problem

A *left pre-Lie ring* is an abelian group $A$ with a biadditive product whose left multiplications
$L _ a: b\mapsto a\cdot b$ satisfy

**Equation (1.1).**

```math
\begin{aligned}
&L_{a\cdot b-b\cdot a}=L_aL_b-L_bL_a \\
&(a,b\in A).
\end{aligned}
```

Agrachev and Gamkrelidze (1981) attached a group to a pre-Lie algebra over a field of characteristic zero in the setting of chronological algebras. In the formal neighbourhood of zero, let $W(a)=\sum _ {j\ge1}L _ a^{j-1}a/j!$ and
$V(a,b)=\sum _ {j\ge1}L _ a^jb/j!.$ Then
$W$ has a formal inverse, and with
$\Omega=W^{-1}$ the operation

**Equation (1.2).**

```math
a\circ b=a+b+V(\Omega(a),b)
```

is a group law on $A,$ called the *group of flows*. It satisfies
$a\circ(b+c)=a\circ b-a+a\circ c,$ so that
$(A,+,\circ)$ is a left brace in the sense of Rump (2007). For pre-Lie rings of order
$p^n$ with
$n+1\lt p$ the denominators are harmless. Smoktunowicz (2025a) proposed an extension to arbitrary
$n$ under two conditions on products, called Property 3. The division by
$p$ is replaced by a map
$\rho^{-1}: pA\to A$ with
$p\thinspace \rho^{-1}(x)=x.$ The following is Problem 21.123 of the Kourovka Notebook (Khukhro and Mazurov 2026, p. 204), proposed by A. Smoktunowicz. Does this construction produce groups? As noted there, an affirmative answer also gives braces, and hence solutions of the Yang–Baxter equation.

Let $p$ be a prime, let
$m\ge1,$ and write
$A[p^i]=\lbrace x\in A:p^ix=0\rbrace.$ We say that
$A$ satisfies
$\mathrm{C}(m)$ if

**Equation (1.3).**

```math
L_{a_1}L_{a_2}\cdots L_{a_{m-1}}a_m\in pA,
```

**Equation (1.4).**

```math
\begin{aligned}
&L_{a_1}L_{a_2}\cdots L_{a_m}\,A[p^i]\subseteq p\,\big(A[p^i]\big) \\
&(i\ge1)
\end{aligned}
```

for all $a _ 1,\ldots,a _ m\in A.$ Condition (1.3) involves
$m$ elements and
$m-1$ operators, condition (1.4) involves
$m$ operators. Property 3 is
$\mathrm{C}(m)$ for
$m=⌊(p-1)/4⌋.$ The conditions become weaker when
$m$ grows. For
$p=5,7$ Property 3 says
$\mathrm{C}(1),$ forcing
$A=pA=0$ in finite p-power order. For
$j\ge1$ put

```math
s_j=v_p(j!),\qquad \gamma_j=j!/p^{s_j}.
```

For $p^nA=0$ let
$\sigma _ j$ be an integer with
$\sigma _ j\gamma _ j\equiv1$ modulo
$p^n.$ Under the *factorial convention*, the two series use

**Equation (1.5).**

```math
\sigma_j\,L_a^{\,j-ms_j}(\rho^{-1})^{s_j}L_a^{\,ms_j}(\,\cdot\,),
```

applied to a formal unit for $W$ and to
$b$ for
$V,$ with
$L _ a\mathbf{e}=a.$ When
$s _ j=0$ this just means
$\sigma _ j L _ a^j.$ The formula requires the consecutive pullbacks to exist. We will also allow them to be separated by multiplications.

The Notebook cites Definition 66 of the journal article. We use two accessible texts of Smoktunowicz (2025a), the preprint arXiv:2410.20440v2, Part II (P), and the peer-reviewed manuscript deposited at Edinburgh (M). The numbering below is internal to those texts. The operation itself is the same in both. The prescriptions for its two inputs differ in detail.

| Ingredient | P | M |
| --- | --- | --- |
| Property 3 and the map on $pA$ | Definition 59 | Definition 18 |
| Divided operators | Definition 60 | Definition 19 |
| Moving a pullback | Remark 63 | Remark 22 |
| The two series | Definition 64 | Definition 23 |
| Orbit map | Theorem 65 | Theorem 25 |
| The operation (1.2) | Definition 66 | Definition 26 |

The factorial convention follows from the displayed factorization of $j!$ in both definitions of the series. The separate *index convention* in M, Definition 19, omits the divisions when
$p∤ j.$ Section 2.3 specifies each reading. The distinction changes the answer on pre-Lie rings satisfying Property 3. Section 11 treats the more restrictive question about pre-Lie rings obtained from a given brace.

## 1.2 Results

We first give the positive answer and specify its hypotheses.

### Theorem A (Problem 21.123, factorial convention)

Let $p\gt 3$ be a prime and let
$A$ be a pre-Lie ring of order
$p^n$ with Property 3. For every map
$\rho^{-1}: pA\to A$ with
$p\thinspace \rho^{-1}(x)=x$ the two series can be computed with legal divisions. All maps
$\rho^{-1}$ and all legal positions of the divisions, with at least
$ms _ j$ multiplications after the last division in degree
$j,$ give the same maps
$W$ and
$V.$ A single choice of
$\rho^{-1}$ makes (1.5) legal in every degree on every input. The map
$W$ is bijective, the operation (1.2) is a group law, and
$(A,+,\circ)$ is a left brace.

**Lean** [`answer`](../lean/kourovka-21-123/Flow21123/Main.lean#L91)

The proof does not use the particular value of $m.$ It works for
$3m\le p+1,$ and this is the exact condition.

### Theorem B (Exact range)

Let $p$ be a prime and
$m\ge2.$

**(a)** If $3m\le p+1,$ then for every pre-Lie ring
$A$ with
$p^nA=0$ and
$\mathrm{C}(m)$ the admissible series are defined and independent of all choices,
$W$ is bijective, and
$(A,+,\circ)$ is a left brace. The ring may be infinite.

**(b)** If $3m\ge p+2$ and
$2m\le p-1,$ then there is a finite pre-Lie ring of p-power order with
$\mathrm{C}(m)$ for which
$p^5A=0,$ the series are independent of all choices and
$W$ is bijective, but
$\circ$ is not associative.

**(c)** If $2m\ge p+1,$ then there is a finite pre-Lie ring of p-power order with
$\mathrm{C}(m)$ and an element
$a$ for which the term of degree
$p$ of
$W(a)$ has no well-defined value.

Consequently the construction is defined and gives a group for all finite pre-Lie rings of p-power order with $\mathrm{C}(m)$ if and only if
$3m\le p+1.$

**Lean** [`group_of_flows`](../lean/kourovka-21-123/Flow21123/Main.lean#L61), [`obstruction`](../lean/kourovka-21-123/Flow21123/Main.lean#L124), [`undefined`](../lean/kourovka-21-123/Flow21123/Main.lean#L140), [`threshold`](../lean/kourovka-21-123/Flow21123/Main.lean#L176)

Thus $⌊(p-1)/4⌋$ may be replaced by
$⌊(p+1)/3⌋,$ and by no larger number if
$p\ge5.$ The case (b) occurs for every prime
$p\ge7.$ The next theorem describes the braces that arise. For a left brace put
$a\ast b=a\circ b-a-b,$ and say that a brace satisfies
$\mathrm{C}(m)$ if (1.3) and (1.4) hold for the additive maps
$b\mapsto a\ast b$ in place of
$L _ a.$

### Theorem C (Correspondence)

Let $p\gt 2,$
$m\ge1,$
$3m\le p+1,$ and let
$A$ be a finite abelian group with
$p^nA=0.$

**(a)** The group of flows is a bijection from the set of pre-Lie products on $A$ with
$\mathrm{C}(m)$ onto the set of left brace structures on
$A$ with
$\mathrm{C}(m).$

**(b)** The inverse is given by logarithmic series. If $T _ a(b)=a\ast b,$ then

**Equation (1.6).**

```math
\begin{aligned}
&\Omega(a)=\sum_{j\ge1}\frac{(-1)^{j-1}}{j}\,T_a^{\,j-1}a, \\
&\Omega(a)\cdot b=\sum_{j\ge1}\frac{(-1)^{j-1}}{j}\,T_a^{\,j}b,
\end{aligned}
```

where the divisions by $p$ are made in the same way as before.

**(c)** An additive map between two such groups preserves the pre-Lie products if and only if it preserves the multiplications of the corresponding braces.

**Lean** [`flowEquiv`](../lean/kourovka-21-123/Flow21123/Main.lean#L250), [`flowEquiv_spec`](../lean/kourovka-21-123/Flow21123/Main.lean#L256), [`flow_hom`](../lean/kourovka-21-123/Flow21123/Main.lean#L285), [`log_series`](../lean/kourovka-21-123/Flow21123/LogSeries.lean#L15)

Theorem 6.9 proves that throughout $2m\le p-1$ both
$W$ and the first sum in (1.6) are bijections on their respective inputs. Each preserves and reflects congruences modulo every
$p^s.$ The bound in the inverse direction is sharp even as a test of biadditivity. If
$m\ge2,$
$2m\le p-1$ and
$3m\ge p+2,$ there is a finite brace satisfying
$\mathrm{C}(m)$ on which no biadditive product satisfies (1.6). This is Theorem 7.5.

Every finite brace of prime power order is left nilpotent. At small additive rank the length conditions needed here follow from that nilpotency. A pre-Lie ring is *left nilpotent* if all products of $k$ left multiplications vanish for some
$k.$

### Theorem D (Rank and order)

Let $p\gt 2$ and let
$A$ be a finite abelian p-group with
$\vert A\vert =p^N$ and
$\vert A[p]\vert =p^r.$ Suppose either

```math
\begin{aligned}
&3r+1\le p \\
&\text{or}\qquad 2r+3\le p \\
&\text{ and }\ N+r+1\le p .
\end{aligned}
```

The group of flows with $m=r+1$ is a bijection from all left nilpotent pre-Lie products on
$A$ onto all left brace structures on
$A.$ An additive endomorphism is a homomorphism between two such products exactly when it preserves the corresponding brace laws.

**Lean** [`small_rank`](../lean/kourovka-21-123/Flow21123/Main.lean#L297), [`rank_hom`](../lean/kourovka-21-123/Flow21123/RankDomain.lean#L106), [`rank_size`](../lean/kourovka-21-123/Flow21123/JointRank.lean#L39)

The first alternative is independent of the order. In the class $N\le r+2,$ or equivalently
$\vert pA\vert \le p^2,$ the exact uniform rank bound for these cuts is
$2r+3\le p,$ by Proposition 6.8. For groups covered by Theorem D the classification of left braces with additive group
$A$ is equivalent to that of left nilpotent pre-Lie rings with additive group
$A,$ including isomorphisms and automorphism groups.

The next result concerns the number of divisions. The source contains a second rule, which tests the divisibility of the index $j$ and omits the division when
$p∤ j.$ More generally, fix nonnegative integers
$r(j)$ and
$t(j)$ for
$j\ge1,$ and perform
$r(j)$ divisions in degree
$j$ of
$W$ and
$t(j)$ divisions in degree
$j$ of
$V,$ keeping the unit parts
$\gamma _ j.$

### Theorem E (Number of divisions)

Let $p\ge5$ be a prime and
$m\ge2.$

**(a)** The construction with the numbers $r,t$ is defined and associative for all finite pre-Lie rings of p-power order with
$\mathrm{C}(m)$ if and only if
$3m\le p+1$ and
$r(j)=t(j)=v _ p(j!)$ for all
$j\ge1.$

**(b)** Suppose $2m\le p-1.$ Let
$R=\mathbb{Z}/p^{p+1}\mathbb{Z}$ and
$a\cdot b=(0,p\thinspace a _ 1b _ 2)$ on
$R^2.$ If the divisions in
$V$ are made with
$t(j)=v _ p(j!)$ for
$p\mid j$ and
$t(j)=0$ otherwise, then for all numbers
$r(j)$ for which
$W$ is defined and every right inverse
$\Omega$ of
$W,$ the elements
$e=(1,0)$ and
$z=(0,1)$ satisfy
$(e\circ e)\circ z-e\circ(e\circ z)=(0,2p^p)\ne0.$

**Lean** [`classification`](../lean/kourovka-21-123/Flow21123/Main.lean#L202), [`single_test`](../lean/kourovka-21-123/Flow21123/Main.lean#L219), [`index_rule`](../lean/kourovka-21-123/Flow21123/Main.lean#L235)

The test in Theorem 8.2 forces the numbers of divisions by a single power identity on rank-two rings. The restriction on $m$ also needs Theorem B. In (b), both
$r=t$ and
$r(j)=s _ j$ give well-defined series and bijective orbit maps. For every
$p\ge11$ this gives a counterexample with
$m=⌊(p-1)/4⌋.$ For
$p=5,7$ Property 3 forces
$A=0,$ and for
$p=2,3$ the cited definitions of the series with
$p\gt 3$ do not apply.

The pseudobrace question in M, Question 3, is separate. Section 9 gives a pseudobrace of order $p^2$ which is not a brace, for every prime
$p.$ The operations in Theorem B(b) are also pseudobraces.

For the factor braces of M, Question 1, the normalization of the input product matters. With the pullback by $p^k$ in the cited construction, the factorial flows recover the quotient brace, and the index rule can fail even on these inputs. Without the pullback both rules give a group, which need not have the original multiplication. Theorem 11.1 and Corollary 11.2 give precise statements for both quotients.

## 1.3 Relation to earlier work

For rings of order $p^n$ with
$n+1\lt p$ the group of flows and its inverse were studied by Smoktunowicz (2022), Shalev and Smoktunowicz (2024) and in the papers cited there. Trappeniers (2024, Theorem 1.1) proved that for
$k\lt p$ the left braces of order
$p^k$ correspond to the left nilpotent pre-Lie rings of order
$p^k,$ as part of a correspondence between skew braces and post-Lie rings. Theorem D allows arbitrary order at bounded rank. Smoktunowicz (2025a, M, Theorems 2, 35 and 36) considers recovery of a factor brace
$C/C[p^{4k}],$ assuming the length conditions and
$p^{k(p-1)}C=0.$ Here we first recover
$C$ by a logarithm. In Section 11 we compare the resulting product on every torsion quotient with the two normalizations of the weighted sum. This comparison does not use a recovery statement from either source. A related coefficient extraction occurs in the solution of Problem 20.92(a) by Codex gpt-6-astra, Kinyon and Urban (2026, §3.36). There the average uses powers of two on a brace over
$\mathbb{F} _ p$ for
$p$ sufficiently large relative to its dimension.

On the side of groups, the closest analogues are the Lazard correspondence for p-groups of class less than $p$ (Lazard 1954) and the correspondence for powerful p-central groups with
$p\ge5$ due to Weigel, as quoted by Browder and Pakianathan (2000, Theorem 3.8). In both the Baker–Campbell–Hausdorff formula is evaluated on groups with torsion, and the denominators must be absorbed. Here this has to be done for additive groups of operators on
$A$ and simultaneously for the orbit of a vector. The length conditions replace nilpotency, and the condition
$3m\le p+1$ appears as the balance between the length of a Lie word and the room needed to divide it.

## 1.4 Outline of the method

The operators $\Lambda _ a(c,x)=(0,ca+L _ ax)$ on
$M=\mathbb{Z}/p^n\oplus A$ form a Lie ring. We show that their exponentials form a group, and that
$W$ and
$V$ describe its action on
$M.$ Since
$M$ has torsion,
$p^{-s}$ times a word in these operators has to be defined. Section 3 does this for all words of length at least
$2ms$ by placing the division in the middle, and proves that rational identities, substitutions and products may be evaluated. The essential point is closure. The product of two exponentials is the exponential of a Lie series whose denominators are bounded in terms of the degree (Section 4). It remains to see that the value of a *divided* bracket
$p^{-s}[X _ 1,[X _ 2,\ldots]]$ again belongs to the Lie ring of operators. We divide an inner bracket of length
$ms,$ which is possible inside the Lie ring, and need
$m(s+1)-1$ outer brackets to make the result independent of the choice. Since a bracket with the denominator
$p^s$ has length at least
$(p-1)s+1,$ this requires

```math
m(s+1)-1+ms\le(p-1)s+1 ,
```

which for $s=1$ is
$3m\le p+1$ (Section 5). Section 6 contains the converse direction, from groups to Lie rings, by an induction on the length of iterated commutators. The rings in Theorem B(b) are constructed in Section 7 by arranging that exactly this step fails.

## 1.5 Formalization and status

The mathematical results and explicit counterexamples are formalized in Lean 4 with Mathlib. Names of formal statements are given in the text, all in the namespace `Flow`, and Section 13 describes what they say. This revision supersedes [Fraga (2026)](https://doi.org/10.20944/preprints202608.2109.v1). All arguments are given here independently of the earlier version.

[Contents](README.md#contents) · [Next section](series.md)
