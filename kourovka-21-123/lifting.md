# 12. Lifting beyond the universal range

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

The bound $3m\le p+1$ is uniform over a class of rings. The following criterion works throughout the domain of the series for an individual ring.

### Theorem 12.1

Let $A$ be a pre-Lie ring with
$\mathrm{C}(m),$
$p^n A=0$ and
$2m\le p-1.$ Suppose there is a surjective homomorphism
$f:B\to A$ of pre-Lie rings such that

```math
\begin{aligned}
&B\text{ satisfies }\mathrm{C}(m), \\
&p^{2n}B=0,\qquad f(B[p^n])=0.
\end{aligned}
```

Then $W$ is bijective and the factorial group of flows is a left brace. This holds also if
$A$ is a quotient of a pre-Lie ring without p-torsion satisfying (1.3). No finiteness is required.

**Proof.** Choose a lift of each letter to $B.$ The map
$F:\mathbb{Z}/p^{2n}\oplus B\to\mathbb{Z}/p^n\oplus A$ given by reduction and
$f$ is onto and kills the subgroup killed by
$p^n$ of its source. It intertwines the affine letters and hence the divided values by the cut formula. It suffices to verify part (a) of Proposition 5.4 for the affine Lie family downstairs.

Take a generator $q\langle w\rangle$ with
$p^s q\in\mathbb{Z} _ {(p)},$
$\vert w\vert \ge(p-1)s+1.$ For
$s\ge n$ its value downstairs vanishes by Proposition 3.2(b). Otherwise let
$U$ be its value upstairs. The operator
$p^sU$ lies in the affine Lie family there, by ordinary commutator closure and integrality of the coefficient
$p^s q.$ Its image lies in
$p^s(\mathbb{Z}/p^{2n}\oplus B),$ so by (5.1) we have
$p^s U=p^s\Lambda _ b$ for some
$b\in B.$ Thus
$U-\Lambda _ b$ has image in the subgroup killed by
$p^s$ and
$FU=F\Lambda _ b=\Lambda _ {f(b)}F.$ Surjectivity gives the required value downstairs. The product formula and the orbit argument of Section 5 now apply.

For a lift $B _ 0$ without p-torsion, (1.3) implies
$\mathrm{C}(m)$ by Lemma 2.1. Pass to
$B=B _ 0/p^{2n}B _ 0$ using the proof of the bounds in Proposition 10.3, which only uses
$\mathrm{C}(m).$ The map to
$A$ factors through
$B.$ If
$p^nx\in p^{2n}B _ 0,$ cancellation gives
$x\in p^nB _ 0,$ so its image in
$A$ is zero.

**Lean** [`Defined.lifted_lie`](../lean/kourovka-21-123/Flow21123/Lift.lean#L33), [`Defined.lift_twice`](../lean/kourovka-21-123/Flow21123/Lift.lean#L122), [`Defined.lift_free`](../lean/kourovka-21-123/Flow21123/Lift.lean#L129)

In particular the rings of Theorem 7.4 admit no such lift. The argument only uses finite precision. No completeness of a torsion-free ring, or convergence in that ring, is needed.

**Lean** [`Obstruction.no_lift`](../lean/kourovka-21-123/Flow21123/Terms.lean#L54)

[Previous section](factor-braces.md) · [Contents](README.md#contents) · [Next section](verification.md)
