# Kourovka Problem 21.123

## Groups of flows of pre-Lie rings

**Natanael Wildner Fraga**

Theorem A is [`Flow.answer`](Flow21123/Main.lean#L91). The [exact range](Flow21123/Main.lean#L176) and [classification of division counts](Flow21123/Main.lean#L202) concern the forward construction. The [converse theorem](Flow21123/Inverse.lean#L118) concerns the logarithmic equations in the domain of the series.

[Statements.lean](Statements.lean) lists definitions and statements in the namespace `Flow`. The [source files](Flow21123/) contain the proofs. The [axiom reports](ReleaseCheck.lean) cover all 86 declarations required by the [kernel replay](Replay.lean).

## Verification

Use Lean 4.24.0, Lake, Python 3.10 or later and Bash. The [manifest](lake-manifest.json) pins Mathlib [v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). In this directory run

```sh
sha256sum -c CONTENTS.sha256
lake exe cache get $(cat imports.txt)
bash verify.sh
```

The cache step is optional. Lake can build dependencies from source. The [verification script](verify.sh) builds the project, prints the statements, replays declarations, checks the import closure and runs the [finite examples](checks/). The [index of names cited in the paper](checks/paper-names.txt) also works in the standalone supplement. When the LaTeX source is present, the script checks it against the index.

The following sections use the numbering of the revised article. The symbols P and M refer respectively to [Part II of the preprint](https://arxiv.org/abs/2410.20440v2) and the [peer-reviewed manuscript](https://www.pure.ed.ac.uk/ws/portalfiles/portal/586346195/AS_submitted_manuscript.pdf) of A. Smoktunowicz.

## Reading the hypotheses

* `Product A` consists of an additive map into the additive endomorphisms of `A` and the commutator identity. No associativity, unit, freeness or torsion-free lift is assumed. The formal unit belongs to an auxiliary affine module.
* `Bounds p m L` quantifies over words in arbitrary entries. The first length is `m−1` operators applied to a vector. The second is `m` operators acting on `A[p^i]`, for every positive `i`. The predicate [`bounds_iff`](Flow21123/Basic.lean#L69) proves the reduction to `i=1` in the presence of the first bound. For a brace, `L` is replaced by `B.star`.
* `Base A p m n` records primality, `m ≥ 1`, `2m ≤ p−1` and an exponent bound `p^n A=0`. [`Defined`](Flow21123/Group.lean#L18) adds the product bounds. [`LogInput`](Flow21123/Logarithm.lean#L17) supplies finiteness and the brace bounds for the logarithm. The extra [`Capacity`](Flow21123/Affine.lean#L112) assumption appears in [`Setup`](Flow21123/Group.lean#L22) and [`BraceSetup`](Flow21123/Logarithm.lean#L154) for the two closure theorems. Its alternatives use the uniform bound, early annihilation at the rank endpoint, or early annihilation together with the vanishing of long words. In particular, the two bijections in Theorem 6.9 do not use that extra hypothesis.
* [`Allowed`](Flow21123/Series.lean#L25) starts after the first application to the affine input. Its argument is `a` for the orbit and `a·b` for the action. The degree is positive. A cut after `i` additional multiplications must leave at least `m r(j)` multiplications and must admit the prescribed root. The unit is always `j!/p^v_p(j!)`. [`AllowedLog`](Flow21123/Series.lean#L38) uses `v_p(j)` and the signed unit of `j`.
* [`Flexible`](Flow21123/Series.lean#L31) allows separate choices of roots and positions for each input and each degree, and requires eventual stabilization with a common cutoff. [`Pullback`](Flow21123/Source.lean#L20), [`Calc`](Flow21123/Source.lean#L24), [`Term`](Flow21123/Source.lean#L52) and [`Literal`](Flow21123/Source.lean#L71) additionally model the source's partial maps and consecutive iterates. Existence of one choice on which every iterate is legal does not extend the domain of every other choice.
* `law Ω V` is the displayed operation. [`IsBrace`](Flow21123/Basic.lean#L112) contains the group axioms and the left brace law. [`IsPseudobrace`](Flow21123/Pseudobrace.lean#L20) uses the positive sign from M, Definition 7. No implication from the pseudobrace identities to associativity is assumed.
* [`Universal`](Flow21123/Main.lean#L169) asks, for each input, for one pair of series and one right inverse with associative law. Thus its failure applies even with that freedom. The negative universal statements use witnesses in the lowest universe. The main affirmative results accommodate arbitrary universes where their types allow it.

## Correspondence between the manuscript and the proofs

### A, 2.2 and 2.3

The canonical evaluation and the domain of iterated pullbacks are distinct assertions.

[`answer`](Flow21123/Main.lean#L91), [`Defined.all_terms`](Flow21123/Terms.lean#L38), [`Defined.canonical`](Flow21123/Series.lean#L140), [`Defined.block`](Flow21123/Source.lean#L126), [`Defined.consecutive`](Flow21123/Source.lean#L197), [`consecutive_failure`](Flow21123/Main.lean#L112)

### Reading of P and M

Covers the nested index on the unit, a self-referential recursion, moving roots and mixing the two rules.

[`nested_cut`](Flow21123/Readings.lean#L51), [`Defined.fixed_zero`](Flow21123/Terms.lean#L95), [`move_root`](Flow21123/Readings.lean#L68), [`Mixed.move_failure`](Flow21123/Terms.lean#L65), [`mixed_index`](Flow21123/Readings.lean#L29)

### B, 2.4 and 5.6

Exact universal inequality for `m ≥ 2`. Failure in the intermediate range is nonassociativity. Farther out a degree may have no admissible value.

[`group_of_flows`](Flow21123/Main.lean#L61), [`obstruction`](Flow21123/Main.lean#L124), [`undefined`](Flow21123/Main.lean#L140), [`threshold`](Flow21123/Main.lean#L176)

### Sections 3 to 5

Rational polynomial relations are evaluated only after the denominator and length estimates. The Lie polynomial arguments are part of the development.

[`System.Eval.cross`](Flow21123/Eval.lean#L309), [`System.Eval.subst`](Flow21123/Eval.lean#L382), [`purity`](Flow21123/Lyndon.lean#L537), [`System.sandwich`](Flow21123/Sandwich.lean#L92), [`Base.lie_value`](Flow21123/LieToGroup.lean#L123), [`Base.exp_closed`](Flow21123/LieToGroup.lean#L185)

### C and 6.6

The equivalence is identified with the formulas. Preservation in both directions refers to the same additive map.

[`flowEquiv`](Flow21123/Main.lean#L250), [`flowEquiv_spec`](Flow21123/Main.lean#L256), [`flow_hom`](Flow21123/Main.lean#L285), [`log_series`](Flow21123/LogSeries.lean#L15)

### D and 6.8

The extra case of the proof uses earlier annihilation on the subgroup killed by `p`. The upper bound concerns the cuts at `m=r+1`.

[`bounds_and_kill`](Flow21123/Rank.lean#L137), [`brace_nil`](Flow21123/Rank.lean#L219), [`System.Room.sandwich`](Flow21123/Sandwich.lean#L209), [`rank_capacity`](Flow21123/Rank.lean#L255), [`small_rank`](Flow21123/Main.lean#L297), [`rank_hom`](Flow21123/RankDomain.lean#L106), [`rank_domain`](Flow21123/RankDomain.lean#L93), [`Shift.no_term`](Flow21123/RankDomain.lean#L66)

### D with an order constraint

If the order is `p^N` and `N+r+1 ≤ p`, the right factor of length at least `p−r` vanishes. This yields both directions in the domain of the cuts. The converse for `N ≤ r+2` uses a ring with `N=r`.

[`System.Ends.divided`](Flow21123/Sandwich.lean#L227), [`size_capacity`](Flow21123/JointRank.lean#L14), [`RealizesRank`](Flow21123/JointRank.lean#L29), [`rank_size`](Flow21123/JointRank.lean#L39), [`rank_two_extra`](Flow21123/JointRank.lean#L62)

### 6.9

Congruent pairs have the length bounds. First-quotient injectivity upgrades congruences. The argument that lifts the first coordinate provides surjectivity even on an infinite bounded-exponent pre-Lie ring.

[`Pairs.bounds`](Flow21123/Pairs.lean#L78), [`Defined.improve`](Flow21123/Isometry.lean#L57), [`orbit_bijective`](Flow21123/Isometry.lean#L100), [`LogInput.power`](Flow21123/Logarithm.lean#L83), [`LogInput.delta_word`](Flow21123/BracePairs.lean#L64), [`LogInput.paired_bounds`](Flow21123/BracePairs.lean#L96), [`translation_bijective`](Flow21123/LogIsometry.lean#L156)

### 7.2 to 7.4

The order for `p=7, m=3` is `7^53`. The family is killed by `p^5`. No minimality of either size is asserted.

[`Obstruction.order_formula`](Flow21123/Card.lean#L102), [`Obstruction.order_seven`](Flow21123/Card.lean#L107), [`obstruction`](Flow21123/Main.lean#L124)

### 7.5

The affine graph condition is compared with the sums on every input. The counterexample rules out every additive map into endomorphisms even with bijective first coordinate.

[`log_graph_iff`](Flow21123/LogSeries.lean#L36), [`inverse_threshold`](Flow21123/Inverse.lean#L118), [`inverse_permutation`](Flow21123/Permutation.lean#L124), [`Obstruction.log_param`](Flow21123/Permutation.lean#L76)

### E and 8.2

The units of the factorials remain fixed when the counts vary. The nonzero defect in the action test is independent of how the orbit was obtained, provided a right inverse exists.

[`classification`](Flow21123/Main.lean#L202), [`prime_rigidity`](Flow21123/Rigidity.lean#L230), [`single_test`](Flow21123/Main.lean#L219), [`index_rule`](Flow21123/Main.lean#L235), [`Test.index_defect`](Flow21123/Index.lean#L139)

### 9.1

The first statement has no additional bijectivity hypothesis. The general counterexample has order `p²` for every prime.

[`orbit_pseudo`](Flow21123/Isometry.lean#L106), [`pseudobraces`](Flow21123/Main.lean#L153), [`Pseudo.example_of_order_sq`](Flow21123/Pseudobrace.lean#L130)

### 10.2 and 10.3

These cover powers, orders, socle, layers, quotient compatibility and the set-theoretic solution. General ideal descent requires the quotient bounds.

[`Conclusions`](Flow21123/Main.lean#L38), [`nilpotency`](Flow21123/Main.lean#L77), [`descent`](Flow21123/Quotients.lean#L138), [`standard_bounds`](Flow21123/Quotients.lean#L84), [`IsBrace.yang_baxter`](Flow21123/YangBaxter.lean#L141)

### 11.1

The scalar, pullback and the two cutoffs are separate. The tests include the extra torsion condition and every family of individual roots.

[`Samples.root_exists`](Flow21123/Weights.lean#L10), [`Samples.teich`](Flow21123/Readings.lean#L10), [`Samples.project`](Flow21123/Projection.lean#L233), [`BraceSetup.factor_average`](Flow21123/Factors.lean#L93), [`BraceSetup.pulled_average`](Flow21123/Pulls.lean#L55), [`BraceSetup.raw_pulls`](Flow21123/Weights.lean#L29), [`BraceSetup.scaled_recovery_iff`](Flow21123/Factors.lean#L66), [`factor_difference`](Flow21123/Readings.lean#L86), [`factor_index`](Flow21123/FactorIndex.lean#L60)

### 11.2

An arbitrary additive presentation of the quotient is permitted. Surjectivity, kernel, order, exponent and product are included. The explicit example at `k=2` also quantifies over all weights satisfying the root condition.

[`NormalizedFactor`](Flow21123/FactorRigidity.lean#L14), [`NormalizedFactor.bounds`](Flow21123/FactorRigidity.lean#L21), [`test_as_factor`](Flow21123/FactorRigidity.lean#L49), [`normalized_index`](Flow21123/QuotientTest.lean#L52), [`factor_rigidity`](Flow21123/FactorRigidity.lean#L74)

### Extra condition in Section 11

In addition to the additive exponent, impose vanishing of the left series at length `k(p−1)`. The universal test still forces the factorial counts. The mixed index defect is realized at `k=3`.

[`PowerFactor`](Flow21123/PowerFactor.lean#L33), [`Test.left_series`](Flow21123/PowerFactor.lean#L24), [`power_presentation`](Flow21123/PowerFactor.lean#L46), [`power_rigidity`](Flow21123/PowerFactor.lean#L73), [`power_index`](Flow21123/PowerFactor.lean#L64)

### End of Section 11

For both choices of `c` and the fixed value `k=2p`, the ring of Proposition 2.3(c) is a normalized factor. The iterate on the zero subgroup `p^k A` is legal. That observation gives no such guarantee in degree `2p`.

[`Mixed.presentation`](Flow21123/MixedFactor.lean#L67), [`Mixed.factor_failure`](Flow21123/MixedFactor.lean#L103)

### 12.1

The lift must respect products and the range hypothesis. Finite precision suffices. No convergence in a torsion-free completion is used.

[`Defined.lifted_lie`](Flow21123/Lift.lean#L33), [`Defined.lift_twice`](Flow21123/Lift.lean#L122), [`Defined.lift_free`](Flow21123/Lift.lean#L129), [`Obstruction.no_lift`](Flow21123/Terms.lean#L54)

## What remains outside these claims

1. For odd primes the largest rank through which this correspondence holds uniformly with `m=r+1` lies between `⌊(p−1)/3⌋` and `⌊(p−3)/2⌋`. The bounds agree at 3, 5 and 7. The first undecided rank is `p=11, r=4` for unrestricted order. The order bound covers all groups at that rank of order at most `11^6`. The result on the existence of all terms at that rank, even with both bijections, does not imply closure under composition. The large-rank example from Section 7 cannot supply a missing example at a specified small rank.
2. The factorial correspondence in A concerns Property 3. The alternative hypotheses of the factor-brace question are treated independently. These statements do not settle a general classification of objects of a given rank or prescribe an author's intended correction. Skew braces with nonabelian additive group lie outside these hypotheses.
3. The arithmetic checks sample examples. Their conclusions are not premises of the formal proofs. Claims about the wording of a source, the state of publication or priority lie outside the Lean development.

## What the release run verified

The [transcript](verification.txt) records a build from source with a precompiled dependency cache, the statements, the kernel replay and the independent tests.

* Lean 4.24.0 imported all **62** project modules, including the root. The verifier required **86** declarations by name, compared their three indexes and checked reachability of every project module. All 144 distinct Lean declaration references in the paper resolve in the statement index.
* `Replay.lean` constructs a fresh environment from the external imports. It passes the project declarations through Lean's kernel replay, checks that the expected declarations are present, and collects transitive axioms for all the logical project declarations. The release count is **2,801 declarations**. This includes definitions and auxiliary declarations, and is not a count of distinct mathematical theorems.
* The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. New project axioms are rejected. A source scan additionally rejects proof placeholders and specified evaluation shortcuts.
* Six compiler implementations for recursive definitions are omitted from the logical count under an explicit allowlist. The mathematical definitions themselves are required. Two generated auxiliary theorem names already present in external modules were compared for identical statements and universe parameters. The exact names appear in the transcript.
* The trust boundary includes the Lean kernel and imported external modules. The script does not reprove Mathlib from source or mechanically translate English into Lean. The correspondence of the formal statements with the text requires the mathematical reading above.
