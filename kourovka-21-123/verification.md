# 13. The formal verification and references

[Contents](README.md#contents) · [Paper (PDF)](flows.pdf) · [Lean](../lean/kourovka-21-123/)

The project [`Flow21123`](../lean/kourovka-21-123/Flow21123.lean) uses Lean 4.24.0 and Mathlib v4.24.0. The file [`Statements.lean`](../lean/kourovka-21-123/Statements.lean) lists the statements from the imported modules. They are proved without `sorry` and depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The list below gives a selection.

* **Theorem A.** [`answer`](../lean/kourovka-21-123/Flow21123/Main.lean#L91)

* **Theorem B.** [`group_of_flows`](../lean/kourovka-21-123/Flow21123/Main.lean#L61), [`obstruction`](../lean/kourovka-21-123/Flow21123/Main.lean#L124), [`undefined`](../lean/kourovka-21-123/Flow21123/Main.lean#L140), [`threshold`](../lean/kourovka-21-123/Flow21123/Main.lean#L176)

* **Theorem C.** [`flowEquiv`](../lean/kourovka-21-123/Flow21123/Main.lean#L250), [`flowEquiv_spec`](../lean/kourovka-21-123/Flow21123/Main.lean#L256), [`flow_hom`](../lean/kourovka-21-123/Flow21123/Main.lean#L285)

* **Theorem D, Proposition 6.8.** [`rank_size`](../lean/kourovka-21-123/Flow21123/JointRank.lean#L39), [`rank_two_extra`](../lean/kourovka-21-123/Flow21123/JointRank.lean#L62), [`rank_domain`](../lean/kourovka-21-123/Flow21123/RankDomain.lean#L93)

* **Theorem 6.9.** [`orbit_bijective`](../lean/kourovka-21-123/Flow21123/Isometry.lean#L100), [`translation_bijective`](../lean/kourovka-21-123/Flow21123/LogIsometry.lean#L156)

* **Theorem 7.5.** [`inverse_threshold`](../lean/kourovka-21-123/Flow21123/Inverse.lean#L118), [`inverse_permutation`](../lean/kourovka-21-123/Flow21123/Permutation.lean#L124), [`log_graph_iff`](../lean/kourovka-21-123/Flow21123/LogSeries.lean#L36), [`log_series`](../lean/kourovka-21-123/Flow21123/LogSeries.lean#L15)

* **Theorem E, Theorem 8.2.** [`classification`](../lean/kourovka-21-123/Flow21123/Main.lean#L202), [`index_rule`](../lean/kourovka-21-123/Flow21123/Main.lean#L235), [`single_test`](../lean/kourovka-21-123/Flow21123/Main.lean#L219), [`prime_rigidity`](../lean/kourovka-21-123/Flow21123/Rigidity.lean#L230)

* **Theorem 9.1.** [`pseudobraces`](../lean/kourovka-21-123/Flow21123/Main.lean#L153), [`orbit_pseudo`](../lean/kourovka-21-123/Flow21123/Isometry.lean#L106)

* **Proposition 2.3(c).** [`consecutive_failure`](../lean/kourovka-21-123/Flow21123/Main.lean#L112)

* **Propositions 10.2, 10.3.** fields of [`Conclusions`](../lean/kourovka-21-123/Flow21123/Main.lean#L38), [`nilpotency`](../lean/kourovka-21-123/Flow21123/Main.lean#L77), [`descent`](../lean/kourovka-21-123/Flow21123/Quotients.lean#L138), [`standard_bounds`](../lean/kourovka-21-123/Flow21123/Quotients.lean#L84)

* **Proposition 4.2.** [`purity`](../lean/kourovka-21-123/Flow21123/Lyndon.lean#L537)

* **Theorem 11.1.** [`Samples.project`](../lean/kourovka-21-123/Flow21123/Projection.lean#L233), [`BraceSetup.factor_average`](../lean/kourovka-21-123/Flow21123/Factors.lean#L93), [`factor_index`](../lean/kourovka-21-123/Flow21123/FactorIndex.lean#L60), [`factor_difference`](../lean/kourovka-21-123/Flow21123/Readings.lean#L86)

* **Corollary 11.2.** [`normalized_index`](../lean/kourovka-21-123/Flow21123/QuotientTest.lean#L52), [`factor_rigidity`](../lean/kourovka-21-123/Flow21123/FactorRigidity.lean#L74)

* **Theorem 12.1.** [`Defined.lift_twice`](../lean/kourovka-21-123/Flow21123/Lift.lean#L122), [`Defined.lift_free`](../lean/kourovka-21-123/Flow21123/Lift.lean#L129), [`Obstruction.no_lift`](../lean/kourovka-21-123/Flow21123/Terms.lean#L54)

The definitions which are needed to read these statements are short. A [`Product`](../lean/kourovka-21-123/Flow21123/Basic.lean#L19) is an additive map $a\mapsto L _ a$ with (1.1). The predicate [`Bounds p m L`](../lean/kourovka-21-123/Flow21123/Basic.lean#L60) is
$\mathrm{C}(m),$ and [`Property3`](../lean/kourovka-21-123/Flow21123/Basic.lean#L66) is the case
$m=⌊(p-1)/4⌋.$ [`Allowed`](../lean/kourovka-21-123/Flow21123/Series.lean#L25) is (2.2), for an arbitrary function which prescribes the number of divisions. [`Flexible`](../lean/kourovka-21-123/Flow21123/Series.lean#L31) says that
$W$ and
$V$ are the sums of admissible terms which are chosen separately for each input and each degree. [`law`](../lean/kourovka-21-123/Flow21123/Basic.lean#L120) is (1.2), and [`IsBrace`](../lean/kourovka-21-123/Flow21123/Basic.lean#L112) consists of the group axioms and the brace identity. The statement [`answer`](../lean/kourovka-21-123/Flow21123/Main.lean#L91) contains in addition the maps
$\rho^{-1}$ on
$pA$ ([`Pullback`](../lean/kourovka-21-123/Flow21123/Source.lean#L20)), legal calculations ([`Calc`](../lean/kourovka-21-123/Flow21123/Source.lean#L24), [`Term`](../lean/kourovka-21-123/Flow21123/Source.lean#L52)) and the literal formula (1.5) ([`Literal`](../lean/kourovka-21-123/Flow21123/Source.lean#L71)). In [`threshold`](../lean/kourovka-21-123/Flow21123/Main.lean#L176) and [`classification`](../lean/kourovka-21-123/Flow21123/Main.lean#L202) the quantifier runs over all finite pre-Lie rings in the lowest universe. The constructions in Theorems A–D are universe-polymorphic.

The file [`Lyndon.lean`](../lean/kourovka-21-123/Flow21123/Lyndon.lean) proves the leading-word and spanning statements used for purity. The calculation with primitive elements in Proposition 4.3 is in [`Dynkin.lean`](../lean/kourovka-21-123/Flow21123/Dynkin.lean). In [`Short.lean`](../lean/kourovka-21-123/Flow21123/Short.lean) the integral truncation at degree $p-1$ is evaluated separately. Its product identities require vanishing of ordinary words of length
$p.$ It is never identified with the divided exponential merely from this vanishing.

The project includes a program which replays the logical declarations through the Lean kernel over the imported external modules and lists the axioms used. The transcript separates compiler implementations of recursion and auxiliary statements already present in those imports. The independent numerical checks are written in Python. They test the rings of Section 7 for all admissible $m$ with
$7\le p\le19,$ the associator in Theorem E(b) for
$5\le p\le13,$ and Theorem C for the rings
$p\thinspace M _ 2(\mathbb{Z}/p^N)$ with the matrix product, where
$a\circ b=a+b+ab.$ They also check the logarithmic permutation in Section 7 and both normalizations in Section 11. The proofs do not depend on these tests.

## Code and data availability

The [Lean sources, verification scripts and transcript](https://github.com/natanaelwf/Solving-Open-Problems/tree/3fbd59aad6051d43a9f77dd4e165efbff3a858c2/lean/kourovka-21-123) are available at commit [3fbd59aad605](https://github.com/natanaelwf/Solving-Open-Problems/tree/3fbd59aad6051d43a9f77dd4e165efbff3a858c2/lean/kourovka-21-123). The kernel checks the statements as encoded. The [source register](sources.md) identifies the texts compared and the relevant passages. No empirical data were used.

**Use of AI systems.** OpenAI Codex and Anthropic Claude assisted with proof development, Lean formalization and drafting. The author takes responsibility for the manuscript.

**Conflicts of interest.** The author declares no conflicts of interest.

## References

Agrachev, A. A., and R. V. Gamkrelidze (1981). Chronological algebras and nonstationary vector fields. *Journal of Soviet Mathematics* **17**(1), 1650–1675. [doi:10.1007/BF01084595](https://doi.org/10.1007/BF01084595).

Bourbaki, N. (1972). *Groupes et algèbres de Lie*, Chapitres 2 et 3. Hermann, Paris.

Browder, W., and J. Pakianathan (2000). Cohomology of uniformly powerful p-groups. *Transactions of the American Mathematical Society* **352**, 2659–2688. [doi:10.1090/S0002-9947-99-02470-8](https://doi.org/10.1090/S0002-9947-99-02470-8).

Codex gpt-6-astra, M. Kinyon and J. Urban (2026). [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf). Mathematical edition, version 4, 19 September, §3.36, pp. 50–51.

Fraga, N. W. (2026). Protected p-division and the extended Agrachev–Gamkrelidze construction for finite pre-Lie rings. *Preprints.org*, version 1, 28 August. [doi:10.20944/preprints202608.2109.v1](https://doi.org/10.20944/preprints202608.2109.v1).

Khukhro, E. I., and V. D. Mazurov, eds. (2026). *Unsolved problems in group theory. The Kourovka Notebook*, 21st issue. Sobolev Institute of Mathematics, Novosibirsk. [arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52).

Lazard, M. (1954). Sur les groupes nilpotents et les anneaux de Lie. *Annales scientifiques de l'École Normale Supérieure* (3) **71**, 101–190. [doi:10.24033/asens.1021](https://doi.org/10.24033/asens.1021).

Lothaire, M. (1997). *Combinatorics on words*. Cambridge Mathematical Library. Cambridge University Press.

Reutenauer, C. (1993). *Free Lie algebras*. London Mathematical Society Monographs, New Series 7. Oxford University Press.

Rump, W. (2007). Braces, radical rings, and the quantum Yang–Baxter equation. *Journal of Algebra* **307**, 153–170. [doi:10.1016/j.jalgebra.2006.03.040](https://doi.org/10.1016/j.jalgebra.2006.03.040).

Shalev, A., and A. Smoktunowicz (2024). From braces to pre-Lie rings. *Proceedings of the American Mathematical Society* **152**(4), 1545–1559. [doi:10.1090/proc/16693](https://doi.org/10.1090/proc/16693).

Smoktunowicz, A. (2022). On the passage from finite braces to pre-Lie rings. *Advances in Mathematics* **409**, 108683. [doi:10.1016/j.aim.2022.108683](https://doi.org/10.1016/j.aim.2022.108683).

Smoktunowicz, A. (2025a). An extension of the group of flows method for finite pre-Lie rings. *Journal of Pure and Applied Algebra* **229**(12), 108128. [doi:10.1016/j.jpaa.2025.108128](https://doi.org/10.1016/j.jpaa.2025.108128). Peer-reviewed manuscript, Edinburgh Research Explorer (M). See also Part II of *On some connections between braces and pre-Lie rings outside of the context of Lazard's correspondence*, [arXiv:2410.20440v2](https://arxiv.org/abs/2410.20440v2) (P).

Smoktunowicz, A. (2025b). An interconnection between pre-Lie rings, braces and associative rings. *Journal of Algebra* **683**, 576–603. [doi:10.1016/j.jalgebra.2025.07.002](https://doi.org/10.1016/j.jalgebra.2025.07.002). Peer-reviewed manuscript, Edinburgh Research Explorer.

Trappeniers, S. (2024). A Lazard correspondence for post-Lie rings and skew braces. [arXiv:2406.02475v3](https://arxiv.org/abs/2406.02475v3).

[Previous section](lifting.md) · [Contents](README.md#contents)
