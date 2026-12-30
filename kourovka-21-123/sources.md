# Sources and scope of the comparison

[Paper](README.md) · [References](verification.md#references) · [Lean proofs](../lean/kourovka-21-123/)

The review used the following versions on 30 December 2026. Page numbers count PDF pages from 1, including repository cover sheets. The [SHA-256 checksums](sources.sha256) identify the copies used. The accompanying files contain no copies of those works.

## The question and the two texts of the construction

The [Kourovka Notebook, arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52), dated 14 December 2026, p. 204, attributes Problem 21.123 to A. Smoktunowicz. It asks whether the extension suggested in Definition 66 produces groups from pre-Lie rings. It cites *Journal of Pure and Applied Algebra* 229 (12) (2025), 108128. Its mention of braces and the Yang–Baxter equation is consequential. The question does not ask for the maximal rank of a correspondence, or for a universal optimal bound on a length parameter.

* **P** is Part II of [arXiv:2410.20440v2](https://arxiv.org/abs/2410.20440v2), 29 March 2025. The two parts are numbered consecutively.
* **M** is the [Edinburgh Research Explorer manuscript](https://www.pure.ed.ac.uk/ws/portalfiles/portal/586346195/AS_submitted_manuscript.pdf). The cover identifies it as the peer-reviewed version of *An extension of the group of flows method for finite pre-Lie rings* and gives [DOI 10.1016/j.jpaa.2025.108128](https://doi.org/10.1016/j.jpaa.2025.108128). The journal's typeset version of record was unavailable for comparison. Neither the DOI nor the numbering in the Notebook establishes that the journal text is identical to P or M.

### Property 3 and the choice of a preimage

**P** Def. 59, p. 33. **M** Def. 18, p. 12.

Sections 1–2. We also compare the equivalent conditions 1′ and 1″, and the convention on iterated pullbacks in M, pp. 7–8.

### Division count and position

**P** Def. 60, pp. 33–34. **M** Def. 19, p. 13.

The definition of $s_j$ by $j!$ and the subsequent branch conditions must be read separately. Section 8 tests the division counts with fixed factorial units.

### Commuting a multiplication and a pullback

**P** Rem. 63, p. 34. **M** Rem. 22, p. 13.

Section 2 counts the actual divisions. The example about the displayed exponent in P is specific to P.

### Recursion on the formal unit, summation variables and units

**P** Def. 64 and preceding lines, p. 35. **M** Def. 23 and Rem. 24, p. 14.

Section 2 specifies the binding of indices, the cut and the initial multiplication.

### Orbit and operation

**P** Thm. 65, p. 35, Def. 66, p. 36. **M** Thm. 25, p. 14, Def. 26, p. 16.

Theorems A and E. Bijectivity of the orbit by itself does not prove associativity.

### Pseudobraces

**M** Def. 7 and Question 3, p. 8.

Section 9 uses the displayed positive sign in the action formula.

### Group on a factor, recovery on a further factor

**M** Question 1 and Thm. 2, p. 4, Thms. 35–36, pp. 20–21.

Section 11 distinguishes $C/C[p^{2k}]$ from $C/C[p^{4k}]$. The hypothesis $p^{k(p-1)}C=0$ is retained.

## Definition numbers

The number 66 belongs to P and to the citation in the Notebook. The number 26 belongs to M. These labels concern documents, not the mathematical intent of their author. In particular, the counterexample to unrestricted iteration does not apply to a choice that already admits the specified iterates.

## The product on factors

The paragraph immediately before Theorem 5 of M, p. 7, refers to Theorem 16 of its reference [36] and adds a scalar. This reference is A. Smoktunowicz, *An interconnection between pre-Lie rings, braces and associative rings*, *Journal of Algebra* 683 (2025), 576–603, [DOI 10.1016/j.jalgebra.2025.07.002](https://doi.org/10.1016/j.jalgebra.2025.07.002). In the [Edinburgh peer-reviewed manuscript](https://www.pure.ed.ac.uk/ws/portalfiles/portal/526100201/ASmoktunowicz_R2.pdf), Theorem 16, p. 17, the operation $⊙$ takes an individual preimage under multiplication by $p^k$ before forming the weighted sum. The corresponding formula also appears in [arXiv:2410.05924v2](https://arxiv.org/abs/2410.05924v2), Theorem 16, p. 16.

In the displays of M, Theorems 5 and 36, the scalar is present and the pullback is not displayed. Theorem 11.1 evaluates both readings and also computes the result of omitting the scalar after the pullbacks. It verifies the ideal and torsion inclusions in Theorem 5 for the braces used here. Corollary 11.2 supplies normalized quotient examples for both cutoffs. The extra left nilpotency condition considered in Section 11 is a strengthening. It is separate from the additive exponent condition displayed in M, Theorems 2, 35 and 36. No assertion about which expression the publisher printed or the author intended is needed.

## Related work and search coverage

* The order bound $k\lt p$ for the finite correspondence was checked against S. Trappeniers, [arXiv:2406.02475v3](https://arxiv.org/abs/2406.02475v3), Theorem 1.1, p. 3. For the comparison with groups, the attribution to Weigel and the restriction $p\ge5$ follow the formulation quoted by W. Browder and J. Pakianathan, [arXiv:math/9901144v1](https://arxiv.org/abs/math/9901144v1), Theorem 3.8, p. 25. These comparisons are historical. The project proves the needed polynomial and commutator identities.
* Codex gpt-6-astra, M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), mathematical edition, version 4, 19 September 2026, 92 pages, and the [explanatory companion](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/kourovka-mathematics-explanations.pdf) prepared by Codex, 7 December 2026, 254 pages. The extracted text of all 346 pages was searched for the problem number, variants of “pre-Lie”, “pseudobrace”, “group of flows”, “Gamkrelidze” and “Smoktunowicz”. The relevant comparison is §3.36, pp. 50–51, and the corresponding account on pp. 204–209. They treat 20.92(a), extracting a linear coefficient by a base-two average on a vector space over $\mathbb{F}_p$ for primes sufficiently large relative to the dimension. No entry for 21.123 was identified. The comparison concerns the relevant passages only.
* Bibliographic checks used the DOI records, Crossref title and topic queries, the Edinburgh records and arXiv metadata. The author's earlier [preprint](https://doi.org/10.20944/preprints202608.2109.v1) is version 1, posted 28 August 2026. It is acknowledged in the paper and no proof is imported from it.

Selected arXiv metadata searches are recorded below. Counts are the totals returned at the time of the queries, before relevance filtering. A zero count for a number is particularly weak evidence because the indexed fields need not contain the number.

| Query | Records |
| --- | ---: |
| `au:Smoktunowicz` | 53 |
| `abs:braces AND abs:"pre-Lie"` | 24 |
| `all:"group of flows" AND all:brace*` | 4 |
| `all:"21.123"` | 0 |
| `all:"Kourovka" AND submittedDate:"202601010000 TO 202612302359"` | 68 |

No additional independent solution of the full question was identified in these searches. The dated Notebook entry, retrieval results and absence of a matching title cannot establish that no other solution exists. The proofs in this project are independent of the outcome of the search.
