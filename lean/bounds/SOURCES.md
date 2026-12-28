# Sources for the proofs of 1.12, 1.13 and 4.4

## Contributions and dependencies

For [Problems 1.12 and 1.13](../../dujella-problems-1.12-1.13/) the determinant argument of the paper is used with a maximum over the archimedean embeddings. The new estimate for large gaps uses a partition of embeddings, double-root interpolation and a degree-twelve cover. The last construction adapts the one used here for 4.4. The counting argument and the comparison with the original constant are in [`Contagem113`](Contagem113.lean) and [`Constantes113`](Constantes113.lean). This proof uses neither the conclusion of 4.4 nor its finite enumeration.

For [Problem 4.4](../../dujella-problem-4.4/) the argument starts with nine square conditions. [`Dujella44`](Dujella44.lean) deduces the tenth and regularity of the four smaller entries. The height argument, the index comparison and [the table of admissible pairs](Tabela44/) rule out two different smaller extensions. Nonexistence of positive integral Diophantine quintuples follows here as a corollary. For the earlier theorem see Bo He, Alain Togbé and Volker Ziegler, [*There is no Diophantine quintuple*](https://arxiv.org/abs/1610.04020), Transactions of the American Mathematical Society 371 (2019), 6665–6709.

The cover in both applications was inspired by Sections 6 and 7 of Bo He, [*The regularity of Diophantine quadruples via arithmetic tensor geometry*](https://arxiv.org/abs/2612.31374v1). The required spectral comparison is obtained in [`Universal44`](Universal44.lean) and [`Aplicacao113`](Aplicacao113.lean) by applying `uniform_of_primes` to `split12_result` and `inert12_result`. The application lemmas, choices of parameters, bounds on the local data and numerical conclusions belong to the present proofs.

## Imported Lean developments

| Source | Modules in the proof of 1.12 and 1.13 | Modules in the proof of 4.4 |
|---|---:|---:|
| Local applications, including 17 shared modules | 59 | 39 |
| Franušić and Pejković, D1Bound5 | 0 | 55 |
| JSP-000300-Lean, `JSP300` | 58 | 58 |
| JSP-000300-Lean, `relative` | 86 | 86 |
| OpenAI mathematics library, `vendor/OAI` | 736 | 736 |
| Total excluding Mathlib | [939](modulos113.txt) | [974](modulos44.txt) |

The files in `JSP300`, `relative` and `vendor/OAI` are the corresponding unmodified sources from [dawncx0825/JSP-000300-Lean](https://github.com/dawncx0825/JSP-000300-Lean/tree/d1344db5b7ea267daa381975388b9969ba17aa5e). The 736 OpenAI modules are from [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). See the [dependency record](logs/upstream-deps.tsv), [JSP license](LICENSE-JSP300) and [OpenAI license](vendor/LICENSE). The [original JSP attribution](ATTRIBUTION-JSP300.md) is reproduced verbatim. References there to “this project” and to its finite computation refer to JSP-000300-Lean. The finite computation here is specific to Problem 4.4.

The simultaneous approximation lemmas are due to Zrinka Franušić and Tomislav Pejković, *A uniform bound of five for Diophantine tuples in imaginary quadratic integer rings*. [`get_d1.py`](get_d1.py) retrieves the necessary files from [their repository](https://github.com/tomislav-math/d1-bound5-lean/tree/78984fd7d4bb3f4735896e7bfdeb548e3bba9fc9/D1Bound5) at revision `78984fd7d4bb3f4735896e7bfdeb548e3bba9fc9`. A source header is added to each file. In `BennettIntegralRowSelection.lean` and `BennettRootTransfer.lean` the final specializations to quadratic integer rings are omitted and imports adjusted. In `HalfBinomialConvolutionAbs.lean` one final blank line is removed. The integer application is `D44.intApprox`. These files are obtained locally from the authors' sources.

The toolchain is Lean 4.34.1 with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). See the [manifest](lake-manifest.json) and [Mathlib license](LICENSE-Mathlib).
