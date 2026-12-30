# Lean proofs

Each row links a paper to its Lean source. The nine projects have separate Lake manifests because they use different versions of Lean and Mathlib. The [statement index](targets.json) lists the declarations checked by the [verification script](verify.py).

| Paper | Result and main declarations | Project | Lean |
|---|---|---|---|
| [Dujella 1.2](../dujella-problem-1.2/) | [`Dujella.problem_1_2`](std/Dujella.lean), two extensions at $k=19$ | [std](std/) | 4.24.0 |
| [Dujella 1.7](../dujella-problem-1.7/) | [`Dujella.problem_1_7c_sharp`](dujella-1-7/Dujella/Sharp.lean), main term and error. [Part (d)](dujella-1-7/Dujella/Results.lean) uses Jamal Agbanwa's first Lean proof | [dujella-1-7](dujella-1-7/) | 4.19.0 |
| [Dujella 1.12 and 1.13](../dujella-problems-1.12-1.13/) | [`Dujella.bound_in_integers`](bounds/Dujella113.lean) and [`Dujella.quadratic_bound`](bounds/Dujella112.lean), including the strict bound $2^{53}$ | [bounds](bounds/) | 4.34.1 |
| [Dujella 1.14](../dujella-problem-1.14/) | [`D114.problem_1_14` and `D114.problem_1_14_cubic`](dujella-1-14/Dujella114.lean), uniformity under (ND) and at most 99 elements in the cubic case | [dujella-1-14](dujella-1-14/) | 4.24.0 |
| [Dujella 3.9](../dujella-problem-3.9/) | [`D39.exact39`](dujella-3-9/Dujella39.lean), torsion and rank exactly eight over $\mathbb{Q}(i)$ | [dujella-3-9](dujella-3-9/) | 4.24.0 |
| [Dujella 3.10](../dujella-problem-3.10/) | [`Dujella310.Direct.dujella_3_10`](dujella-3-10/Dujella310Direct.lean) and [`Dujella310.dujella_3_10`](dujella-3-10/alternative/Dujella310.lean), two proofs of existence in rank at least eleven | [dujella-3-10](dujella-3-10/) | 4.37.1 |
| [Dujella 3.12](../dujella-problem-3.12/) | [`Sext.problem_3_12` and `Sext.infinite_pairs`](std/Dujella312.lean), square denominators and exact common triple | [std](std/) | 4.24.0 |
| [Dujella 4.3](../dujella-problem-4.3/) | [`Pell.problem_4_3`](std/Pell.lean), pairs with arbitrarily large common maximum | [std](std/) | 4.24.0 |
| [Dujella 4.4](../dujella-problem-4.4/) | [`Dujella.problem_4_4`](bounds/Enunciado44.lean), uniqueness of the smaller extension | [bounds](bounds/) | 4.34.1 |
| [Dujella 5.7, 5.8 and 5.9](../dujella-problems-5.7-5.9/) | [`Dujella.problem_5_7`](std/Dujella.lean) at 1579 and [`Dujella.audit_5_9`](std/Dujella58e59.lean) for pairwise disjoint quintuples | [std](std/) | 4.24.0 |
| [Fermat 82](../fermat-82/) | [`F82.fermat82`, `F82.primitive_positive` and `F82.rational82`](fermat-82/Fermat82.lean), integer and rational classifications | [fermat-82](fermat-82/) | 4.34.1 |
| [Boyer 4b](../boyer-enigma-4b/) | [`Boyer.enigma_4b`](std/Boyer.lean), 36 distinct positive cubes and fourteen equal sums | [std](std/) | 4.24.0 |
| [HLTV 8.1](../hltv-conjecture-8.1/) | [`HLTV.direct_disproof`](hltv/Refutacao.lean), [`HLTV.thresholds`](hltv/Limiares.lean) and [`HLTV.reduced64`](hltv/Manuscrito.lean) | [hltv](hltv/) | 4.34.1 |
| [Kourovka 21.123](../kourovka-21-123/) | [`Flow.answer`](kourovka-21-123/Flow21123/Main.lean#L91), [`Flow.classification`](kourovka-21-123/Flow21123/Main.lean#L202) and [`Flow.inverse_threshold`](kourovka-21-123/Flow21123/Inverse.lean#L118), groups of flows and left braces | [kourovka-21-123](kourovka-21-123/) | 4.24.0 |

## Verification

From this directory with Python 3.11 or later, Git and [Elan](https://github.com/leanprover/elan), choose a project by its directory name. For example,

```sh
python3 verify.py std
python3 verify.py dujella-1-14 --cache
python3 verify.py dujella-3-10 --cache
```

The optional `--cache` requests compiled Mathlib modules for the pinned revision. Lake can build from source when a cache is unavailable. The `std` project uses only the Lean distribution. No GitHub Actions run is required.

```sh
python3 verify.py all --prepare-only
python3 verify.py all
```

The first command checks the project manifests and restores the external sources for `dujella-1-7` and `bounds`. The second also builds the projects in sequence and runs their checks. For a single project, `--prepare-only` also works with its directory name. The two source installers accept local checkouts as described in their respective READMEs.

Each `ReleaseCheck.lean` prints the types and logical dependencies of the selected results. The script checks the reports against `propext`, `Classical.choice` and `Quot.sound`. For manual inspection, after preparing the project, run the following commands in its directory.

```sh
lake build
lake env lean -j1 -s65536 ReleaseCheck.lean
```

The project pages describe additional kernel checks and individual proofs. The full calculation in dimension 64 and the shared height estimates are the largest builds. For the 14-dimensional counterexample alone, `lake build Refutacao` suffices in `hltv`.

## Sources

The papers are by Natanael Wildner Fraga. The formalizations use Lean, its standard library and, where indicated, Mathlib. The following attributions distinguish the mathematical results of the papers from other authors' work incorporated in the proofs.

* [Counting quadruples](dujella-1-7/) uses Jamal Agbanwa's Lean proof for the nonsquare finiteness theorem. The square-parameter asymptotic and its error term have a separate proof.
* [Uniform bounds and uniqueness](bounds/SOURCES.md) use the relative spectral estimates from JSP-000300-Lean and the OpenAI mathematics library. The uniqueness proof also uses simultaneous approximation from Zrinka Franušić and Tomislav Pejković.
* [Rank at least eleven](dujella-3-10/) uses the family of Andrej Dujella and Gökhan Soydan. The second certificate uses ECCompute by Bhavik Mehta and collaborators.

Third-party source files retain their own notices and licenses. The project manifests record the Lean and library versions, and `CONTENTS.sha256` lists the distributed files in each project.
