# AI-Assisted Research

_Natanael Wildner Fraga_

Solutions, significant advances, and research methods developed with the assistance of large language models.

This repository documents work on open problems across mathematics and other fields. Each directory is a self-contained record of one problem and may present a complete solution, a substantial partial result, or a method used to obtain progress.

## Research results and preprints

The [Lean index](lean/) pairs each paper with its formal statements, proof files and verification commands. The papers include the mathematical arguments for the revised bounds and examples.

| Problem | Field | Result | First public version | Third-party review |
|---|---|---|---|---|
| [Dujella's Problem 1.2](dujella-problem-1.2/) | Mathematics, rational Diophantine tuples | Complete affirmative solution for the specialization $k=19$ | 27 August 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2093704328296984904), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=1)) |
| [Dujella's Problem 3.9](dujella-problem-3.9/) | Mathematics, rational Diophantine triples, elliptic curves | Complete affirmative solution with torsion $ℤ/4ℤ\timesℤ/4ℤ$ and rank exactly $8$ over $ℚ(i)$ | 29 August 2026 | Yes ([Dujella's list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=7)) |
| [Dujella's Problems 5.7, 5.8, and 5.9](dujella-problems-5.7-5.9/) | Mathematics, rational Diophantine tuples | Complete affirmative solution: infinitely many pairwise disjoint rational $D(q)$ quintuples for every $q\inℚ$, including an explicit positive $D(1579)$ quintuple | 2 September 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2095235839257153658), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=12)) |
| [Dujella's Problem 4.3](dujella-problem-4.3/) | Mathematics, Diophantine tuples | Complete affirmative solution: an explicit infinite family of pairs of Diophantine quadruples with a common largest element | 12 September 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2098885855716729078), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=9)) |
| [Dujella's Problems 1.12 and 1.13](dujella-problems-1.12-1.13/) | Mathematics, Diophantine tuples, algebraic number theory | Complete affirmative solution: explicit degree-uniform bounds for $D(1)$ tuples in rings of integers, with a [bound below $2^{53}$](dujella-problems-1.12-1.13/stronger-bound.md) in degree two | 16 September 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2100245891391099227), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=4)) |
| [Dujella's Problem 4.4](dujella-problem-4.4/) | Mathematics, Diophantine tuples | Complete negative solution: a fixed Diophantine triple has at most one positive extension smaller than all three elements | 2 October 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2106255216274247772), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=9)) |
| [Dujella's Problem 1.14](dujella-problem-1.14/) | Mathematics, polynomial Diophantine tuples | Complete affirmative solution under the standard polynomial convention: an explicit degree-only bound, including a [bound of 99](dujella-problem-1.14/improved-bounds.md) for cubic $n$ | 13 October 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2110118329998610513), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=4)) |
| [Dujella's Problem 1.7](dujella-problem-1.7/) | Mathematics, Diophantine quadruples, asymptotic counting | Asymptotic formula with error term for every nonzero square parameter in (c). Counting bounds for (d) and a separate proof of eventual constancy using Agbanwa’s finiteness theorem | 14 October 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2110613940908474794), [problem list](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf#page=3)) |
| [Generalised Fermat equation: coefficient 82](fermat-82/) | Mathematics, Diophantine equations, elliptic curves | Complete determination: the only primitive positive solutions are (1, 3, 1) and (3, 1, 1) | 15 October 2026 | Yes ([Grechuk's MathOverflow update](https://mathoverflow.net/questions/453864/what-is-the-taxicab-number-for-rational-fourth-powers), [paper](https://hexagonmath.org/2610.00265v1)) |
| [Boyer's Enigma 4b](boyer-enigma-4b/) | Mathematics, magic squares, Diophantine equations, elliptic curves | Complete affirmative solution: an explicit 6 × 6 magic square whose 36 entries are cubes of distinct positive integers | 19 October 2026 | Yes ([Christian Boyer's page](https://www.multimagie.com/English/SquaresOfCubes.htm)) |
| [Dujella's Problem 3.10](dujella-problem-3.10/) | Mathematics, rational Diophantine quadruples, elliptic curves | [Explicit quadruple](dujella-problem-3.10/unconditional-example.md) inducing a curve of rank at least 11 over $\mathbb Q$. The infinitude result for a fixed curve is conditional | 30 October 2026 | Conditional construction acknowledged ([Dujella's post](https://x.com/dujella1/status/2116432490143555594)) |
| [HLTV Conjecture 8.1](hltv-conjecture-8.1/) | Mathematics, Ehrhart theory, generalized parking-function polytopes | Counterexamples in dimensions 14, 19 and 64, with exact sign thresholds in a [one-parameter family](hltv-conjecture-8.1/recurrence.md) | 25 November 2026 | Not Yet |
| [Dujella's Problem 3.12](dujella-problem-3.12/) | Mathematics, rational Diophantine sextuples, elliptic curves | Complete affirmative solution: infinitely many rational Diophantine sextuples with square denominators and pairwise intersection equal to one fixed triple | 8 December 2026 | Yes ([Dujella's post](https://x.com/dujella1/status/2130487667876139075)) |

*Here, "third-party review" means that someone other than the author has examined the work and publicly acknowledged the result. The dates and acknowledgments refer to the first public versions. They do not imply formal peer review or a separate review of subsequent refinements.*

## My experience using LLMs

As LLMs become more capable, we need to keep probing the most effective ways to harness that intelligence. Before OpenAI's `o1` ushered in the current reasoning model paradigm, prompt engineering techniques made a major difference in the final result. I have observed that in some specific domains, such as mathematics, prompt engineering has become less decisive. It is as if the LLM already knows how to chart a sound path toward a solution without requiring a detailed guiding prompt.[^prompt-engineering]

However, the organizational discipline of LLMs remains weak. A single LLM working continuously on the same problem can easily make mistakes, become hyperfocused and lose sight of the whole, and, most importantly, fail to maintain a compact representation of the progress already made.

In 2024, before the current reasoning model paradigm took hold, I wrote a paper on [reasoning degradation](https://www.preprints.org/manuscript/202408.1527) as the size of an LLM's context window increases. Although the situation has improved considerably, current LLMs still suffer from the same problem, and I believe it will remain relevant until continual learning is fully solved, something for which there is still no concrete path.

From what I have seen in work by others, this issue is widely underestimated. I see many AI systems deploying large numbers of agents to work together without a solid method for managing their context windows. Complex problems quickly explode in size, which degrades output quality and makes the system more expensive.

One of my main approaches to using multiple agents in parallel is to keep each agent's context window lean and efficient. I pay close attention to how much information each agent receives and maintain different types of memory. The most important memory in the system, which I usually call the "consolidated dossier," is a global record of the project's main discoveries and outputs, once audited and validated, together with lessons learned from unsuccessful paths and attempts. This is one way to compensate for LLMs' lack of continual learning, and it is essential for very long projects.

Keeping one agent responsible for the project's holistic view is also highly valuable. LLMs quickly focus on narrow objectives and can lose sound judgment about which paths to pursue and where the research is heading overall. Part of the system needs to reason about the project's progress at a high level while specialized agents work at a low level.

Taken together, these practices already make it possible to build robust systems that tackle difficult problems and create meaningful projects. I have been exploring this gradually.

I am sharing all of this because some of the results documented in this repository may have been made possible by the techniques described above. Over time, I will share more details here about the experiments and methods that are producing the best results.

[^prompt-engineering]: Prompt engineering still makes a major difference in many domains. I will soon publish results from using LLMs for prose, song lyrics, and other applications, showing that prompt engineering remains a decisive factor in output quality.
