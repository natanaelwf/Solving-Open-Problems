# Dujella 1.14 in Lean

The only proof source is `Dujella114.lean`. It uses Lean 4.24.0 and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. There are no local third-party proof files to fetch. The Lake manifest pins the library dependencies.

## Main statements

Let $S$ be a finite set of nonzero integer polynomials and let $n\ne0$ be an integer polynomial of degree $d$. For distinct $p,q$ in $S$ require $pq+n$ to be a square in $\mathbb Z[X]$. Write (ND) for the standard exclusion of a common polynomial scaling of a tuple of integer constants, as in Definition 1.1 of the paper.

| Theorem in `D114` | Conclusion |
|---|---|
| `problem_1_14` | Under (ND), at most 12 entries for $d=0$ and at most $\binom{2d+2}{d+1}+2^{d+1}(d+1)+3d^2+3d+13$ otherwise |
| `problem_1_14_cubic` | At most 99 entries for $d=3$. The only hypotheses are the degree, nonzero entries and the pairwise square condition. |
| `odd_estimate` | Automatic nondegeneracy in odd degree |
| `high11` | At most eleven entries of degree above $3d$ |
| `high13` | At most thirteen entries of degree above $2d$ when $d\le4$ |
| `theorem_1_2`, `equation_1_3`, `corollary_1_3` | Numerical bounds from the original paper |
| `proposition_7_1` | Equivalence between the unrestricted assertion for any fixed even degree and absolute uniformity for positive integer tuples |
| `estimate`, `cubic` | Conclusions from the first Lean version, now independent of the integer large-element estimate |

The proof uses the differential identities in `D114.Height`, the gap in `D114.Gap` and `D114.sequence_gap`, and the degree counts in `D114.midPaired` and `D114.cubic99`. It makes no assertion about the existence of an absolute bound for integer tuples or the optimality of 99. The integer theorem of Dujella (2002) is absent from the proof.

## Verification

With Elan and Git available, run the following commands from this directory.

```sh
lake build
lake env lean -j1 -s65536 -DwarningAsError=true ReleaseCheck.lean
lake env lean -j1 -s65536 -DwarningAsError=true --run Replay.lean
```

The first build may take time. Optionally prefetch the compiled library modules on a system with the Mathlib cache available, using `lake exe cache get $(cat imports.txt)`. The proof itself can be checked directly after dependencies are installed.

```sh
lake env lean --trust=0 -j2 -s65536 -DwarningAsError=true Dujella114.lean
```

`ReleaseCheck.lean` displays the hypotheses and reports the logical dependencies. `Replay.lean` rechecks the local declarations starting with the imported library alone. It rejects a local axiom, an unsafe theorem or an unexpected axiom. Both passes use the Lean kernel. The file `CONTENTS.sha256` records the distributed project files.

## Mathematical sources

See [the paper](../../dujella-problem-1.14/) and [the second proof](../../dujella-problem-1.14/improved-bounds.md) for the two approaches. The conjugate-product identity is related to Lemma 3 of A. Dujella, *On the size of Diophantine m-tuples* (2002). The differential height estimate and degree gap give the bounds here directly over polynomial rings.
