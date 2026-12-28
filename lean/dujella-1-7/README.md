# Counting Diophantine tuples

The statements use unordered sets of positive integers. The [article](../../dujella-problem-1.7/) gives the asymptotic for square parameters, the local density and the counting bounds for nonsquare parameters.

## Proofs and attribution

* **Parts (a) and (b).** The triple estimates are due to J. Badesa (2025). The proof of (a) is independent of the three files listed below. Part (b) uses `Dn.Square` and `Dn.nonsquare_ne_zero`.
* **Part (c).** [`Dujella.problem_1_7c_sharp`](Dujella/Sharp.lean) gives Natanael Wildner Fraga's leading constant and $O_k(N^{1/3})$ error. The [finite congruence sum](Dujella/Delta.lean) is multiplicative and lies between $1/k$ and $1$ by [the local calculations](Dujella/LocalFactors.lean). This argument uses Jamal Agbanwa's quadruple structure, its basic properties and `Dn.finite_window` for a fixed cutoff. It is independent of his finiteness theorem for nonsquare parameters.
* **Part (d).** The proof of global finiteness is Jamal Agbanwa's first Lean proof, from *Finiteness of D(n)-quadruples for nonsquare n*, Hexagon 2612.09508v1. The three files `FirstProof.lean`, `ProofAudit.lean` and `CheckFirst.lean` come unchanged from [JAgbanwa/DujellaProject](https://github.com/JAgbanwa/DujellaProject/tree/79719911113ab26e43ba06aa70db5c001bdc607c). His `CheckFirst.lean` states `Dujella.problem_1_7d` for increasing quadruples. In [`Results.lean`](Dujella/Results.lean), `Dujella.problem_1_7d_sets` transfers `Dn.First.finite` to unordered sets and `Dujella.problem_1_7d_stabilizes` deduces eventual constancy.

The joint statement [`Dujella.problem_1_7`](Dujella.lean) treats nonzero parameters. `Dujella.parameter_zero` gives a separate asymptotic at zero.

## Reproduction

```sh
python3 get_agbanwa.py
lake build
lake env lean ReleaseCheck.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Deps17.lean
lake env lean -j1 -s65536 --run KernelCheck.lean
```

The installer verifies all three files against their SHA-256 digests. For an offline source checkout, pass the directory containing the three files to `get_agbanwa.py`. [`Deps17.lean`](Deps17.lean) reports the transitive dependencies of the six indicated results. `KernelCheck.lean` replays the local declarations in an environment containing only the external imports.
