# A rational Diophantine quadruple in rank at least eleven

The [explicit example](../../dujella-problem-3.10/unconditional-example.md) specializes the family in Section 2.2 of A. Dujella and G. Soydan, *On elliptic curves induced by rational Diophantine quadruples* (2022), at $t=169/646$ and $v=34/19$.

## Two proofs of the rank bound

1. [`Dujella310Direct.lean`](Dujella310Direct.lean) uses Mathlib's rational point group. Thirteen valuation characters detect eleven independent points and the rational two-torsion. The theorem `Dujella310.Direct.dujella_3_10` gives the existential statement. The change of variables and its inverse are checked on the domains where the denominators are nonzero. For this proof alone use `lake build Dujella310Direct`.
2. [`Dujella310.lean`](alternative/Dujella310.lean) uses Cremona's reduction characters via ECCompute. The two files `data/witness-*.txt` encode the same eleven points, in the $(4X,8Y)$ coordinates of the library, and two points of order two. [`Dujella310.original_rank`](alternative/Dujella310/Rank.lean) uses `data/original-*.txt` for the different Dujella and Peral curve of [Theorem 1.1](../../dujella-problem-3.10/). Infinitude for that fixed curve is conditional on the positive-rank step for the auxiliary curve.

## Attribution

The 30 source files [`ECCompute.lean`](alternative/ECCompute.lean) and [`ECCompute/`](alternative/ECCompute/) are unmodified from [Bhavik Mehta and collaborators, EllipticCurveRank](https://github.com/b-mehta/EllipticCurveRank/tree/eb969ee8bbf7668a0700ec186e3fd3095c06aa7e), distributed with the original [GNU GPL version 3](alternative/LICENSE). They implement the general rank verification used by the second proof. The application to the two curves, the explicit data and the transfer to the induced model are in [`Dujella310/`](alternative/Dujella310/) and [`data/`](data/). The direct proof is independent of ECCompute.

## Verification

```sh
lake build
lake env lean ReleaseCheck.lean
lake env lean Audit.lean
python3 verify_310.py
```

[`Audit.lean`](Audit.lean) checks both proofs against the same proposition. The Python check verifies the numerical data and the inverse of the binary matrix.

For a second check with the official Linux toolchain, run the following commands after building.

```sh
lake env leanchecker -v Dujella310Direct Dujella310 ECCompute
lake env leanexport Dujella310Direct -- Dujella310.Direct.dujella_3_10 > direct.export
lake env leanchecker-paranoid --from-export direct.export
lake env lean4lean --import direct.export
lake env nanoda_bin nanoda.json < direct.export
lake env con-leche direct.export
lake env con-ron direct.export
```
