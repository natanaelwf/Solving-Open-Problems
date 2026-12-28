# HLTV Conjecture 8.1

`lake build Refutacao` suffices for the dimension 14 disproof. For all three dimensions, run `lake build` and `lake env lean Auditoria.lean`. For a separate replay use `lake env lean -j1 -s65536 --run Reverificar.lean`. The dimension 64 kernel computation is memory intensive.

`HLTV.direct_disproof` works directly with the convex hull and its lattice points. `HLTV.thresholds` concerns the signs of the two quadratic coefficients for the specified one-parameter family. `HLTV.original_count_and_coefficients` and `HLTV.reduced64` cover the original vector. `verify_hltv.py` cross-checks the examples with the signed-simplex formula. See the [integer recurrence](../../hltv-conjecture-8.1/recurrence.md) for the derivation and the [paper](../../hltv-conjecture-8.1/) for the signed-simplex calculation.

The self-contained alternative for the 14-dimensional family is `individual/HLTV14.lean`. Use `lake env lean -j1 -s65536 individual/HLTV14.lean` to check it independently. For the boundary cases, the reduced fractions and the first coefficients use `lake env lean Testes.lean`.
