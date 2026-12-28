# The generalized Fermat equation with coefficient 82

Run `lake build`, `lake env lean Auditoria.lean` and `lake env lean Conferencia.lean`. `F82.fermat82` covers signs, common multiples, exchange of variables and zero. `F82.primitive_positive` and `F82.rational82` give the primitive positive and normalized rational versions.

For a kernel replay use `lake env lean -j1 -s65536 --run Reverificar.lean` after the build. The separate file `individual/Fermat82Completo.lean` contains the same classification proof in a single file. Use only one version in an import tree. The [determinant argument](../../fermat-82/determinant.md) describes the local obstruction at variable precision. The [paper](../../fermat-82/) also develops the arithmetic of the auxiliary curve.
