import Dujella310Direct
import Dujella310

open Dujella310

/- Both proofs address the same proposition, checked by the type checker. -/
def problem310 : Prop :=
  ∃ a b c d : ℚ, DiophantineQuadruple a b c d ∧
    (induced a b c d).IsElliptic ∧
    10 < Module.rank ℤ (induced a b c d).toAffine.Point

example : problem310 := Direct.dujella_3_10
example : problem310 := dujella_3_10

#print Direct.DiophantineQuadruple
#print Direct.induced
#print Direct.splitCurve
#check Direct.induced_equation
#check Direct.Quartic.changeOfCoordinates
#check Direct.parameters
#check Direct.increasing
#check Direct.witness
#check Direct.independent
#check Direct.witness_elliptic
#check Direct.witness_rank
#check Direct.dujella_3_10
#print axioms Direct.Quartic.changeOfCoordinates
#print axioms Direct.parameters
#print axioms Direct.increasing
#print axioms Direct.witness
#print axioms Direct.induced_equation
#print axioms Direct.independent
#print axioms Direct.witness_elliptic
#print axioms Direct.witness_rank
#print axioms Direct.dujella_3_10

#check dujella_3_10
#print axioms model_rank
#print axioms witness_rank
#print axioms dujella_3_10
#check original_rank
#print axioms original_rank
