/-
The lower bound for the Mordell-Weil rank is certified via Bhavik Mehta's
ECCompute (bundled). The extra two rows account for the rational 2-torsion.
-/
module

public import Dujella310.Problem
public import ECCompute
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace Dujella310
open WeierstrassCurve ECCompute

/-- Use the rank of the full group as a ℤ-module. No finite generation
theorem for that group is needed for a lower bound. -/
theorem rank_ge {W : WeierstrassCurve ℚ} {r : ℕ} (h : HasRankGE W r) :
    (r : Cardinal) ≤ Module.rank ℤ W.toAffine.Point := by
  obtain ⟨H, hfin, hle⟩ := h
  exact (Nat.cast_le.mpr hle).trans ((Module.finrank_eq_rank ℤ H).le.trans H.rank_le)

theorem rank_scale (u v t : ℚ) (ht : t ≠ 0) :
    Module.rank ℤ (splitCurve (t ^ 2 * u) (t ^ 2 * v)).toAffine.Point =
    Module.rank ℤ (splitCurve u v).toAffine.Point := by
  let C : VariableChange ℚ := ⟨(Units.mk0 t ht)⁻¹, 0, 0, 0⟩
  have h : C • splitCurve u v = splitCurve (t ^ 2 * u) (t ^ 2 * v) := by
    ext <;> simp [splitCurve, C, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring
  rw [← h]
  exact (C.pointAddEquiv (W := splitCurve u v)).toIntLinearEquiv.rank_eq.symm

/-- ECCompute reads points on the short model with coordinates (4X,8Y).
The input data and the inverse matrix are checked by kernel reduction. -/
theorem model_rank : 11 ≤ Module.rank ℤ (splitCurve A B).toAffine.Point := by
  have he : splitCurve A B =
      (⟨0, 76102257538615082, 0, 1299721036072590713338031083519480, 0⟩ :
        WeierstrassCurve ℚ) := by
    norm_num [splitCurve, A, B]
  rw [he]
  apply rank_ge (r := 11)
  certify_curve fullTorsion "data/witness-pts.txt" "data/witness-labels.txt"

theorem witness_rank : 11 ≤ Module.rank ℤ (induced a b c d).toAffine.Point := by
  rw [induced_eq, rank_scale A B scale (by norm_num [scale])]
  exact model_rank

/-- Additional check on the Dujella–Peral curve E₀ in Fraga's manuscript.
This theorem is independent of the explicit quadruple used for Problem 3.10. -/
theorem original_rank :
    11 ≤ Module.rank ℤ (splitCurve 4728112640493176179 (-313185162402159696)).toAffine.Point := by
  have he : splitCurve 4728112640493176179 (-313185162402159696) =
      (⟨0, 4414927478091016483, 0, -1480774725168559483669149020221081584, 0⟩ :
        WeierstrassCurve ℚ) := by
    norm_num [splitCurve]
  rw [he]
  apply rank_ge (r := 11)
  certify_curve fullTorsion "data/original-pts.txt" "data/original-labels.txt"

end Dujella310
