import Dujella.PowerHyperbola
import Dujella.Delta
import Dujella.Results

/-! The stronger remainder in the square-parameter quadruple asymptotic. -/
noncomputable section
namespace Dujella
open D17 Real Filter Asymptotics

theorem fourth_error (k : ℕ) (hk : 0 < k) :
    (fun N : ℕ => (D 4 ((k:ℤ)^2) N:ℝ) - coefficientC k * root3 N * log N)
      =O[atTop] (fun N : ℕ => root3 N) := by
  let b := (k:ℝ)^2/4
  have hb : 0 < b := by dsimp [b]; positivity
  have h := (quad_remainder hk).rescale (one_div_pos.mpr (root3_pos hb))
  simp only [one_div,div_inv_eq_mul] at h
  obtain ⟨L,hL⟩ := h
  have ht := root3_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := (error4_limit hk).eventually_lt_const zero_lt_one
  apply IsBigO.of_bound (L+1)
  filter_upwards [ht.eventually hL,he,eventually_gt_atTop 0] with N h1 h2 hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr := root3_pos hn'
  have h3 := (div_lt_iff₀ hr).mp h2
  simp only [Function.comp_apply] at h1
  rw [show log (root3 N) = (1/3:ℝ)*log N from log_rpow hn' _,
    mul_comm (root3 N) (root3 b),← root3_mul hb.le hn'.le] at h1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,D_four,quad_decomposition hk]
  change |size (inc (quadsBase k (root3 (b*N)))) + size (irregular4 ((k:ℤ)^2) N)
    - (average cusp (k^2) (pass k)*root3 b/3)*root3 N*log N| ≤ _
  rw [abs_le] at h1 ⊢
  constructor <;> linarith only [h1,h3,hr,size_nn (irregular4 ((k:ℤ)^2) N)]

/-- Fraga's main term with a computable finite congruence factor and a
remainder bounded by a constant depending on k times the cube root of N. -/
theorem problem_1_7c_sharp (k : ℕ) (hk : 0 < k) :
    0 < delta k ∧ delta k ≤ 1 ∧
    (fun N : ℕ => (D 4 ((k:ℤ)^2) N:ℝ) -
      (2:ℝ)^(4/3:ℝ) / (3*Gamma (2/3)^3) * (k:ℝ)^(2/3:ℝ) * (delta k:ℝ)
        * (N:ℝ)^(1/3:ℝ) * log N) =O[atTop] (fun N : ℕ => (N:ℝ)^(1/3:ℝ)) := by
  refine ⟨delta_pos k hk,delta_le_one k hk,?_⟩
  rw [← coefficientC_formula k hk]
  exact fourth_error k hk

theorem problem_1_7c_explicit (k : ℕ) (hk : 0 < k) :
    (fun N : ℕ => (D 4 ((k:ℤ)^2) N:ℝ)) ~[atTop] (fun N : ℕ =>
      (2:ℝ)^(4/3:ℝ) / (3*Gamma (2/3)^3) * (k:ℝ)^(2/3:ℝ) * (delta k:ℝ) *
        (N:ℝ)^(1/3:ℝ) * log N) := by
  rw [← coefficientC_formula k hk]
  exact (problem_1_7c k hk).2

end Dujella
#print axioms Dujella.problem_1_7c_sharp
