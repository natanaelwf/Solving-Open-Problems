import Dujella.Cusp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace D17
open Set Filter Topology
def root3 (x : ℝ) := x ^ ((1:ℝ)/3)
theorem root3_pow {x : ℝ} (h : 0 ≤ x) : root3 x ^ 3 = x := by
  unfold root3
  simpa only [one_div,Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow h (by decide : (3:ℕ) ≠ 0))
theorem root3_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ root3 x := Real.rpow_nonneg h _
theorem root3_pos {x : ℝ} (h : 0 < x) : 0 < root3 x := Real.rpow_pos_of_pos h _
theorem root3_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    root3 (x*y) = root3 x * root3 y := Real.mul_rpow hx hy
theorem root3_top : Tendsto root3 atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)

def cusp (v : Vec) := root3 ((cubic v:ℝ)^2)
theorem cusp_pow (v : Vec) : cusp v ^ 3 = (cubic v:ℝ)^2 := root3_pow (sq_nonneg _)
theorem cusp_nn (v : Vec) : 0 ≤ cusp v := root3_nn (sq_nonneg _)

theorem cusp_grid {x : ℝ} (hx : 0 ≤ x) : grid cusp full x = region x := by
  ext p
  simp only [grid,full,region,mem_setOf_eq,true_and]
  rw [← cusp_pow,pow_le_pow_iff_left₀ (cusp_nn p) hx (by decide : (3:ℕ) ≠ 0)]

theorem cusp_shape : Shape cusp := by
  refine ⟨?_,?_,?_,?_,4,by norm_num,?_⟩
  · intro v hv
    rw [← pow_le_pow_iff_left₀ zero_le_one (cusp_nn v) (by decide : (3:ℕ) ≠ 0),
      cusp_pow,one_pow]
    have hp : 0 < cubic v :=
      Nat.mul_pos (Nat.mul_pos hv.1 hv.2) (Nat.add_pos_left hv.1 _)
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ cubic v from hp))
  · intro u v _ hu hv
    unfold cusp root3
    apply Real.rpow_le_rpow (sq_nonneg _) _ (by norm_num)
    unfold cubic line
    gcongr
  · intro d v
    apply (pow_left_inj₀ (cusp_nn _) (mul_nonneg (sq_nonneg _) (cusp_nn v))
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [cusp_pow,mul_pow,cusp_pow]
    simp only [cubic,line,scale]
    push_cast
    ring
  · intro x
    by_cases hx : 0 ≤ x
    · rw [cusp_grid hx]; exact (region_bound hx).1
    · have he : grid cusp full x = ∅ :=
        eq_empty_of_forall_not_mem (fun p hp => hx ((cusp_nn p).trans hp.2.2))
      rw [he]; exact finite_empty
  · intro x hx
    rw [count,cusp_grid hx]
    exact (region_bound hx).2

end D17
