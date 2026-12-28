import Dujella.Comparison
import Dujella.Density

/-! The cubic height has an explicit area and a power saving. -/
noncomputable section
namespace D17
open Set Real MeasureTheory Filter Topology

namespace Slice
theorem arch_pos : 0 < arch :=
  div_pos (sq_pos_of_pos (Gamma_pos_of_pos (by norm_num)))
    (mul_pos two_pos (Gamma_pos_of_pos (by norm_num)))

theorem beta_aux_pos : 0 < beta (-(5/6)) :=
  div_pos (sq_pos_of_pos (Gamma_pos_of_pos (by norm_num))) (Gamma_pos_of_pos (by norm_num))

theorem compare {x : ℝ} (hx : 1 ≤ x) :
    |size (region x) - arch*x| ≤ (beta (-(5/6))+2)*err x := by
  have hx0 := zero_le_one.trans hx
  obtain ⟨hi,he⟩ := high_info hx0
  obtain ⟨li,le⟩ := low_info hx0
  obtain ⟨hi',he'⟩ := profile_int hi.toFinset
  obtain ⟨li',le'⟩ := profile_int li.toFinset
  rw [← Set.ncard_eq_toFinset_card _ hi] at he'
  rw [← Set.ncard_eq_toFinset_card _ li] at le'
  change _ = size (high x) at he'
  change _ = size (low x) at le'
  obtain ⟨i1,h1⟩ := beta_eval (by norm_num : (-1:ℝ) < -(2/3))
  obtain ⟨i2,h2⟩ := beta_eval (by norm_num : (-1:ℝ) < -(5/6))
  unfold IntegrableOn at i1 i2 hi' li'
  have h3 := i1.const_mul (x/2)
  have h4 := i2.const_mul (err x)
  have h5 := integral_mono_ae hi' (h3.add h4) (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with y hy
    exact upper_profile hx hy (fun _ h => hi.mem_toFinset.mp h))
  have h6 := integral_mono_ae h3 (li'.add h4) (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with y hy
    exact lower_profile hx hy (fun _ h => li.mem_toFinset.mpr h))
  dsimp only [Pi.add_apply] at h5 h6
  rw [integral_add h3 h4,he',he,integral_const_mul,integral_const_mul,h1,h2,beta_main] at h5
  rw [integral_add li' h4,le',integral_const_mul,integral_const_mul,h1,h2,beta_main] at h6
  have h7 : 0 ≤ err x := Real.rpow_nonneg hx0 _
  rw [abs_le]
  constructor <;> linarith only [h5,h6,le,h7]

end Slice

def powerBound (a : ℝ → ℝ) (c C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → |a x - c*x| ≤ C * err x

theorem powerBound.limit {a : ℝ → ℝ} {c C : ℝ} (h : powerBound a c C) :
    LinearLimit a c := by
  rw [LinearLimit,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).const_mul C
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.norm_eq_abs,div_sub' hx.ne',mul_comm x c,abs_div,abs_of_pos hx,
    show -(1/6:ℝ) = 5/6-1 by norm_num,Real.rpow_sub_one hx.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x hx.le) hx.le

theorem err_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ err x := by
  rcases hx.eq_or_lt with he|h
  · exact he.symm.le.trans (Real.rpow_nonneg hx _)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h hx'
    (by norm_num : (5/6:ℝ) ≤ 1)

open Slice in
theorem cusp_power : ∃ C : ℝ, 0 < C ∧ powerBound (count cusp full) arch C := by
  refine ⟨beta (-(5/6))+2+arch,add_pos (add_pos beta_aux_pos two_pos) arch_pos,fun x hx => ?_⟩
  have h := arch_pos
  have hb := beta_aux_pos
  have he : 0 ≤ err x := Real.rpow_nonneg hx _
  rcases lt_or_ge x 1 with hl|hl
  · rw [cusp_shape.lt_one _ hl,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg h.le hx)]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (err_small hx hl.le) hx (by positivity)
  · rw [count,cusp_grid hx]
    exact (compare hl).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h.le) he)

theorem cusp_area : area cusp = Slice.arch := by
  obtain ⟨_,_,h⟩ := cusp_power
  exact tendsto_nhds_unique cusp_shape.limit h.limit

end D17
