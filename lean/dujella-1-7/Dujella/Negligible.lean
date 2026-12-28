import Dujella.QuadCount

/-! Choosing the auxiliary integer. The exceptional terms are smaller than
the respective powers of N even before including the logarithms. -/
noncomputable section
namespace D17
open Filter Topology Real

def ramp (N : ℕ) : ℕ := ⌊(N:ℝ)^((240:ℝ)⁻¹)⌋₊ + 1

theorem ramp_top : Tendsto ramp atTop atTop := by
  refine tendsto_atTop_mono (fun N => Nat.le_succ _) ?_
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < (240:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop)

theorem ramp_height (N : ℕ) (hN : 1 ≤ N) :
    (N:ℤ) ≤ (ramp N:ℤ)^240 ∧ (ramp N:ℝ)^240 ≤ 2^240 * (N:ℝ) := by
  let t := (N:ℝ)^((240:ℝ)⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have ht0 := zero_le_one.trans ht
  have hh : t^240 = (N:ℝ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (Nat.cast_nonneg (α:=ℝ) N) (by decide : (240:ℕ) ≠ 0)
  have h1 : (ramp N:ℝ) = (⌊t⌋₊:ℝ)+1 := by simp [ramp,t]
  constructor
  · suffices h : (N:ℝ) ≤ (ramp N:ℝ)^240 by exact_mod_cast h
    exact hh.ge.trans (pow_le_pow_left₀ ht0 (h1.symm ▸ (Nat.lt_floor_add_one t).le) _)
  · have h2 : (ramp N:ℝ) ≤ 2*t := by linarith only [h1,ht,Nat.floor_le ht0]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 240).trans_eq (by rw [mul_pow,hh])

theorem ramp_event (n : ℤ) :
    ∀ᶠ N : ℕ in atTop, Large (ramp N) ∧ |n| ≤ (ramp N:ℤ) ∧
      (N:ℤ) ≤ (ramp N:ℤ)^240 ∧ (ramp N:ℝ)^240 ≤ 2^240 * (N:ℝ) := by
  have ht : Tendsto (fun N => (ramp N:ℤ)) atTop atTop := tendsto_natCast_atTop_iff.mpr ramp_top
  filter_upwards [ramp_top.eventually eventually_large,ht.eventually (eventually_ge_atTop |n|),
    eventually_ge_atTop 1] with N hu hn hN
  exact ⟨hu,hn,ramp_height N hN⟩

theorem negligible {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, 0 ≤ f N ∧ 0 < g N ∧ f N * (ramp N:ℝ) ≤ C*g N) :
    Tendsto (fun N => f N / g N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => (ramp N:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr ramp_top
  have hc : Tendsto (fun N => C/(ramp N:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [h] with N hh
    exact div_nonneg hh.1 hh.2.1.le
  · filter_upwards [h,ht.eventually (eventually_gt_atTop 0)] with N hh hu
    exact (div_le_div_iff₀ hh.2.1 hu).mpr hh.2.2

theorem error3_limit {n : ℤ} (hn : n ≠ 0) :
    Tendsto (fun N : ℕ => size (irregular3 n N) / N) atTop (𝓝 0) := by
  apply negligible (C:=2^240)
  filter_upwards [ramp_event n,eventually_gt_atTop 0] with N hh hN
  obtain ⟨hu,hm,hn',ht⟩ := hh
  have he := hu.triple_error hn hm hn'
  have hg := hu.rgrow (by decide : 127+1 ≤ 240)
  rw [pow_succ] at hg
  rw [Int.cast_natCast] at he hg
  exact ⟨size_nn _,by positivity,
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (hg.trans ht)⟩

theorem error4_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => size (irregular4 ((k:ℤ)^2) N) / root3 N) atTop (𝓝 0) := by
  apply negligible (C:=2^80)
  filter_upwards [ramp_event ((k:ℤ)^2),eventually_gt_atTop 0] with N hh hN
  obtain ⟨hu,hm,hn',ht⟩ := hh
  have he := hu.quad_error (by exact_mod_cast hk : (0:ℤ) < k) hm hn'
  have hg := hu.rgrow (by decide : 76+1 ≤ 80)
  rw [pow_succ] at hg
  rw [Int.cast_natCast] at he hg
  have hp := root3_pos (by positivity : 0 < (N:ℝ))
  refine ⟨size_nn _,hp,(mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
    (hg.trans ?_)⟩
  refine (pow_le_pow_iff_left₀ (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (ramp N)) 80)
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 80) hp.le) (by decide : (3:ℕ) ≠ 0)).mp ?_
  rw [mul_pow,root3_pow (by positivity),← pow_mul,← pow_mul]
  exact ht

theorem add_log {f g : ℕ → ℝ} (h : Tendsto (fun N => f N / g N) atTop (𝓝 0)) :
    Tendsto (fun N => f N / (g N * log N)) atTop (𝓝 0) := by
  have ht := h.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [Function.comp_apply,div_div] using ht

end D17
