import Dujella.ZeroCount
import Dujella.Limits
import Mathlib.Analysis.SpecialFunctions.Choose

/-! The squarefree-part decomposition for n = 0 has order N^(m/2) for m > 2. -/
noncomputable section
namespace Dujella
open Filter Topology Asymptotics Real

namespace Zero
variable {d m N : ℕ}

theorem half_pow (m : ℕ) (N : ℕ) : (N:ℝ)^((m:ℝ)/2) = (√(N:ℝ))^m := by
  rw [show (m:ℝ)/2 = (1/2:ℝ)*m by ring,Real.rpow_mul_natCast (by positivity),sqrt_eq_rpow]

def majorant (m d : ℕ) := 1 / (√(d:ℝ))^m
def term (m d : ℕ) :=
  if Squarefree d then majorant m d / (m.factorial:ℝ) else 0
def constant (m : ℕ) := ∑' d : ℕ, term m d

theorem majorant_summable (hm : 2 < m) : Summable (majorant m) := by
  have h : (2:ℝ) < m := by exact_mod_cast hm
  simpa only [majorant,half_pow] using
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < (m:ℝ)/2))

theorem constant_pos (hm : 2 < m) : 0 < constant m := by
  have hf : (1:ℝ) ≤ m.factorial := by exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos m)
  have h1 (d : ℕ) : 0 ≤ term m d := by
    unfold term majorant
    split <;> positivity
  have hs : Summable (term m) := by
    apply Summable.of_nonneg_of_le h1 _ (majorant_summable hm)
    intro d
    have hd : 0 ≤ majorant m d := by unfold majorant; positivity
    unfold term
    split
    · exact div_le_self hd hf
    · exact hd
  exact hs.tsum_pos h1 1 (by simp [term,majorant]; positivity)

theorem length_top (hd : 0 < d) : Tendsto (fun N : ℕ => √((N:ℝ)/d)) atTop atTop := by
  simp_rw [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))

theorem length_bound (d N : ℕ) :
    (length d N:ℝ) ≤ √(N:ℝ) / √(d:ℝ) := by
  rw [← sqrt_div (Nat.cast_nonneg N)]
  exact Nat.floor_le (Real.sqrt_nonneg _)

theorem part_limit (hd : 0 < d) (m : ℕ) :
    Tendsto (fun N : ℕ => ((length d N).choose m:ℝ) / (√(N:ℝ))^m)
      atTop (𝓝 (majorant m d / m.factorial)) := by
  have ht : Tendsto (length d) atTop atTop := tendsto_nat_floor_atTop.comp (length_top hd)
  have hd' : 0 < √(d:ℝ) := by positivity
  have hf := Nat.factorial_pos m
  have h1 : Tendsto (fun N : ℕ => (length d N:ℝ) / √(N:ℝ)) atTop (𝓝 (1 / √(d:ℝ))) := by
    have h := (tendsto_nat_floor_div_atTop.comp (length_top hd)).div_const (√(d:ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    change (length d N:ℝ) / √((N:ℝ)/d) / √(d:ℝ) = _
    rw [sqrt_div (Nat.cast_nonneg _),div_div,div_mul_cancel₀ _ hd'.ne']
  have h2 := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (show 0 < (n:ℝ)^m / m.factorial by positivity).ne')).mp (isEquivalent_choose m)
  have h3 := (h2.comp ht).mul ((h1.pow m).div_const (m.factorial:ℝ))
  rw [one_mul,div_pow,one_pow] at h3
  refine h3.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with N hl hn
  simp only [Function.comp_apply,Pi.div_apply]
  rw [div_pow]
  field_simp
  ring

theorem part_bound (m d : ℕ) (hN : 0 < N) :
    ((length d N).choose m:ℝ) / (√(N:ℝ))^m ≤ majorant m d := by
  have hn : 0 < √(N:ℝ) := by positivity
  apply (div_le_iff₀ (pow_pos hn _)).mpr
  calc
    _ ≤ (length d N:ℝ)^m := by exact_mod_cast Nat.choose_le_pow (length d N) m
    _ ≤ (√(N:ℝ)/√(d:ℝ))^m := pow_le_pow_left₀ (Nat.cast_nonneg _) (length_bound d N) _
    _ = _ := by rw [div_pow,majorant]; ring

theorem zero_limit (hm : 2 < m) :
    Tendsto (fun N : ℕ => (D m 0 N:ℝ)/(N:ℝ)^((m:ℝ)/2)) atTop (𝓝 (constant m)) := by
  let F (N d : ℕ) : ℝ :=
    (if Squarefree d then ((length d N).choose m:ℝ) else 0) / (√(N:ℝ))^m
  have h1 (d : ℕ) : Tendsto (fun N => F N d) atTop (𝓝 (term m d)) := by
    by_cases hs : Squarefree d
    · simpa only [F,term,if_pos hs] using part_limit (Nat.pos_of_ne_zero hs.ne_zero) m
    · simp [F,term,hs,tendsto_const_nhds]
  have h2 : ∀ᶠ N : ℕ in atTop, ∀ d, ‖F N d‖ ≤ majorant m d := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn d
    rw [Real.norm_eq_abs]
    unfold F
    split
    · rw [abs_of_nonneg (by positivity)]
      exact part_bound _ _ hn
    · rw [zero_div,abs_zero]; unfold majorant; positivity
  have h := tendsto_tsum_of_dominated_convergence (f:=F) (majorant_summable hm) h1 h2
  refine h.congr' (Eventually.of_forall (fun N => ?_))
  dsimp only [F]
  rw [count_formula (by omega : 0 < m),tsum_div_const,half_pow]
end Zero

theorem parameter_zero (m : ℕ) (hm : 2 < m) :
    0 < Zero.constant m ∧
    (fun N : ℕ => (D m 0 N:ℝ)) ~[atTop]
      (fun N : ℕ => Zero.constant m * (N:ℝ)^((m:ℝ)/2)) := by
  refine ⟨Zero.constant_pos hm,D17.equivalent_of_limit (Zero.constant_pos hm) ?_ (Zero.zero_limit hm)⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  positivity

end Dujella
