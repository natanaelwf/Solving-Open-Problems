import Familia
import Coeficientes

/-! The two entries h are in positions 6 and 10, counting from 1. The thresholds concern the quadratic coefficients of this family. -/
namespace HLTV
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem family_formulas (K : Type) [Field K] [CharZero K] (m : ℕ) :
    (ehrhart K (family (m+1))).coeff 2 =
      (34873839000 + 11601547230*(m:K) - 36952721*(m:K)^2) / 3880800 ∧
    mu 14 (ehrhart K (family (m+1))) 2 =
      (28340512200 + 10459123570*(m:K) - 36952721*(m:K)^2) / 3880800 := by
  have h := quadratic_values K (family_certificate m)
  rw [family_length,show Nat.factorial 14 = 87178291200 by decide +kernel,
    show Nat.choose 14 2 = 91 by decide +kernel] at h
  rw [h.1,h.2]
  push_cast
  norm_num
  constructor <;> ring

private lemma e_sign (m : ℕ) :
    (34873839000 + 11601547230*(m:ℝ) - 36952721*(m:ℝ)^2) / 3880800 < 0 ↔
      318 ≤ m+1 := by
  rw [div_lt_iff₀ (by norm_num), zero_mul]
  have hm := Nat.cast_nonneg (α:=ℝ) m
  by_cases h : 318 ≤ m+1
  · have hh : (317:ℝ) ≤ m := by exact_mod_cast (show 317 ≤ m by omega)
    exact iff_of_true (by linarith only [hh,sq_nonneg ((m:ℝ)-317)]) h
  · have hh : (m:ℝ) ≤ 316 := by exact_mod_cast (show m ≤ 316 by omega)
    exact iff_of_false (by linarith only [hm,hh,mul_nonneg hm (sub_nonneg.mpr hh)]) h

private lemma mu_sign (m : ℕ) :
    (28340512200 + 10459123570*(m:ℝ) - 36952721*(m:ℝ)^2) / 3880800 < 0 ↔
      287 ≤ m+1 := by
  rw [div_lt_iff₀ (by norm_num), zero_mul]
  have hm := Nat.cast_nonneg (α:=ℝ) m
  by_cases h : 287 ≤ m+1
  · have hh : (286:ℝ) ≤ m := by exact_mod_cast (show 286 ≤ m by omega)
    exact iff_of_true (by linarith only [hh,sq_nonneg ((m:ℝ)-286)]) h
  · have hh : (m:ℝ) ≤ 285 := by exact_mod_cast (show m ≤ 285 by omega)
    exact iff_of_false (by linarith only [hm,hh,mul_nonneg hm (sub_nonneg.mpr hh)]) h

theorem thresholds (h : ℕ) (hh : 1 ≤ h) :
    (mu 14 (ehrhart ℝ (family h)) 2 < 0 ↔ 287 ≤ h) ∧
    ((ehrhart ℝ (family h)).coeff 2 < 0 ↔ 318 ≤ h) := by
  cases h with
  | zero => omega
  | succ m =>
    rw [(family_formulas ℝ m).1,(family_formulas ℝ m).2]
    exact ⟨mu_sign m,e_sign m⟩

theorem family_disproof (h : ℕ) (hh : 287 ≤ h) :
    (family h).length = 14 ∧ Positive (family h) ∧ ¬MagicPositive (family h) :=
  ⟨rfl, family_positive (by omega), magic_fails (family_positive (by omega))
    (by rw [family_length];decide) ((thresholds h (by omega)).1.mpr hh)⟩

theorem all_expansions (h : ℕ) (hh : 1 ≤ h) (μ : ℕ → ℝ) (hμ : MagicExpansion (family h) μ) :
    μ 2 < 0 ↔ 287 ≤ h := by
  rw [magic_unique (family_positive hh) hμ 2 (by rw [family_length];decide)]
  exact (thresholds h hh).1

end HLTV
