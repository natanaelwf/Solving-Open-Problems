import HLTV

/-! Independent numerical checks. -/
open HLTV
set_option maxHeartbeats 1500000

example : mu 14 (ehrhart ℚ (family 286)) 2 = 102746219 / 51744 := by
  have h := (family_formulas ℚ 285).2
  norm_num at h ⊢
  exact h

example : (ehrhart ℚ (family 287)).coeff 2 = 3753767953 / 44100 ∧
    mu 14 (ehrhart ℚ (family 287)) 2 = -8337823 / 11025 := by
  have h := family_formulas ℚ 286
  norm_num at h ⊢
  exact h

example : (ehrhart ℚ (family 317)).coeff 2 = 688240969 / 242550 := by
  have h := (family_formulas ℚ 316).1
  norm_num at h ⊢
  exact h

example : (ehrhart ℚ (family 318)).coeff 2 = -777669659 / 3880800 := by
  have h := (family_formulas ℚ 317).1
  norm_num at h ⊢
  exact h

example : (ehrhart ℚ b64).coeff 0 = 1 ∧ (ehrhart ℚ b64).coeff 1 =
    84101268979011751107052465864 / 18472920064106597929865025 := by
  obtain ⟨h0,h1,_⟩ := coefficient_values ℚ integers64
  rw [h0,h1,length64,show Nat.factorial 64 =
    126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000
    by decide +kernel]
  norm_num

example : Nat.gcd ordinaryNumerator denominator = 1 ∧ Nat.gcd magicNumerator denominator = 1 := by
  decide +kernel
