import Coeficientes
import Inteiros14

/-! Exact coefficients and counterexample in dimension 14. -/
namespace HLTV
set_option maxHeartbeats 1500000

theorem exact14 (K : Type) [Field K] [CharZero K] :
    (ehrhart K b14).coeff 2 =
      (-182948389 : K) /
      19404 ∧
    mu b14.length (ehrhart K b14) 2 =
      (-681164293 : K) /
      6468 := by
  obtain ⟨he,hm⟩ := quadratic_values K integers14
  rw [he,hm,length14,show Nat.factorial 14 = 87178291200 by decide +kernel,
    show Nat.choose 14 2 = 91 by decide +kernel]
  norm_num

theorem negative14 :
    (ehrhart ℝ b14).coeff 2 < 0 ∧ mu b14.length (ehrhart ℝ b14) 2 < 0 := by
  rw [(exact14 ℝ).1,(exact14 ℝ).2]
  norm_num

theorem counterexample14 :
    3 ≤ b14.length ∧ Positive b14 ∧ ¬ MagicPositive b14 ∧ (ehrhart ℝ b14).coeff 2 < 0 :=
  ⟨by rw [length14]; decide, positive14,
    magic_fails positive14 (by rw [length14]; decide) negative14.2, negative14.1⟩

end HLTV
