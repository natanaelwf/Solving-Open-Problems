import Coeficientes
import Inteiros19

/-! Exact coefficients and counterexample in dimension 19. -/
namespace HLTV
set_option maxHeartbeats 1500000

theorem exact19 (K : Type) [Field K] [CharZero K] :
    (ehrhart K b19).coeff 2 =
      (-24279546136871 : K) /
      482431950 ∧
    mu b19.length (ehrhart K b19) 2 =
      (-523920240444089 : K) /
      9166207050 := by
  obtain ⟨he,hm⟩ := quadratic_values K integers19
  rw [he,hm,length19,show Nat.factorial 19 = 121645100408832000 by decide +kernel,
    show Nat.choose 19 2 = 171 by decide +kernel]
  norm_num

theorem negative19 :
    (ehrhart ℝ b19).coeff 2 < 0 ∧ mu b19.length (ehrhart ℝ b19) 2 < 0 := by
  rw [(exact19 ℝ).1,(exact19 ℝ).2]
  norm_num

theorem counterexample19 :
    3 ≤ b19.length ∧ Positive b19 ∧ ¬ MagicPositive b19 ∧ (ehrhart ℝ b19).coeff 2 < 0 :=
  ⟨by rw [length19]; decide, positive19,
    magic_fails positive19 (by rw [length19]; decide) negative19.2, negative19.1⟩

end HLTV
