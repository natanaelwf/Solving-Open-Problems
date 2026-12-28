import Coeficientes
import Inteiros64

/-! Exact coefficients and counterexample in dimension 64. -/
namespace HLTV
set_option maxHeartbeats 1500000

theorem exact64 (K : Type) [Field K] [CharZero K] :
    (ehrhart K b64).coeff 2 =
      (-193646201997247551631094418128271824711443829132361876404898934 : K) /
      6412392523020340906235606732442755625 ∧
    mu b64.length (ehrhart K b64) 2 =
      (-193646201997247551632920685189022495196874747990425072873781134 : K) /
      6412392523020340906235606732442755625 := by
  obtain ⟨he,hm⟩ := quadratic_values K integers64
  rw [he,hm,length64,show Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 by decide +kernel,
    show Nat.choose 64 2 = 2016 by decide +kernel]
  norm_num

theorem negative64 :
    (ehrhart ℝ b64).coeff 2 < 0 ∧ mu b64.length (ehrhart ℝ b64) 2 < 0 := by
  rw [(exact64 ℝ).1,(exact64 ℝ).2]
  norm_num

theorem counterexample64 :
    3 ≤ b64.length ∧ Positive b64 ∧ ¬ MagicPositive b64 ∧ (ehrhart ℝ b64).coeff 2 < 0 :=
  ⟨by rw [length64]; decide, positive64,
    magic_fails positive64 (by rw [length64]; decide) negative64.2, negative64.1⟩

end HLTV
