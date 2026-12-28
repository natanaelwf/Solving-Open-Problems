import Resultado64

/-! The two 63-digit numerators of the paper in lowest terms. -/
namespace HLTV

theorem alternating64 : b64 = (List.replicate 32 [1,2]).flatten := by decide +kernel

def ordinaryNumerator : ℕ :=
  193646201997247551631094418128271824711443829132361876404898934
def magicNumerator : ℕ :=
  193646201997247551632920685189022495196874747990425072873781134
def denominator : ℕ := 6412392523020340906235606732442755625

theorem reduced64 :
    ((ehrhart ℚ b64).coeff 2).num = -(ordinaryNumerator:ℤ) ∧
    ((ehrhart ℚ b64).coeff 2).den = denominator ∧
    (mu b64.length (ehrhart ℚ b64) 2).num = -(magicNumerator:ℤ) ∧
    (mu b64.length (ehrhart ℚ b64) 2).den = denominator ∧
    10^62 ≤ ordinaryNumerator ∧ ordinaryNumerator < 10^63 ∧
    10^62 ≤ magicNumerator ∧ magicNumerator < 10^63 := by
  rw [(exact64 ℚ).1,(exact64 ℚ).2]
  decide +kernel

theorem manuscript :
    b64 = (List.replicate 32 [1,2]).flatten ∧
    (ehrhart ℝ b64).coeff 2 = -(ordinaryNumerator:ℝ) / denominator ∧
    mu 64 (ehrhart ℝ b64) 2 = -(magicNumerator:ℝ) / denominator ∧
    (ehrhart ℝ b64).coeff 2 < 0 ∧ mu 64 (ehrhart ℝ b64) 2 < 0 ∧
    ¬ MagicPositive b64 := by
  refine ⟨alternating64,?_,?_,negative64.1,negative64.2,counterexample64.2.2.1⟩
  · rw [(exact64 ℝ).1];norm_num [ordinaryNumerator,denominator]
  · rw [←length64,(exact64 ℝ).2];norm_num [magicNumerator,denominator]

end HLTV
