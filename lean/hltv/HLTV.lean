import Dimensao
import Limiares
import Manuscrito
import Refutacao
import Resultado19

/-! The main counterexample is HLTV.direct_disproof in Refutacao.lean. -/
namespace HLTV

theorem alternating19 : b19 = (List.replicate 9 [1,2]).flatten ++ [1] := by decide +kernel

theorem original_count_and_coefficients :
    affineSpan ℝ (polytope b64) = ⊤ ∧
    (ehrhart ℝ b64).natDegree = 64 ∧
    (∀ t : ℕ, Polynomial.eval (t:ℝ) (ehrhart ℝ b64) = (count b64 t:ℝ)) ∧
    (ehrhart ℝ b64).coeff 2 = -(ordinaryNumerator:ℝ) / denominator ∧
    (∃ μ : ℕ → ℝ, MagicExpansion b64 μ) ∧
    (∀ μ : ℕ → ℝ, MagicExpansion b64 μ → μ 2 = -(magicNumerator:ℝ) / denominator) ∧
    ¬MagicPositive b64 := by
  have hn : 2 ≤ b64.length := by rw [length64]; decide
  exact ⟨full_dimension positive64 hn, (exact_degree positive64 hn).trans length64,
    ehrhart_count ℝ positive64, manuscript.2.1, ⟨_,magic_exists positive64⟩,
    fun _ he => (magic_unique positive64 he 2 hn).trans manuscript.2.2.1,
    counterexample64.2.2.1⟩

end HLTV
