import Resultado14

/-! The small counterexample suffices to disprove Conjecture 8.1 independently of the computation in dimension 64. -/
namespace HLTV

theorem not_conjecture81 : ¬ Conjecture81 := by
  intro h
  exact counterexample14.2.2.1 (h b14 counterexample14.1 positive14)

theorem direct_disproof :
    ¬ ∀ b : List ℕ, 3 ≤ b.length → (∀ r ∈ b, 0 < r) →
      ∃ μ : ℕ → ℝ, (∀ i ≤ b.length, 0 ≤ μ i) ∧
        ∀ t : ℕ, (∑ i ∈ Finset.range (b.length+1),
          μ i * (t:ℝ)^i * (1 + (t:ℝ))^(b.length-i)) =
            (({z : Fin b.length → ℤ | ∃ y ∈ convexHull ℝ
              (realVec '' {β | Parking b β}), ∀ i, (z i:ℝ) = (t:ℝ)*y i} :
              Set (Fin b.length → ℤ)).ncard : ℝ) :=
  not_conjecture81

end HLTV
