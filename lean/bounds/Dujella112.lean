import Dujella113

/-!
# Dujella's Problem 1.12
The argument applies to both real and imaginary quadratic fields.
-/
namespace Dujella
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem quadratic_constant : D113.C 2 = 2^232 + 9736*2^48 + 2 ∧ D113.C 2 < 2^233 := by
  decide

theorem quadratic_bound (hd : Module.finrank ℚ K = 2) (A : Finset (𝓞 K))
    (hn : ∀ x ∈ A, x ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = (x:K)*(y:K)+1) :
    A.card ≤ 4503710891875966 := by
  have he := bound_in_integers A hn hs
  rw [hd] at he
  exact he.trans (by decide : D113.uniform 2 ≤ 4503710891875966)

/-- A uniform bound for all quadratic fields. -/
theorem problem_1_12 (hd : Module.finrank ℚ K = 2) (A : Finset (𝓞 K))
    (hn : ∀ x ∈ A, x ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = (x:K)*(y:K)+1) :
    A.card < 2^53 :=
  lt_of_le_of_lt (quadratic_bound hd A hn hs) (by decide)

/-- Corollary 1.2 with the original exponent. -/
theorem corollary_1_2 (hd : Module.finrank ℚ K = 2) (A : Finset (𝓞 K))
    (hn : ∀ x ∈ A, x ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = (x:K)*(y:K)+1) :
    A.card < 2^233 := by
  have he := problem_1_13 A hn hs
  rw [hd] at he
  exact lt_of_le_of_lt he quadratic_constant.2

end Dujella
