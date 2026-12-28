import Dujella112

/-! Applications of the public statements with all internal definitions expanded. -/
open NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Finset (𝓞 K)}
  (hne : ∀ a ∈ A, a ≠ 0)
  (hsq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ r : K, r^2 = (a:K)*(b:K)+1)

include hne hsq in
example (d : ℕ) (hd : Module.finrank ℚ K = d) :
    A.card ≤ d^2 * 2^(13*d^2+2*d) + 2 +
      8*((16*d+1)^d * 2^(6*d*2^d)) + 2^(82+75*d) := by
  rw [←hd]
  exact Dujella.problem_1_13 A hne hsq

include hne hsq in
example (hd : Module.finrank ℚ K = 2) :
    A.card < 2^233 := Dujella.corollary_1_2 hd A hne hsq

include hne hsq in
example (hd : Module.finrank ℚ K = 2) :
    A.card < 2^53 := Dujella.problem_1_12 hd A hne hsq

example : D113.uniform 2 = 4503710891875966 := by decide
example : D113.C 2 = 2^232 + 9736*2^48 + 2 := by decide
