import Dujella.Sharp
import Dujella.LocalFactors
import Dujella.ZeroLimit

/-!
# Andrej Dujella's Problem 1.7

`D m n N` counts sets of m distinct positive integers up to N. The definition in
`Dujella/Unordered.lean` allows zero as a square root.

The joint statement treats (a) and (c) for n = k², then (b) and (d) for nonsquare n.
The constant in (a) is universal. Those in (b) and (c) are independent of N.

* `problem_1_7c_sharp` gives the coefficient in terms of Γ and the error O_k(N^(1/3)).
* `delta_lower`, `delta_le_one` and `delta_mul` describe the rational factor.
* `problem_1_7d_stabilizes` deduces eventual constancy from Jamal Agbanwa's finiteness theorem.
* `parameter_zero` treats the degenerate case n = 0 separately.
-/

noncomputable section
namespace Dujella
open Filter Real Asymptotics D17

theorem parameter_cases {n : ℤ} (hn : n ≠ 0) :
    (∃ k : ℕ, 0 < k ∧ n = (k:ℤ)^2) ∨ (∀ t : ℤ, t^2 ≠ n) := by
  by_cases h : ∃ t : ℤ, t^2=n
  · obtain ⟨t,ht⟩ := h
    have ht' : t ≠ 0 := fun h0 => hn (by rw [← ht,h0]; decide)
    exact Or.inl ⟨t.natAbs,Int.natAbs_pos.mpr ht',by rw [Int.natCast_natAbs,sq_abs,ht]⟩
  · exact Or.inr (fun t ht => h ⟨t,ht⟩)

theorem problem_1_7 :
    (∀ k : ℕ, 0 < k →
      ((fun N : ℕ => (D 3 ((k:ℤ)^2) N:ℝ)) ~[atTop]
        (fun N : ℕ => 3/π^2 * (N:ℝ) * log N)) ∧
      ∃ C : ℝ, 0 < C ∧ (fun N : ℕ => (D 4 ((k:ℤ)^2) N:ℝ)) ~[atTop]
        (fun N : ℕ => C * (N:ℝ)^((1:ℝ)/3) * log N)) ∧
    (∀ n : ℤ, (∀ t : ℤ, t^2 ≠ n) →
      (∃ C : ℝ, 0 < C ∧ (fun N : ℕ => (D 3 n N:ℝ)) ~[atTop]
        (fun N : ℕ => C * (N:ℝ))) ∧ {s : Finset ℤ | IsTuple 4 n s}.Finite) :=
  ⟨fun k hk => ⟨problem_1_7a k hk,coefficientC k,problem_1_7c k hk⟩,
   fun n hn => ⟨⟨coefficientB n,problem_1_7b hn⟩,problem_1_7d_sets hn⟩⟩

end Dujella

