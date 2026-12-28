import Constantes113

/-!
# Dujella's Problem 1.13
An explicit bound depending only on the degree over ℚ. The square condition is imposed in K, with arbitrary signs and with zero allowed as a square root.
-/

namespace Dujella
open NumberField
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K]

/-- A finite set in the field with a separate integrality hypothesis. -/
theorem bound_in_field (A : Finset K)
    (hint : ∀ x ∈ A, IsIntegral ℤ x)
    (hn : ∀ x ∈ A, x ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = x*y+1) :
    A.card ≤ D113.uniform (Module.finrank ℚ K) := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let E := f.fieldRange
  let e : K ≃ₐ[ℚ] E := f.equivFieldRange
  let : FiniteDimensional ℚ E := Module.Finite.equiv e.toLinearEquiv
  let : NumberField E := NumberField.of_module_finite ℚ E
  let B := A.map e.toEquiv.toEmbedding
  have ht : D113.Tuple B := by
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact map_isIntegral_int e (hint a ha)
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact (map_ne_zero e).mpr (hn a ha)
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨r,hr⟩ := hs a ha b hb (fun he => hxy (congrArg e he))
      exact ⟨e r,by rw [← map_pow,hr,map_add,map_mul,map_one];rfl⟩
  rw [e.toLinearEquiv.finrank_eq,← Finset.card_map (f:=e.toEquiv.toEmbedding) (s:=A)]
  exact ht.uniform_bound

/-- The bound obtained before comparison with the original estimate. -/
theorem bound_in_integers (A : Finset (𝓞 K))
    (hn : ∀ x ∈ A, x ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = (x:K)*(y:K)+1) :
    A.card ≤ D113.uniform (Module.finrank ℚ K) := by
  let f : 𝓞 K ↪ K := ⟨fun x => x.val,Subtype.val_injective⟩
  rw [← Finset.card_map (f:=f) (s:=A)]
  apply bound_in_field
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact fun he => hn a ha (Subtype.ext he)
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact hs a ha b hb (fun h => hxy (congrArg f h))

/-- Theorem 1.1 with the constant C_d of the paper. -/
theorem problem_1_13 (A : Finset (𝓞 K))
    (hn : ∀ x ∈ A, x ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = (x:K)*(y:K)+1) :
    A.card ≤ D113.C (Module.finrank ℚ K) :=
  (bound_in_integers A hn hs).trans (D113.uniform_le_C Module.finrank_pos)

/-- One bound for all number fields of a given degree. -/
theorem uniform_degree (d : ℕ) :
    ∃ n : ℕ, ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = d →
      ∀ A : Finset (𝓞 K), (∀ x ∈ A, x ≠ 0) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ r : K, r^2 = (x:K)*(y:K)+1) → A.card ≤ n := by
  refine ⟨D113.C d,?_⟩
  intro K _ _ hd A hn hs
  rw [←hd]
  exact problem_1_13 A hn hs

end Dujella
