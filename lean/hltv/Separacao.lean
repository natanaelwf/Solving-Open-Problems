import Poliedro
import Mathlib.Analysis.LocallyConvex.Separation

/-! Maximizing each linear functional gives the reverse inclusion. -/
noncomputable section
namespace HLTV
open Finset
variable {b : List ℕ} {n : ℕ}

private lemma expand_linear (f : (Fin n → ℝ) →L[ℝ] ℝ) (y : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    f y = (∑ i, f (Pi.single (σ i) 1) * (y (σ i)-1)) + ∑ i, f (Pi.single (σ i) 1) := by
  have he : y = ∑ i, y (σ i) • (Pi.single (σ i) 1 : Fin n → ℝ) := by
    rw [Equiv.sum_comp σ (fun i => y i • (Pi.single i 1 : Fin n → ℝ))]
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f y = f (∑ i, y (σ i) • (Pi.single (σ i) 1 : Fin n → ℝ)) := congrArg f he
    _ = _ := by
      rw [map_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul];ring

theorem maximize (hb : Positive b) {y : Fin b.length → ℝ} (hy : y ∈ region b)
    (f : (Fin b.length → ℝ) →L[ℝ] ℝ) :
    ∃ x ∈ generators b, f y ≤ f x := by
  let c (i : Fin b.length) := f (Pi.single i 1)
  let σ := Tuple.sort (fun i => -c i)
  have ha : Antitone (c ∘ σ) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -c i) hij)
  let p (i : Fin b.length) := max (c (σ i)) 0
  have hp : Antitone p := fun _ _ hij => max_le_max (ha hij) le_rfl
  let v (i : Fin b.length) := if 0 ≤ c (σ i) then profile b i + 1 else 1
  let β := v ∘ σ.symm
  have he (i : Fin b.length) : β (σ i) = v i := by simp [β]
  have hv : Parking b β := by
    apply (parking_reverse hb _).mpr
    constructor
    · intro i
      simp only [β,Function.comp_apply,v]
      split <;> omega
    refine ⟨σ,?_,?_⟩
    · intro i j hij
      simp only [Function.comp_apply,he,v]
      have hd : c (σ j) ≤ c (σ i) := ha hij
      by_cases hj : 0 ≤ c (σ j)
      · rw [ite_eq_left hj,ite_eq_left (hj.trans hd)]
        exact Nat.add_le_add_right (profile_anti b hij) _
      · rw [ite_eq_right hj]
        split <;> omega
    · intro i
      rw [he]
      unfold v
      split <;> omega
  refine ⟨realVec β,⟨β,hv,rfl⟩,?_⟩
  rw [expand_linear f y σ,expand_linear f (realVec β) σ]
  apply add_le_add_left
  calc
    _ ≤ ∑ i, p i * (y (σ i) - 1) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (le_max_left (c (σ i)) 0) (sub_nonneg.mpr (hy.1 _))
    _ ≤ ∑ i, p i * (profile b i:ℝ) :=
      weighted_bound p (fun i => y (σ i) - 1) (fun i => (profile b i:ℝ))
        hp (fun _ => le_max_right _ _) (prefix_bound hy σ)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      change p i * (profile b i:ℝ) = c (σ i) * ((β (σ i):ℝ) - 1)
      rw [he]
      by_cases hc : 0 ≤ c (σ i)
      · simp [v,p,hc]
      · simp [v,p,hc,max_eq_right (le_of_not_ge hc)]

theorem polytope_eq_region (hb : Positive b) : polytope b = region b := by
  apply Set.Subset.antisymm (polytope_subset hb)
  intro y hy
  by_contra hn
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (generators b))
    ((generators_finite b).isCompact_convexHull ℝ).isClosed hn
  obtain ⟨x,hx,hxy⟩ := maximize hb hy f
  exact (lt_irrefl u) (hu.trans_le (hxy.trans (hf x (subset_convexHull ℝ _ hx)).le))

end HLTV
