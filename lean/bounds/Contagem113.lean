import Classes113
import Pequenos113

/-! Summing the contributions of the height intervals gives the uniform bound. -/
noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {A : Finset K}

def uniform (d : ℕ) := low d + layer d * ranges d

lemma Tuple.positive_level (h : Tuple A) {n : ℕ} (hn : n ≠ 0) (he : ∀ x ∈ A, level x=n) :
    A.card ≤ layer (deg K) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  apply h.layer_count (threshold_one K m)
  intro x hx
  have hx' := he _ hx
  have hf := at_level (h.int _ hx)
  rw [hx',show threshold K (m+1)=2*threshold K m by unfold threshold;rw [pow_succ];ring] at hf
  exact ⟨fun ha => by have := level_le ha;omega,hf⟩

theorem Tuple.uniform_bound (h : Tuple A) : A.card ≤ uniform (deg K) := by
  let B := A.filter fun x => level x ≠ 0
  have hl : (A.filter fun x => level x = 0).card ≤ low (deg K) := by
    apply first_range
    intro x hx
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    rw [←he]
    exact at_level (h.int _ hm)
  have hb : Tuple B := h.subset (filter_subset _ _)
  have hp : B.card ≤ layer (deg K)*ranges (deg K) := by
    refine (card_le_mul_card_image (f:=level) B (layer (deg K)) ?_).trans
      (Nat.mul_le_mul_left _ hb.levels)
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact (hb.subset (filter_subset _ _)).positive_level (mem_filter.mp hx).2
      (fun y hy => (mem_filter.mp hy).2)
  rw [←card_filter_add_card_filter_not (s:=A) (fun x => level x=0)]
  exact Nat.add_le_add hl hp

end D113
