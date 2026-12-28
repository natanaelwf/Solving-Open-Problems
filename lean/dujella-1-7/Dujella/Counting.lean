import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

/-! Counting by injections and by fibres. -/
noncomputable section
namespace D17
open Set
variable {α β : Type} {s t : Set α} {u : Set β}

def size (s : Set α) : ℝ := s.ncard

theorem size_nn (s : Set α) : 0 ≤ size s := Nat.cast_nonneg _
theorem size_pos (fs : s.Finite) (h : s.Nonempty) : 0 < size s :=
  Nat.cast_pos.mpr ((Set.ncard_pos fs).mpr h)
@[simp] theorem size_empty : size (∅ : Set α) = 0 := by simp [size]
@[simp] theorem size_finset (s : Finset α) : size (s : Set α) = (s.card : ℝ) := by simp [size]
@[simp] theorem size_prod (s : Set α) (u : Set β) : size (s ×ˢ u) = size s * size u := by
  simp [size,Set.ncard,Set.encard,ENat.card_congr (Equiv.Set.prod s u),ENat.toNat_mul]
theorem size_le (ht : t.Finite) (h : s ⊆ t) : size s ≤ size t :=
  Nat.cast_le.mpr (ncard_le_ncard h ht)
theorem size_union_le (s t : Set α) : size (s ∪ t) ≤ size s + size t := by
  unfold size
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (ncard_union_le _ _)
theorem size_union (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t) :
    size (s ∪ t) = size s + size t := by
  simp only [size,ncard_union_eq hd hs ht,Nat.cast_add]

theorem size_inj (hu : u.Finite) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ u) (hi : InjOn f s) : size s ≤ size u :=
  Nat.cast_le.mpr (ncard_le_ncard_of_injOn f hf hi hu)

theorem fin_inj (hu : u.Finite) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ u) (hi : InjOn f s) : s.Finite :=
  (hu.subset (image_subset_iff.mpr hf)).of_finite_image hi

theorem size_bij (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ u) (hi : InjOn f s) (ho : ∀ y ∈ u, ∃ x ∈ s, f x = y) :
    size s = size u := by
  unfold size
  rw [ncard_congr (s:=s) (t:=u) (fun x _ => f x) hf (fun _ _ ha hb => hi ha hb) (fun y hy => by
    obtain ⟨x,hx,he⟩ := ho y hy
    exact ⟨x,hx,he⟩)]

theorem size_image (f : α → β) (h : InjOn f s) : size (f '' s) = size s := by
  rw [size,size,ncard_image_of_injOn h]

theorem size_fibers (hs : s.Finite) (f : α → β) (U : Finset β)
    (h : ∀ x ∈ s, f x ∈ U) :
    size s = ∑ y ∈ U, size {x ∈ s | f x = y} := by
  classical
  have hh : Set.MapsTo f (hs.toFinset : Set α) (U : Set β) := by
    intro x hx
    exact h x (by simpa using hx)
  unfold size
  rw [ncard_eq_toFinset_card _ hs,Finset.card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : {x ∈ s | f x = y} = ↑(hs.toFinset.filter (fun x => f x = y)) := by
    ext x
    simp
  rw [he,ncard_coe_Finset]

theorem fiber_le (hs : s.Finite) (f : α → β) (hu : u.Finite)
    (h : ∀ x ∈ s, f x ∈ u) {C : ℝ}
    (hb : ∀ y ∈ u, size {x ∈ s | f x = y} ≤ C) : size s ≤ size u * C := by
  rw [size_fibers hs f hu.toFinset (fun x hx => by simpa using h x hx)]
  refine (Finset.sum_le_sum fun y hy => hb y (by simpa using hy)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,size,ncard_eq_toFinset_card _ hu]

theorem size_filter (hs : s.Finite) (P : α → Prop) [DecidablePred P] :
    size {x ∈ s | P x} = ∑ x ∈ hs.toFinset, if P x then (1:ℝ) else 0 := by
  have he : {x ∈ s | P x} = ↑(hs.toFinset.filter P) := by ext x; simp
  rw [he,size_finset,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem size_split (hs : s.Finite) (P : α → Prop) :
    size s = size {x ∈ s | P x} + size {x ∈ s | ¬P x} := by
  have he : {x ∈ s | P x} ∪ {x ∈ s | ¬P x} = s := by ext; simp; tauto
  have h1 : {x ∈ s | P x}.Finite := hs.subset fun _ h => h.1
  have h2 : {x ∈ s | ¬ P x}.Finite := hs.subset fun _ h => h.1
  rw [← size_union h1 h2 (Set.disjoint_left.mpr fun _ h k => k.2 h.2),he]

theorem size_Icc (n : ℕ) : size (Set.Icc 1 n) = (n : ℝ) := by
  have he : Set.Icc 1 n = ↑(Finset.Icc 1 n) := by ext; simp
  rw [he,size_finset,Nat.card_Icc]
  simp

theorem size_Iio (n : ℕ) : size (Set.Iio n) = (n : ℝ) := by
  have he : Set.Iio n = ↑(Finset.range n) := by ext; simp
  rw [he,size_finset,Finset.card_range]

theorem size_pair (hs : s.Finite) (P : α → β → Prop) (hf : ∀ a ∈ s, {b | P a b}.Finite) :
    size {z : α × β | z.1 ∈ s ∧ P z.1 z.2} =
      ∑ a ∈ hs.toFinset, size {b | P a b} := by
  have ht : {z : α × β | z.1 ∈ s ∧ P z.1 z.2}.Finite := by
    apply (hs.prod (hs.biUnion (t:=fun a => {b | P a b}) hf)).subset
    exact fun z hz => ⟨hz.1,Set.mem_biUnion hz.1 hz.2⟩
  rw [size_fibers ht Prod.fst hs.toFinset (fun z hz => hs.mem_toFinset.mpr hz.1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine size_bij Prod.snd ?_ ?_ ?_
  · rintro ⟨x,y⟩ ⟨⟨_,hp⟩,rfl⟩
    exact hp
  · intro x hx y hy he
    exact Prod.ext (hx.2.trans hy.2.symm) he
  · exact fun b hb => ⟨(a,b),⟨⟨hs.mem_toFinset.mp ha,hb⟩,rfl⟩,rfl⟩
end D17
