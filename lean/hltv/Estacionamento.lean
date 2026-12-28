import Capacidades
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Sort

/-! The list b is in the order of the problem. Fin indices start at zero. -/
namespace HLTV
open Finset
variable {n : ℕ} {b : List ℕ}

def Positive (b : List ℕ) := ∀ r ∈ b, 0 < r

def profile (b : List ℕ) (i : ℕ) := (b.take (b.length - i)).sum - 1

lemma prefix_mono (b : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (b.take i).sum ≤ (b.take j).sum := by
  have hs : (b.take i).Sublist (b.take j) := by
    simpa [List.take_take, min_eq_left h, min_eq_right h] using List.take_sublist i (b.take j)
  exact hs.sum_le_sum (fun x _ => Nat.zero_le x)

lemma profile_anti (b : List ℕ) : Antitone (profile b) :=
  fun _ _ h => Nat.sub_le_sub_right (prefix_mono b (Nat.sub_le_sub_left h _)) _

lemma profile_add (hb : Positive b) (i : Fin b.length) :
    profile b i + 1 = (b.take (b.length - i.val)).sum := by
  have hpos : 0 < (b.take (b.length - i.val)).sum := by
    apply List.sum_pos
    · intro r hr
      exact hb r (List.mem_of_mem_take hr)
    · intro he
      have ht := congrArg List.length he
      simp only [List.length_take,List.length_nil] at ht
      omega
  exact Nat.sub_add_cancel hpos

/-- The increasing rearrangement is bounded by the partial sums of b. -/
def Parking (b : List ℕ) (β : Fin b.length → ℕ) : Prop :=
  (∀ i, 1 ≤ β i) ∧ ∃ σ : Equiv.Perm (Fin b.length),
    Monotone (β ∘ σ) ∧ ∀ i, β (σ i) ≤ (b.take (i.val+1)).sum

lemma parking_reverse (hb : Positive b) (β : Fin b.length → ℕ) :
    Parking b β ↔ (∀ i, 1 ≤ β i) ∧ ∃ σ : Equiv.Perm (Fin b.length),
      Antitone (β ∘ σ) ∧ ∀ i, β (σ i) ≤ profile b i + 1 := by
  constructor
  · rintro ⟨hp,σ,hσ,he⟩
    refine ⟨hp,Fin.revPerm.trans σ,?_,?_⟩
    · intro i j hij
      exact hσ (show j.rev ≤ i.rev by simp [hij])
    · intro i
      rw [profile_add hb]
      have hh := he i.rev
      rw [show i.rev.val+1 = b.length-i.val by simp [Fin.rev];omega] at hh
      exact hh
  · rintro ⟨hp,σ,hσ,he⟩
    refine ⟨hp,Fin.revPerm.trans σ,?_,?_⟩
    · intro i j hij
      exact hσ (show j.rev ≤ i.rev by simp [hij])
    · intro i
      have hh := he i.rev
      rw [profile_add hb,show b.length-i.rev.val = i.val+1 by simp [Fin.rev];omega] at hh
      exact hh

private lemma emb_bound {k : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (e i).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact (Nat.succ_le_succ (ih (by omega))).trans (e.strictMono (show
      (⟨i,by omega⟩ : Fin k) < ⟨i+1,hi⟩ from Nat.lt_succ_self i))

lemma subset_cap {a : ℕ → ℕ} (ha : Antitone a) (s : Finset (Fin n)) :
    ∑ i ∈ s, a i.val ≤ cap a s.card := by
  have he := sum_map (univ : Finset (Fin s.card)) (s.orderEmbOfFin rfl).toEmbedding
    (fun i => a i.val)
  rw [map_orderEmbOfFin_univ] at he
  rw [he,cap,←Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun i _ => ha (emb_bound _ i)

theorem parking_cap (hb : Positive b) {β : Fin b.length → ℕ} (hp : Parking b β)
    (s : Finset (Fin b.length)) :
    ∑ i ∈ s, (β i - 1) ≤ cap (profile b) s.card := by
  obtain ⟨_,σ,_,h⟩ := (parking_reverse hb _).mp hp
  let v := s.map σ.symm.toEmbedding
  have he : ∑ i ∈ v, (β (σ i) - 1) = ∑ i ∈ s, (β i - 1) := by simp [v]
  rw [←he, show s.card = v.card by simp [v]]
  exact (sum_le_sum (fun i _ => Nat.sub_le_iff_le_add.mpr (h i))).trans
    (subset_cap (profile_anti b) v)

end HLTV
