import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Capacities are partial sums of a decreasing sequence. The translated coordinates have their origin at the minimum vector. -/
noncomputable section
namespace HLTV
open Finset
open scoped Classical
variable {n : ℕ}

def cap (a : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, a i

@[simp] lemma cap_zero (a : ℕ → ℕ) : cap a 0 = 0 := by simp [cap]
lemma cap_succ (a : ℕ → ℕ) (k : ℕ) : cap a (k+1) = cap a k + a k :=
  sum_range_succ _ _

lemma cap_mono (a : ℕ → ℕ) : Monotone (cap a) :=
  monotone_nat_of_le_succ (fun i => by rw [cap_succ];omega)

lemma cap_inc {a : ℕ → ℕ} (ha : Antitone a) (t : ℕ) {k m r : ℕ}
    (hr : t*a k ≤ r) (h : k ≤ m) :
    t*cap a m ≤ t*cap a k + (m-k)*r := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [cap_succ,Nat.mul_add,show m+1-k=m-k+1 by omega,Nat.add_mul,one_mul]
    have he := (Nat.mul_le_mul_left t (ha h)).trans hr
    omega

def supp (x : Fin n → ℕ) := univ.filter fun i => x i ≠ 0
def mass (x : Fin n → ℕ) := ∑ i, x i
def Good (a : ℕ → ℕ) (t : ℕ) (x : Fin n → ℕ) :=
  ∀ s : Finset (Fin n), ∑ i ∈ s, x i ≤ t*cap a s.card

variable {a : ℕ → ℕ} {t : ℕ} {x y : Fin n → ℕ} {s u : Finset (Fin n)}

@[simp] lemma mem_supp {i : Fin n} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

lemma mass_on (hs : supp x ⊆ s) : ∑ i ∈ s, x i = mass x := by
  apply sum_subset (subset_univ s)
  intro i _ hi
  exact by_contra fun hn => hi (hs (mem_supp.mpr hn))

lemma good_of_supported (hs : supp x ⊆ s)
    (h : ∀ u ⊆ s, ∑ i ∈ u, x i ≤ t*cap a u.card) : Good a t x := by
  intro u
  have he : ∑ i ∈ u ∩ s, x i = ∑ i ∈ u, x i := by
    apply sum_subset inter_subset_left
    intro i hi hn
    exact by_contra fun hx => hn (mem_inter.mpr ⟨hi,hs (mem_supp.mpr hx)⟩)
  rw [←he]
  exact (h _ inter_subset_right).trans
    (Nat.mul_le_mul_left _ (cap_mono a (card_le_card inter_subset_left)))

lemma Good.mono (h : Good a t x) (he : ∀ i, y i ≤ x i) : Good a t y :=
  fun s => (sum_le_sum (fun i _ => he i)).trans (h s)

def grid (a : ℕ → ℕ) (t n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ => range (t*cap a n + 2))

@[simp] lemma mem_grid : x ∈ grid a t n ↔ ∀ i, x i < t*cap a n+2 := by
  simp only [grid,Fintype.mem_piFinset,mem_range]

lemma Good.limit (h : Good a t x) (i : Fin n) : x i ≤ t*cap a n := by
  have he := h univ
  rw [card_univ,Fintype.card_fin] at he
  exact (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he

def points (a : ℕ → ℕ) (t : ℕ) (s : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  (grid a t n).filter fun x => supp x ⊆ s ∧ Good a t x

lemma mem_points : x ∈ points a t s ↔ supp x ⊆ s ∧ Good a t x := by
  rw [points,mem_filter,and_iff_right_iff_imp]
  exact fun h => mem_grid.mpr fun i => by have := h.2.limit i;omega

def up (x : Fin n → ℕ) (u : Finset (Fin n)) := fun i => x i + if i ∈ u then 1 else 0
def down (x : Fin n → ℕ) (u : Finset (Fin n)) := fun i => x i - if i ∈ u then 1 else 0

lemma down_up (x : Fin n → ℕ) (u : Finset (Fin n)) : down (up x u) u = x := by
  ext i
  simp [up,down]

lemma up_down (h : u ⊆ supp x) : up (down x u) u = x := by
  ext i
  by_cases hi : i ∈ u
  · have hn := mem_supp.mp (h hi)
    simp [up,down,hi];omega
  · simp [up,down,hi]

lemma supp_up (x : Fin n → ℕ) (u : Finset (Fin n)) : supp (up x u) = supp x ∪ u := by
  ext i
  by_cases hi : i ∈ u <;> simp [up,hi]

lemma supp_down (x : Fin n → ℕ) (u : Finset (Fin n)) : supp (down x u) ⊆ supp x := by
  intro i hi
  rw [mem_supp,down] at hi
  rw [mem_supp]
  omega

lemma mass_up (x : Fin n → ℕ) (u : Finset (Fin n)) : mass (up x u) = mass x + u.card := by
  simp [mass,up,sum_add_distrib,←sum_filter]

end HLTV
