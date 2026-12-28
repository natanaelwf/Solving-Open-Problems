import Mathlib.Algebra.BigOperators.Ring.Finset
import Diferencas
import Newton

/-! Two identities for binomial moments. -/
noncomputable section
namespace HLTV
open Finset
open scoped Classical
variable {n : ℕ} {a : ℕ → ℕ} {t : ℕ} {s u : Finset (Fin n)}

def moment (a : ℕ → ℕ) (t : ℕ) (s : Finset (Fin n)) (j : ℕ) : ℤ :=
  ∑ z ∈ (grid a t n).filter (fun z => supp z = s), delta a t z * w j (mass z)

private def window (a : ℕ → ℕ) (t : ℕ) (s u : Finset (Fin n)) :=
  (grid a t n).filter fun z =>
    supp z ⊆ s ∧ u ⊆ supp z ∧ Good a t (down z u)

private lemma window_sum (a : ℕ → ℕ) (t j : ℕ) (hu : u ⊆ s) :
    ∑ x ∈ points a t s, (-1:ℤ)^u.card * w j (mass x + u.card) =
    ∑ z ∈ window a t s u, (-1:ℤ)^u.card * w j (mass z) := by
  apply sum_bij' (fun x _ => up x u) (fun z _ => down z u)
  · intro x hx
    obtain ⟨hs,hg⟩ := mem_points.mp hx
    rw [window,mem_filter,supp_up,down_up]
    refine ⟨mem_grid.mpr ?_,union_subset hs hu,subset_union_right,hg⟩
    intro i
    have := hg.limit i
    unfold up
    split <;> omega
  · intro z hz
    obtain ⟨_,hs,_,hg⟩ := mem_filter.mp hz
    exact mem_points.mpr ⟨(supp_down z _).trans hs,hg⟩
  · exact fun x _ => down_up _ _
  · exact fun z hz => up_down (mem_filter.mp hz).2.2.1
  · intro x _
    rw [mass_up]

private lemma window_delta (a : ℕ → ℕ) (t j : ℕ) (s : Finset (Fin n)) (z : Fin n → ℕ) :
    ∑ u ∈ s.powerset, (if supp z ⊆ s ∧ u ⊆ supp z ∧ Good a t (down z u)
        then (-1:ℤ)^u.card * w j (mass z) else 0) =
    if supp z ⊆ s then delta a t z * w j (mass z) else 0 := by
  by_cases hs : supp z ⊆ s
  · have he : s.powerset.filter (fun u => u ⊆ supp z) = (supp z).powerset := by
      ext u
      simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
      exact fun h => h.trans hs
    simp only [hs,true_and,↓reduceIte,delta,sum_mul,ite_mul,zero_mul]
    rw [←he,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases hu : u ⊆ supp z <;> simp [hu]
  · simp [hs]

theorem moment_subsets (a : ℕ → ℕ) (t : ℕ) (s : Finset (Fin n)) (j : ℕ)
    (hj : j ≤ s.card) :
    ∑ v ∈ s.powerset, moment a t v j =
      if j = s.card then ((points a t s).card : ℤ) else 0 := by
  calc
    _ = ∑ z ∈ grid a t n, if supp z ⊆ s then delta a t z * w j (mass z) else 0 := by
      simp only [moment,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp [sum_ite_eq,mem_powerset]
    _ = ∑ u ∈ s.powerset, ∑ z ∈ window a t s u, (-1:ℤ)^u.card * w j (mass z) := by
      simp only [window,sum_filter]
      rw [sum_comm (s:=s.powerset)]
      exact sum_congr rfl fun z _ => (window_delta _ _ _ _ _).symm
    _ = ∑ u ∈ s.powerset, ∑ x ∈ points a t s, (-1:ℤ)^u.card * w j (mass x + u.card) :=
      sum_congr rfl fun u hu => (window_sum _ _ _ (mem_powerset.mp hu)).symm
    _ = _ := by
      rw [sum_comm]
      simp_rw [w_alternating s _ j hj]
      split <;> simp

lemma moment_empty (a : ℕ → ℕ) (t j : ℕ) :
    moment a t (∅ : Finset (Fin n)) j = 1 := by
  have he : (grid a t n).filter (fun z => supp z = ∅) = {fun _ => 0} := by
    ext z
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      ext i
      exact by_contra fun hn => notMem_empty i (h ▸ (mem_supp.mpr hn : i ∈ supp z))
    · rintro rfl
      refine ⟨mem_grid.mpr (fun i => by simp),?_⟩
      ext i
      simp
  have hg : Good a t (fun _ : Fin n => 0) := by intro s;simp
  have hs : supp (fun _ : Fin n => 0) = ∅ := by ext;simp
  have hdown : down (fun _ : Fin n => 0) ∅ = (fun _ => 0) := by ext;simp [down]
  simp [moment,he,delta,hs,hdown,mass,hg]

theorem moment_boundary (ha : Antitone a) (t : ℕ) (s : Finset (Fin n)) (j : ℕ)
    (hs : 0 < s.card) (hj : s.card ≤ j) :
    conv (t*cap a s.card) j (moment a t s) = 0 := by
  simp only [conv,moment,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro z hz
  have he := (mem_filter.mp hz).2
  subst s
  by_cases hd : delta a t z = 0
  · simp [hd]
  have hl : t * cap a (supp z).card < mass z :=
    lt_of_not_ge fun h => hd (delta_low ha (card_pos.mp hs) h)
  have hh : mass z ≤ t * cap a (supp z).card + (supp z).card :=
    le_of_not_gt fun h => hd (delta_high h)
  let b := t*cap a (supp z).card
  let m := mass z - b
  have hm : mass z = b + m := by unfold m b;omega
  have hw : w j m = 0 := w_vanish (by omega) (by omega)
  calc
    _ = delta a t z * conv b j (fun i => w i (b+m)) := by
      rw [conv,mul_sum,←hm]
      apply sum_congr rfl
      intro i _
      unfold b;ring
    _ = 0 := by rw [conv_w,hw,mul_zero]

end HLTV
