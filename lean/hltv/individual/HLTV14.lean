import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Counterexample to Conjecture 8.1 of Hill, Luo, Trinh and Vindas-Meléndez. Single-file proof in Lean 4.34.1 with Mathlib. See direct_disproof, family_disproof and thresholds. -/

/-! ## Capacities -/
/-! Capacities are partial sums of a decreasing sequence. The translated coordinates have their origin at the minimum vector. -/
noncomputable section Capacidades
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
  simp [mass,up,sum_add_distrib]

end HLTV
end Capacidades

/-! ## Mixed differences -/
/-! Mixed differences of the feasibility indicator. -/
noncomputable section Diferencas
namespace HLTV
open Finset
open scoped Classical
variable {n : ℕ} {a : ℕ → ℕ} {t : ℕ} {z : Fin n → ℕ} {u : Finset (Fin n)}

def delta (a : ℕ → ℕ) (t : ℕ) (z : Fin n → ℕ) : ℤ :=
  ∑ u ∈ (supp z).powerset, if Good a t (down z u) then (-1:ℤ)^u.card else 0

lemma low_pair (ha : Antitone a) (hl : mass z ≤ t*cap a (supp z).card)
    {i : Fin n} (hmin : ∀ j ∈ supp z, z i ≤ z j) (hi : i ∉ u) :
    Good a t (down z u) ↔ Good a t (down z (insert i u)) := by
  constructor
  · intro h
    apply h.mono
    intro j
    by_cases he : j = i
    · subst j; simp [down,hi]
    · simp [down,he]
  intro h
  apply good_of_supported (supp_down z u)
  intro v hv
  by_cases hiv : i ∈ v
  · by_cases hsmall : z i ≤ t*a (v.erase i).card
    · have he : ∑ j ∈ v.erase i, down z u j =
          ∑ j ∈ v.erase i, down z (insert i u) j := by
        apply sum_congr rfl
        intro j hj
        simp [down,(mem_erase.mp hj).1]
      rw [←sum_erase_add _ _ hiv, he, ←card_erase_add_one hiv,cap_succ,Nat.mul_add]
      exact Nat.add_le_add (h _) (by simpa [down,hi] using hsmall)
    · have hv' := card_le_card hv
      have hh : t*a v.card ≤ z i := by
        have hc := card_le_card (erase_subset i v)
        exact (Nat.mul_le_mul_left _ (ha hc)).trans (by omega)
      have hb := cap_inc ha t hh hv'
      have hd : ((supp z).card - v.card)*z i ≤ ∑ j ∈ supp z \ v, z j := by
        rw [←card_sdiff_of_subset hv, ←Nat.nsmul_eq_mul, ←sum_const]
        exact sum_le_sum fun j hj => hmin j (mem_sdiff.mp hj).1
      have hs := sum_sdiff (f:=z) hv
      rw [mass_on (Subset.refl _)] at hs
      refine (sum_le_sum (s:=v) (f:=down z u) (g:=z) (fun j _ => Nat.sub_le _ _)).trans ?_
      omega
  · have he : ∑ j ∈ v, down z u j = ∑ j ∈ v, down z (insert i u) j := by
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ i := by rintro rfl;contradiction
      simp [down,hne]
    rw [he]
    exact h _

lemma delta_low (ha : Antitone a) (hk : (supp z).Nonempty)
    (hl : mass z ≤ t*cap a (supp z).card) : delta a t z = 0 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (supp z) z hk
  unfold delta
  rw [←insert_erase hi, sum_powerset_insert (notMem_erase _ _), ←sum_add_distrib]
  apply sum_eq_zero
  intro u hu
  have hn : i ∉ u := fun h => notMem_erase _ _ (mem_powerset.mp hu h)
  rw [←low_pair ha hl hmin hn,card_insert_of_notMem hn,pow_succ]
  split <;> ring

lemma delta_high (hh : t*cap a (supp z).card + (supp z).card < mass z) :
    delta a t z = 0 := by
  apply sum_eq_zero
  intro u hu
  apply ite_eq_right
  intro hg
  have hs := mem_powerset.mp hu
  have he := mass_up (down z u) u
  rw [up_down hs] at he
  have hm := hg (supp z)
  rw [mass_on (supp_down z u)] at hm
  have hc := card_le_card hs
  omega

end HLTV
end Diferencas

/-! ## Newton basis -/
/-! A binomial basis for the mixed differences. -/
noncomputable section Newton
namespace HLTV
open Finset

def w (j m : ℕ) : ℤ :=
  if m = 0 then 1 else (-1:ℤ)^j * (Nat.choose (m-1) j : ℤ)

@[simp] lemma w_zero (m : ℕ) : w 0 m = 1 := by simp [w]
@[simp] lemma w_at_zero (j : ℕ) : w j 0 = 1 := by simp [w]

lemma w_step (j m : ℕ) : w (j+1) (m+1) = w (j+1) m - w j m := by
  cases m with
  | zero => simp [w]
  | succ m =>
    simp only [w,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.choose_succ_succ,
      Nat.cast_add,pow_succ]
    ring

lemma w_vanish {j m : ℕ} (hm : 0 < m) (hj : m ≤ j) : w j m = 0 := by
  simp [w,hm.ne', Nat.choose_eq_zero_of_lt (show m-1 < j by omega)]

lemma w_alternating {n : ℕ} (s : Finset (Fin n)) (m j : ℕ) (hj : j ≤ s.card) :
    ∑ u ∈ s.powerset, (-1:ℤ)^u.card * w j (m+u.card) = if j = s.card then 1 else 0 := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have : j = 0 := by simpa using hj
    simp [this]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,←sum_add_distrib,card_insert_of_notMem hi]
    rw [card_insert_of_notMem hi] at hj
    cases j with
    | zero =>
      rw [ite_eq_right (Nat.succ_ne_zero _).symm]
      apply sum_eq_zero
      intro u hu
      have hn : i ∉ u := fun h => hi (mem_powerset.mp hu h)
      rw [card_insert_of_notMem hn,pow_succ,w_zero,w_zero]
      ring
    | succ j =>
      simp only [Nat.succ.injEq]
      rw [← ih j (by omega)]
      apply sum_congr rfl
      intro u hu
      have hn : i ∉ u := fun h => hi (mem_powerset.mp hu h)
      rw [card_insert_of_notMem hn,pow_succ,←Nat.add_assoc,w_step]; ring

def conv (b j : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (j+1), (Nat.multichoose b (j-i) : ℤ) * f i

def prev (f : ℕ → ℤ) (i : ℕ) := if i = 0 then 0 else f (i-1)

lemma conv_step (b j : ℕ) (f : ℕ → ℤ) :
    conv (b+1) j (fun i => f i - prev f i) = conv b j f := by
  simp only [conv,mul_sub,sum_sub_distrib]
  rw [sum_range_succ, sum_range_succ' (fun i => (_ : ℤ) * prev f i),sum_range_succ (n:=j)]
  simp only [prev,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,mul_zero,add_zero,
    Nat.sub_self,Nat.multichoose_zero_right,Nat.cast_one,one_mul]
  rw [add_sub_right_comm,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show j-i = (j-(i+1))+1 by omega,Nat.multichoose_succ_succ,Nat.cast_add]
  ring

lemma conv_w (b m j : ℕ) :
    conv b j (fun i => w i (b+m)) = w j m := by
  induction b with
  | zero =>
    rw [zero_add,conv,sum_range_succ]
    have hz : ∑ i ∈ range j, (Nat.multichoose 0 (j-i) : ℤ) * w i m = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [show j-i = j-i-1+1 by omega,Nat.multichoose_zero_succ]
      simp
    rw [hz, Nat.sub_self,Nat.multichoose_zero_right];simp
  | succ b ih =>
    rw [Nat.succ_add,←ih,←conv_step b]
    congr 1
    funext i
    cases i <;> simp [prev,w_step]

end HLTV
end Newton

/-! ## Counting -/
/-! Two identities for binomial moments. -/
noncomputable section Contagem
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
end Contagem

/-! ## Recurrence -/
/-! Symbolic interpolation. Multiplication by j! makes the j-th moment a polynomial with integral coefficients. -/
noncomputable section Recorrencia
namespace HLTV
open Finset Polynomial

def rise (A : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | m+1 => (C (A:ℤ)*X + C (m:ℤ))*rise A m

def F (a : ℕ → ℕ) (k j : ℕ) : ℤ[X] :=
  if k = 0 then C (j.factorial : ℤ)
  else if j < k then
    -∑ l ∈ range k, if _ : l < k then C (k.choose l : ℤ) * F a l j else 0
  else
    -∑ l ∈ range j, if _ : l < j then C (j.choose l : ℤ) * rise (cap a k) (j-l) * F a k l else 0
termination_by k+j
decreasing_by all_goals omega

lemma F_eq (a : ℕ → ℕ) (k j : ℕ) : F a k j =
  if k = 0 then C (j.factorial : ℤ)
  else if j < k then
    -∑ l ∈ range k, C (k.choose l : ℤ) * F a l j
  else
    -∑ l ∈ range j, C (j.choose l : ℤ) * rise (cap a k) (j-l) * F a k l
  := by
  rw [F]
  split
  · rfl
  split <;> congr 1 <;> apply sum_congr rfl <;> intro l hl <;> simp [mem_range.mp hl]

def scaled (a : ℕ → ℕ) (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C (n.choose k : ℤ)*F a k n

lemma eval_rise (A t m : ℕ) :
    eval (t:ℤ) (rise A m) = (m.factorial:ℤ) * (Nat.multichoose (t*A) m:ℤ) := by
  rw [Nat.multichoose_eq,←Nat.cast_mul,←Nat.ascFactorial_eq_factorial_mul_choose']
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    rw [rise,eval_mul,ih,eval_add,eval_C,eval_mul,eval_C,eval_X,Nat.ascFactorial_succ]
    push_cast
    ring

lemma degree_sum {α : Type} (s : Finset α) (p : α → ℤ[X]) (j : ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ j) : (∑ i ∈ s, p i).natDegree ≤ j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (natDegree_add_le _ _).trans (max_le (h _ (mem_insert_self ..))
      (ih (fun l hl => h l (mem_insert_of_mem hl))))

lemma degree_rise (A m : ℕ) : (rise A m).natDegree ≤ m := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    rw [rise,Nat.add_comm m 1]
    apply natDegree_mul_le.trans
    refine Nat.add_le_add ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ih
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp

lemma degree_F (a : ℕ → ℕ) (k j : ℕ) : (F a k j).natDegree ≤ j := by
  induction d : k+j using Nat.strong_induction_on generalizing k j with
  | h d ih =>
    rw [F_eq]
    split
    · simp
    split
    · rw [natDegree_neg]
      apply degree_sum
      intro l hl
      have := mem_range.mp hl
      exact (natDegree_C_mul_le _ _).trans (ih (l+j) (by omega) l j rfl)
    · rw [natDegree_neg]
      apply degree_sum
      intro l hl
      have := mem_range.mp hl
      have h1 := (natDegree_C_mul_le (j.choose l : ℤ) _).trans (degree_rise (cap a k) (j-l))
      have h2 := ih (k+l) (by omega) k l rfl
      exact natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans (by omega))

lemma degree_scaled (a : ℕ → ℕ) (n : ℕ) : (scaled a n).natDegree ≤ n := by
  apply degree_sum
  intro k _
  exact (natDegree_C_mul_le _ _).trans (degree_F _ _ _)

end HLTV
end Recorrencia

/-! ## Three coefficients -/
section Tripla
/-! Computation modulo X³, justified on the first three coordinates. -/
namespace HLTV
open Finset Polynomial

@[ext] structure Triple where
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace Triple

def const (c : ℤ) : Triple := ⟨c,0,0⟩
def plus (a b : Triple) : Triple := ⟨a.c+b.c,a.d+b.d,a.e+b.e⟩
def neg (a : Triple) : Triple := ⟨-a.c,-a.d,-a.e⟩
def scale (k : ℤ) (a : Triple) : Triple := ⟨k*a.c,k*a.d,k*a.e⟩
def times (a b : Triple) : Triple :=
  ⟨a.c*b.c,a.c*b.d+a.d*b.c,a.c*b.e+a.d*b.d+a.e*b.c⟩
def total (f : ℕ → Triple) : ℕ → Triple
  | 0 => const 0
  | n+1 => plus (total f n) (f n)

def rising (A : ℕ) : ℕ → Triple
  | 0 => const 1
  | n+1 => times ⟨n,A,0⟩ (rising A n)

noncomputable def trunc (P : ℤ[X]) : Triple := ⟨P.coeff 0,P.coeff 1,P.coeff 2⟩

lemma trunc_add (P Q : ℤ[X]) : trunc (P+Q) = plus (trunc P) (trunc Q) := by
  simp [trunc,plus]

lemma trunc_neg (P : ℤ[X]) : trunc (-P) = neg (trunc P) := by
  simp [trunc,neg]

lemma trunc_C (k : ℤ) : trunc (C k) = const k := by
  simp only [trunc,const,coeff_C];simp

lemma trunc_scale (k : ℤ) (P : ℤ[X]) : trunc (C k * P) = scale k (trunc P) := by
  simp [trunc,scale]

lemma trunc_times (P Q : ℤ[X]) : trunc (P*Q) = times (trunc P) (trunc Q) := by
  simp [trunc,times,coeff_mul,Finset.Nat.antidiagonal_succ,add_assoc]

lemma trunc_sum (f : ℕ → ℤ[X]) (n : ℕ) :
    trunc (∑ i ∈ range n, f i) = total (fun i => trunc (f i)) n := by
  induction n with
  | zero => simp [total,trunc,const]
  | succ n ih => rw [sum_range_succ,trunc_add,ih,total]

lemma total_congr {f g : ℕ → Triple} {n : ℕ} (h : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total];rw [ih (fun i hi => h i (by omega)),h n (by omega)]

lemma trunc_rise (A m : ℕ) : trunc (rise A m) = rising A m := by
  induction m with
  | zero => rw [rise,←C_1,trunc_C,rising]
  | succ m ih =>
    rw [rise,trunc_times,ih,rising,trunc_add,trunc_C,trunc_scale]
    simp [trunc,plus,scale,const,coeff_X]

end Triple
end HLTV
end Tripla

/-! ## Parking functions -/
section Estacionamento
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
end Estacionamento

/-! ## Integer calculation -/
section Calculo
/-! Finite row computation using integer arithmetic. -/
namespace HLTV
namespace Triple

def fill {α : Type} (z : α) (step : ℕ → (ℕ → α) → α) : ℕ → ℕ → α
  | 0 => fun _ => z
  | r+1 =>
    let old := fill z step r
    fun i => if i == r then step r old else old i

def bin (k l : ℕ) : ℤ :=
  ((k.factorial / (l.factorial * (k-l).factorial) : ℕ) : ℤ)

/-- For positive m the rising factorial has constant term zero. -/
def positiveProduct (A m : ℕ) (x : Triple) : Triple :=
  let y := rising A m
  ⟨0, y.d*x.c, y.d*x.d + y.e*x.c⟩

def row (n : ℕ) (A : ℕ → ℕ) (k : ℕ) (rows : ℕ → ℕ → Triple) : ℕ → Triple :=
  if k == 0 then fun j => const j.factorial
  else
    fill (const 0) (fun j prev =>
      if j < k then neg (total (fun l => scale (bin k l) (rows l j)) k)
      else neg (total (fun l => scale (bin j l) (positiveProduct (A k) (j-l) (prev l))) j))
      (n+1)

def result (n : ℕ) (A : ℕ → ℕ) : Triple :=
  let table := fill (fun _ => const 0) (row n A) (n+1)
  total (fun k => scale (bin n k) (table k n)) (n+1)

def partials (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partials a k + a k

def calculate (b : List ℕ) := result b.length (partials (profile b))

end Triple
end HLTV
end Calculo

/-! ## Correctness -/
section Correcao
/-! Agreement of the integer table with the symbolic recurrence. -/
namespace HLTV.Triple
open Polynomial Finset

lemma fill_spec {α : Type} (z : α) (step : ℕ → (ℕ → α) → α)
    (P : ℕ → α → Prop) (n : ℕ)
    (h : ∀ i < n, ∀ old : ℕ → α, (∀ j < i, P j (old j)) → P i (step i old)) :
    ∀ i < n, P i (fill z step n i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    intro i hi
    rw [fill]
    by_cases he : i = n
    · subst i
      simpa using h n hi _ hh
    · simpa [he] using hh i (by omega)

lemma bin_eq {k l : ℕ} (h : l ≤ k) : bin k l = (k.choose l:ℤ) := by
  rw [bin,Nat.choose_eq_factorial_div_factorial h]

lemma partials_eq (a : ℕ → ℕ) : partials a = cap a := by
  funext m
  induction m with
  | zero => simp [partials]
  | succ m ih => rw [partials,cap_succ,ih]

lemma rising_zero (A m : ℕ) (hm : 0 < m) : (rising A m).c = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [rising,times]
    | succ m => rw [rising];simp [times,ih (by omega)]

lemma positiveProduct_eq (A m : ℕ) (x : Triple) (hm : 0 < m) :
    positiveProduct A m x = times (rising A m) x := by
  simp [positiveProduct,times,rising_zero A m hm]

lemma row_spec (a : ℕ → ℕ) (n k : ℕ) (rows : ℕ → ℕ → Triple)
    (h : ∀ l < k, ∀ j < n+1, rows l j = trunc (F a l j)) :
    ∀ j < n+1, row n (cap a) k rows j = trunc (F a k j) := by
  unfold row
  by_cases hk : k = 0
  · subst k
    intro j _
    rw [F_eq]
    simp only [beq_self_eq_true,↓reduceIte,trunc_C]
  simp only [beq_iff_eq,hk,↓reduceIte]
  apply fill_spec _ _ (fun j x => x = trunc (F a k j))
  intro j hj prev hp
  rw [F_eq,ite_eq_right hk]
  by_cases hjk : j < k
  · rw [ite_eq_left hjk,ite_eq_left hjk,trunc_neg,trunc_sum]
    congr 1
    apply total_congr
    intro l hl
    rw [h l hl j hj,bin_eq hl.le,trunc_scale]
  · rw [ite_eq_right hjk,ite_eq_right hjk,trunc_neg,trunc_sum]
    congr 1
    apply total_congr
    intro l hl
    rw [positiveProduct_eq _ _ _ (by omega),hp l hl,bin_eq hl.le,mul_assoc,trunc_scale,trunc_times,trunc_rise]

theorem result_eq (a : ℕ → ℕ) (n : ℕ) :
    result n (cap a) = trunc (scaled a n) := by
  have h := fill_spec (fun _ => const 0) (row n (cap a))
    (fun k r => ∀ j < n+1, r j = trunc (F a k j)) (n+1) (fun k _ => row_spec a n k)
  rw [result,scaled,trunc_sum]
  apply total_congr
  intro k hk
  rw [h k hk n (by omega),bin_eq (by omega : k ≤ n),trunc_scale]

theorem calculate_eq (b : List ℕ) :
    calculate b = trunc (scaled (profile b) b.length) := by
  rw [calculate,partials_eq,result_eq]

end HLTV.Triple
end Correcao

/-! ## Polytope -/
/-! From the convex hull to inequalities indexed by subsets. -/
noncomputable section Poliedro
namespace HLTV
open Finset
variable {b : List ℕ} {n : ℕ}

def realVec (β : Fin n → ℕ) : Fin n → ℝ := fun i => (β i : ℝ)

def generators (b : List ℕ) := realVec '' {β | Parking b β}

def polytope (b : List ℕ) := convexHull ℝ (generators b)

def region (b : List ℕ) : Set (Fin b.length → ℝ) :=
  {y | (∀ i, 1 ≤ y i) ∧ ∀ s : Finset (Fin b.length),
    ∑ i ∈ s, (y i - 1) ≤ (cap (profile b) s.card : ℝ)}

lemma generators_finite (b : List ℕ) : (generators b).Finite := by
  apply Set.Finite.image
  refine (finite_toSet (Fintype.piFinset (fun _ : Fin b.length => range (b.sum+1)))).subset ?_
  rintro β ⟨_,σ,_,he⟩
  rw [mem_coe,Fintype.mem_piFinset]
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact mem_range.mpr (Nat.lt_succ_of_le ((he j).trans
    ((List.take_sublist _ b).sum_le_sum (fun _ _ => Nat.zero_le _))))

lemma region_convex (b : List ℕ) : Convex ℝ (region b) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ c d hc hd hcd
  constructor
  · intro i
    change 1 ≤ c*x i + d*y i
    simpa [hcd] using add_le_add (mul_le_mul_of_nonneg_left (hx i) hc)
      (mul_le_mul_of_nonneg_left (hy i) hd)
  · intro s
    have he (i : Fin b.length) :
        (c • x + d • y) i - 1 = c*(x i - 1) + d*(y i - 1) := by
      change c*x i + d*y i - 1 = _
      linarith
    simp_rw [he]
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hx' s) hc)
      (mul_le_mul_of_nonneg_left (hy' s) hd)).trans
    rw [←add_mul,hcd,one_mul]

theorem polytope_subset (hb : Positive b) : polytope b ⊆ region b := by
  apply convexHull_min _ (region_convex b)
  rintro _ ⟨β,hβ,rfl⟩
  change Parking b β at hβ
  constructor
  · intro i
    change 1 ≤ (β i:ℝ)
    exact_mod_cast hβ.1 i
  · intro s
    have h := Nat.cast_le (α:=ℝ) |>.mpr (parking_cap hb hβ s)
    rw [Nat.cast_sum] at h
    simpa only [Nat.cast_sub (hβ.1 _),Nat.cast_one,realVec] using h

/-- Finite Abel inequality for nonnegative decreasing weights. -/
lemma weighted_bound (p x y : Fin n → ℝ) (hp : Antitone p) (hn : ∀ i, 0 ≤ p i)
    (h : ∀ k (hk : k ≤ n),
      ∑ i : Fin k, x (Fin.castLE hk i) ≤ ∑ i : Fin k, y (Fin.castLE hk i)) :
    ∑ i, p i*x i ≤ ∑ i, p i*y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let q (i : Fin n) := p i.castSucc - p (Fin.last n)
    have hd (z : Fin (n+1) → ℝ) :
        ∑ i, p i * z i =
        ∑ i : Fin n, q i * z i.castSucc + p (Fin.last n) * ∑ i, z i := by
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc z,mul_add,mul_sum]
      simp only [q,sub_mul,sum_sub_distrib]
      ring
    rw [hd,hd]
    apply add_le_add
    · refine ih q (fun i => x i.castSucc) (fun i => y i.castSucc) ?_ ?_ ?_
      · exact fun i j hij => sub_le_sub (hp (Fin.castSucc_le_castSucc_iff.mpr hij)) le_rfl
      · exact fun i => sub_nonneg.mpr (hp (Fin.le_last _))
      · exact fun k hk => h k (Nat.le_succ_of_le hk)
    · exact mul_le_mul_of_nonneg_left (h (n+1) le_rfl) (hn _)

lemma prefix_bound {y : Fin b.length → ℝ} (hy : y ∈ region b)
    (σ : Equiv.Perm (Fin b.length)) (k : ℕ) (hk : k ≤ b.length) :
    ∑ i : Fin k, (y (σ (Fin.castLE hk i))-1) ≤
    ∑ i : Fin k, (profile b (Fin.castLE hk i) : ℝ) := by
  have h := hy.2 (univ.map ((Fin.castLEEmb hk).trans σ.toEmbedding))
  rw [sum_map,card_map,card_univ,Fintype.card_fin,cap,←Fin.sum_univ_eq_sum_range,Nat.cast_sum] at h
  exact h

end HLTV
end Poliedro

/-! ## Separation -/
/-! Maximizing each linear functional gives the reverse inclusion. -/
noncomputable section Separacao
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
end Separacao

/-! ## Lattice points -/
/-! Explicit bijection between lattice points of the dilate and the counted vectors, including t = 0. -/
noncomputable section Rede
namespace HLTV
open Finset
variable {b : List ℕ} {n t : ℕ}

def lattice (b : List ℕ) (t : ℕ) : Set (Fin b.length → ℤ) :=
  {z | ∃ y ∈ polytope b, ∀ i, (z i:ℝ) = (t:ℝ)*y i}

def count (b : List ℕ) (t : ℕ) := (lattice b t).ncard

def shift (t : ℕ) (x : Fin n → ℕ) : Fin n → ℤ := fun i => (t:ℤ) + (x i:ℤ)

lemma shift_injective (t : ℕ) : Function.Injective (shift (n:=n) t) := by
  intro x y h
  ext i
  simpa [shift] using congrFun h i

private lemma scale_sum {x : Fin n → ℕ} {y : Fin n → ℝ}
    (he : ∀ i, (x i:ℝ) = (t:ℝ)*(y i - 1)) (s : Finset (Fin n)) :
    ((∑ i ∈ s, x i : ℕ) : ℝ) = (t:ℝ) * ∑ i ∈ s, (y i - 1) := by
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => he i

private lemma point_to_lattice (hb : Positive b) {x : Fin b.length → ℕ}
    (hg : Good (profile b) t x) : shift t x ∈ lattice b t := by
  by_cases ht : t = 0
  · subst t
    refine ⟨fun _ => 1,?_,?_⟩
    · rw [polytope_eq_region hb]
      exact ⟨fun i => le_rfl,fun s => by simp⟩
    · intro i
      have hx := hg.limit i
      simp at hx
      simp [shift,hx]
  have hp : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  let y (i : Fin b.length) : ℝ := 1 + (x i:ℝ) / t
  have he (i) : (x i:ℝ) = (t:ℝ)*(y i-1) := by
    simp [y,mul_div_cancel₀ _ hp.ne']
  refine ⟨y,?_,?_⟩
  · rw [polytope_eq_region hb]
    refine ⟨fun i => le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hp.le),?_⟩
    intro s
    apply le_of_mul_le_mul_left _ hp
    rw [←scale_sum he]
    exact_mod_cast hg s
  · intro i
    simp only [shift,Int.cast_add,Int.cast_natCast]
    linarith [he i]

private lemma lattice_to_point (hb : Positive b) {z : Fin b.length → ℤ}
    (hz : z ∈ lattice b t) :
    ∃ x : Fin b.length → ℕ, Good (profile b) t x ∧ shift t x = z := by
  obtain ⟨y,hy,hz⟩ := hz
  rw [polytope_eq_region hb] at hy
  let x (i) := (z i - (t:ℤ)).toNat
  have hs : shift t x = z := by
    ext i
    have hl : (t:ℤ) ≤ z i := by
      have he : (t:ℝ) ≤ z i := by
        rw [hz i]
        exact le_mul_of_one_le_right (Nat.cast_nonneg t) (hy.1 i)
      exact_mod_cast he
    unfold shift x;omega
  have he (i) : (x i:ℝ) = (t:ℝ)*(y i-1) := by
    have h := hz i
    rw [←hs,shift] at h
    push_cast at h
    linarith
  refine ⟨x,?_,hs⟩
  intro s
  have hh := mul_le_mul_of_nonneg_left (hy.2 s) (Nat.cast_nonneg t)
  rw [←scale_sum he] at hh
  exact_mod_cast hh

theorem lattice_eq (hb : Positive b) (t : ℕ) :
    lattice b t = shift t '' (↑(points (profile b) t (univ : Finset (Fin b.length))) :
        Set (Fin b.length → ℕ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hg,hs⟩ := lattice_to_point hb hz
    exact ⟨x,mem_points.mpr ⟨subset_univ _,hg⟩,hs⟩
  · rintro ⟨x,hx,rfl⟩
    exact point_to_lattice hb (mem_points.mp hx).2

theorem lattice_finite (hb : Positive b) (t : ℕ) : (lattice b t).Finite := by
  rw [lattice_eq hb]
  exact (finite_toSet _).image _

theorem count_eq (hb : Positive b) (t : ℕ) :
    count b t = (points (profile b) t (univ : Finset (Fin b.length))).card := by
  rw [count,lattice_eq hb,Set.ncard_image_of_injective _ (shift_injective _),Set.ncard_coe_finset]

end HLTV
end Rede

/-! ## Evaluation -/
/-! The polynomial counts lattice points for every natural t. -/
noncomputable section Avaliacao
namespace HLTV
open Finset Polynomial
variable {a : ℕ → ℕ} {n : ℕ}

private lemma group_card (a : ℕ → ℕ) (t : ℕ) (s : Finset (Fin n)) (j l : ℕ)
    (h : ∀ v : Finset (Fin n), v.card = l →
       eval (t:ℤ) (F a l j) = (j.factorial:ℤ) * moment a t v j) :
    (s.card.choose l:ℤ) * eval (t:ℤ) (F a l j) =
      (j.factorial:ℤ) * ∑ v ∈ powersetCard l s, moment a t v j := by
  rw [←card_powersetCard,←Int.nsmul_eq_mul,←sum_const,mul_sum]
  exact sum_congr rfl fun v hv => h _ (mem_powersetCard.mp hv).2

private lemma factor_term (A j l t : ℕ) (hl : l ≤ j) (y : ℤ) :
    (j.choose l:ℤ) * eval (t:ℤ) (rise A (j-l)) * ((l.factorial:ℤ) * y) =
      (j.factorial:ℤ) * ((Nat.multichoose (t*A) (j-l):ℤ) * y) := by
  rw [eval_rise,←Nat.choose_mul_factorial_mul_factorial hl]
  push_cast
  ring

theorem eval_F (ha : Antitone a) (t : ℕ) (s : Finset (Fin n)) (j : ℕ) :
    eval (t:ℤ) (F a s.card j) = (j.factorial:ℤ) * moment a t s j := by
  induction d : s.card+j using Nat.strong_induction_on generalizing s j with
  | h d ih =>
    rw [F_eq]
    split
    next hs =>
      rw [card_eq_zero.mp hs,moment_empty,eval_C,mul_one]
    next hs =>
      split
      next hj =>
        have h := moment_subsets a t s j hj.le
        rw [ite_eq_right hj.ne,sum_powerset,sum_range_succ,powersetCard_self,sum_singleton] at h
        rw [eval_neg,eval_finsetSum]
        simp only [eval_mul,eval_C]
        have he : ∑ l ∈ range s.card, (s.card.choose l:ℤ)*eval (t:ℤ) (F a l j) =
            (j.factorial:ℤ)*∑ l ∈ range s.card, ∑ v ∈ powersetCard l s, moment a t v j := by
          rw [mul_sum]
          apply sum_congr rfl
          intro l hl
          have := mem_range.mp hl
          apply group_card
          intro v hv
          rw [←hv]
          exact ih _ (by omega) v j rfl
        rw [he,←mul_neg,neg_eq_of_add_eq_zero_right h]
      next hj =>
        have h := moment_boundary ha t s j (Nat.pos_of_ne_zero hs) (le_of_not_gt hj)
        rw [conv,sum_range_succ,Nat.sub_self,Nat.multichoose_zero_right,Nat.cast_one,one_mul] at h
        rw [eval_neg,eval_finsetSum,←neg_eq_of_add_eq_zero_right h,mul_neg,mul_sum]
        congr 1
        apply sum_congr rfl
        intro l hl
        have := mem_range.mp hl
        rw [eval_mul,eval_mul,eval_C,ih _ (by omega) s l rfl]
        exact factor_term _ _ _ _ this.le _

theorem eval_scaled (ha : Antitone a) (t n : ℕ) :
    eval (t:ℤ) (scaled a n) = (n.factorial:ℤ) * (points a t (univ : Finset (Fin n))).card := by
  have h := moment_subsets a t (univ : Finset (Fin n)) n (by simp)
  rw [sum_powerset,card_univ,Fintype.card_fin,ite_eq_left rfl] at h
  rw [scaled,eval_finsetSum,←h,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul,eval_C]
  have he := group_card a t (univ : Finset (Fin n)) n k (fun v hv => hv ▸ eval_F ha t v n)
  rwa [card_univ,Fintype.card_fin] at he

end HLTV
end Avaliacao

/-! ## Magic basis -/
/-! Triangular change of basis, including existence and uniqueness. -/
noncomputable section Magica
namespace HLTV
open Finset Polynomial
variable {K : Type} [CommRing K]

def magic (n : ℕ) (μ : ℕ → K) : K[X] :=
  ∑ i ∈ range (n+1), C (μ i) * (X^i * (1+X)^(n-i))

def mu (n : ℕ) (P : K[X]) (j : ℕ) : K :=
  P.coeff j - ∑ i ∈ range j, if _ : i < j then
    mu n P i * ((n-i).choose (j-i) : K) else 0
termination_by j

lemma mu_eq (n : ℕ) (P : K[X]) (j : ℕ) :
    mu n P j = P.coeff j - ∑ i ∈ range j, mu n P i * ((n-i).choose (j-i) : K) := by
  rw [mu]
  congr 1
  exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]

lemma magic_coeff (n : ℕ) (μ : ℕ → K) (j : ℕ) (hj : j ≤ n) :
    (magic n μ).coeff j =
      (∑ i ∈ range j, μ i * ((n-i).choose (j-i) : K)) + μ j := by
  simp only [magic,finsetSum_coeff,coeff_C_mul,coeff_X_pow_mul',coeff_one_add_X_pow]
  have h : range (j+1) ⊆ range (n+1) := range_mono (by omega)
  rw [←sum_subset h (by
    intro i hi hn
    have hh : ¬ i ≤ j := fun he => hn (mem_range.mpr (by omega))
    simp [hh]),sum_range_succ]
  simp only [le_refl,↓reduceIte,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [(mem_range.mp hi).le]

theorem magic_mu {n : ℕ} (P : K[X]) (hP : P.natDegree ≤ n) : magic n (mu n P) = P := by
  ext j
  by_cases hj : j ≤ n
  · rw [magic_coeff n _ _ hj,mu_eq n P j]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega),magic,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),coeff_one_add_X_pow,
    Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem mu_unique {n : ℕ} (P : K[X]) (μ : ℕ → K) (he : magic n μ = P)
    (j : ℕ) (hj : j ≤ n) : μ j = mu n P j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [mu_eq,←he,magic_coeff _ _ _ hj,he]
    have hs : ∑ i ∈ range j, μ i * ((n-i).choose (j-i) : K) =
        ∑ i ∈ range j, mu n P i * ((n-i).choose (j-i) : K) := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hj)]
    rw [hs]
    ring

theorem mu_two (n : ℕ) (P : K[X]) :
    mu n P 2 = P.coeff 2 - (P.coeff 0 * (n.choose 2:K) +
      (P.coeff 1 - P.coeff 0 * (n:K)) * ((n-1:ℕ):K)) := by
  rw [mu_eq, sum_range_succ,sum_range_succ,sum_range_zero,mu_eq n P 1,
    sum_range_succ,sum_range_zero,mu_eq n P 0,sum_range_zero]
  simp

end HLTV
end Magica

/-! ## Ehrhart polynomial -/
/-! Ehrhart polynomials over any field of characteristic zero. The conjecture is stated in terms of the geometric lattice count. -/
noncomputable section Ehrhart
namespace HLTV
open Finset Polynomial

def ehrhart (K : Type) [Field K] (b : List ℕ) : K[X] :=
  C ((b.length.factorial:K)⁻¹) *
    (scaled (profile b) b.length).map (Int.castRingHom K)

def MagicExpansion (b : List ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, (∑ i ∈ range (b.length+1), μ i * (t:ℝ)^i * (1+(t:ℝ))^(b.length-i)) = count b t

def MagicPositive (b : List ℕ) : Prop :=
  ∃ μ : ℕ → ℝ, (∀ i ≤ b.length, 0 ≤ μ i) ∧ MagicExpansion b μ

def Conjecture81 : Prop := ∀ b : List ℕ, 3 ≤ b.length → Positive b → MagicPositive b

variable {b : List ℕ} {K : Type} [Field K] [CharZero K]

theorem degree_ehrhart (K : Type) [Field K] (b : List ℕ) :
    (ehrhart K b).natDegree ≤ b.length :=
  (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (degree_scaled _ _))

theorem ehrhart_count (K : Type) [Field K] [CharZero K] (hb : Positive b) (t : ℕ) :
    eval (t:K) (ehrhart K b) = (count b t:K) := by
  have h := eval_map_apply (p:=scaled (profile b) b.length) (Int.castRingHom K) (t:ℤ)
  rw [eval_scaled (profile_anti b)] at h
  simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast] at h
  rw [ehrhart,eval_mul,eval_C,h,count_eq hb,inv_mul_cancel_left₀ (by
    exact_mod_cast b.length.factorial_ne_zero)]

theorem ehrhart_unique (hb : Positive b) (P : K[X])
    (hP : ∀ t : ℕ, eval (t:K) P = (count b t:K)) : P = ehrhart K b := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R:=K))).mono ?_
  rintro _ ⟨t,rfl⟩
  exact (hP t).trans (ehrhart_count K hb t).symm

theorem magic_iff (hb : Positive b) (μ : ℕ → ℝ) :
    MagicExpansion b μ ↔ magic b.length μ = ehrhart ℝ b := by
  have he (t : ℕ) : eval (t:ℝ) (magic b.length μ) =
      ∑ i ∈ range (b.length+1), μ i * (t:ℝ)^i * (1+(t:ℝ))^(b.length-i) := by
    simp only [magic,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,eval_add,eval_one,mul_assoc]
  constructor
  · intro h
    exact ehrhart_unique hb _ (fun t => (he t).trans (h t))
  · intro h t
    rw [←he,h,ehrhart_count ℝ hb]

theorem magic_exists (hb : Positive b) :
    MagicExpansion b (mu b.length (ehrhart ℝ b)) :=
  (magic_iff hb _).mpr (magic_mu _ (degree_ehrhart ℝ _))

theorem magic_unique (hb : Positive b) {μ : ℕ → ℝ} (he : MagicExpansion b μ)
    (i : ℕ) (hi : i ≤ b.length) : μ i = mu b.length (ehrhart ℝ b) i :=
  mu_unique _ _ ((magic_iff hb μ).mp he) i hi

theorem magic_fails (hb : Positive b) (hn : 2 ≤ b.length)
    (h : mu b.length (ehrhart ℝ b) 2 < 0) : ¬MagicPositive b := by
  rintro ⟨μ,hμ,he⟩
  exact (not_lt_of_ge (hμ 2 hn)) ((magic_unique hb he 2 hn).trans_lt h)

end HLTV
end Ehrhart

/-! ## Coefficients -/
/-! The integer certificate gives the coefficients over every field of characteristic zero. -/
noncomputable section Coeficientes
namespace HLTV
open Polynomial Triple
variable {b : List ℕ}

lemma scaled_coefficients {c d e : ℤ} (h : calculate b = ⟨c,d,e⟩) :
    (scaled (profile b) b.length).coeff 0 = c ∧
    (scaled (profile b) b.length).coeff 1 = d ∧
    (scaled (profile b) b.length).coeff 2 = e := by
  rw [calculate_eq,trunc] at h
  exact Triple.mk.inj h

theorem coefficient_values (K : Type) [Field K] {c d e : ℤ} (h : calculate b = ⟨c,d,e⟩) :
    (ehrhart K b).coeff 0 = (b.length.factorial:K)⁻¹ * (c:K) ∧
    (ehrhart K b).coeff 1 = (b.length.factorial:K)⁻¹ * (d:K) ∧
    (ehrhart K b).coeff 2 = (b.length.factorial:K)⁻¹ * (e:K) := by
  obtain ⟨h0,h1,h2⟩ := scaled_coefficients h
  simp only [ehrhart,coeff_C_mul,coeff_map,Int.coe_castRingHom,h0,h1,h2]
  trivial

theorem quadratic_values (K : Type) [Field K] {c d e : ℤ} (h : calculate b = ⟨c,d,e⟩) :
    (ehrhart K b).coeff 2 = (b.length.factorial:K)⁻¹ * (e:K) ∧
    mu b.length (ehrhart K b) 2 = (b.length.factorial:K)⁻¹ *
      ((e:K) - ((c:K)*(b.length.choose 2:K) +
        ((d:K) - (c:K)*(b.length:K)) * ((b.length-1:ℕ):K))) := by
  obtain ⟨h0,h1,h2⟩ := coefficient_values K h
  exact ⟨h2,by rw [mu_two,h0,h1,h2]; ring⟩

end HLTV
end Coeficientes

/-! ## Integer data for dimension 14 -/
section Inteiros14
/-! The Lean kernel evaluates the integer recurrence. -/
namespace HLTV
open Triple
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def b14 : List ℕ :=
  [ 1, 1, 1, 1, 1, 321, 1, 1, 1, 321, 1, 1, 1, 1 ]

theorem length14 : b14.length = 14 := by decide +kernel
theorem positive14 : Positive b14 := by
  unfold Positive
  decide +kernel

theorem integers14 :
    calculate b14 = ⟨87178291200,
      643614423782400,
      -821950522099200⟩ := by
  decide +kernel

end HLTV
end Inteiros14

/-! ## Coefficients in dimension 14 -/
section Resultado14
/-! Exact coefficients and counterexample in dimension 14. -/
namespace HLTV
set_option maxHeartbeats 1500000

theorem exact14 (K : Type) [Field K] [CharZero K] :
    (ehrhart K b14).coeff 2 =
      (-182948389 : K) /
      19404 ∧
    mu b14.length (ehrhart K b14) 2 =
      (-681164293 : K) /
      6468 := by
  obtain ⟨he,hm⟩ := quadratic_values K integers14
  rw [he,hm,length14,show Nat.factorial 14 = 87178291200 by decide +kernel,
    show Nat.choose 14 2 = 91 by decide +kernel]
  norm_num

theorem negative14 :
    (ehrhart ℝ b14).coeff 2 < 0 ∧ mu b14.length (ehrhart ℝ b14) 2 < 0 := by
  rw [(exact14 ℝ).1,(exact14 ℝ).2]
  norm_num

theorem counterexample14 :
    3 ≤ b14.length ∧ Positive b14 ∧ ¬ MagicPositive b14 ∧ (ehrhart ℝ b14).coeff 2 < 0 :=
  ⟨by rw [length14]; decide, positive14,
    magic_fails positive14 (by rw [length14]; decide) negative14.2, negative14.1⟩

end HLTV
end Resultado14

/-! ## Counterexample -/
section Refutacao
/-! The small counterexample suffices to disprove Conjecture 8.1 independently of the computation in dimension 64. -/
namespace HLTV

theorem not_conjecture81 : ¬ Conjecture81 := by
  intro h
  exact counterexample14.2.2.1 (h b14 counterexample14.1 positive14)

theorem direct_disproof :
    ¬ ∀ b : List ℕ, 3 ≤ b.length → (∀ r ∈ b, 0 < r) →
      ∃ μ : ℕ → ℝ, (∀ i ≤ b.length, 0 ≤ μ i) ∧
        ∀ t : ℕ, (∑ i ∈ Finset.range (b.length+1),
          μ i * (t:ℝ)^i * (1 + (t:ℝ))^(b.length-i)) =
            (({z : Fin b.length → ℤ | ∃ y ∈ convexHull ℝ
              (realVec '' {β | Parking b β}), ∀ i, (z i:ℝ) = (t:ℝ)*y i} :
              Set (Fin b.length → ℤ)).ncard : ℝ) :=
  not_conjecture81

end HLTV
end Refutacao

/-! ## Variation -/
/-! For entries affine in m, the first three coefficients have degrees at most 0, 1 and 2 in m. -/
noncomputable section Variacao
namespace HLTV
open Finset Polynomial Triple

def AffineEntry (x : ℕ → ℕ) : Prop := ∃ u v : ℕ, ∀ m : ℕ, x m = u + v*m

def Regular (P : ℕ → ℤ[X]) : Prop :=
  ∃ c d u e v w : ℤ, ∀ m : ℕ,
    trunc (P m) = ⟨c, d + u*m, e + v*m + w*(m:ℤ)^2⟩

namespace Regular

lemma fixed (P : ℤ[X]) : Regular (fun _ => P) := by
  refine ⟨P.coeff 0,P.coeff 1,0,P.coeff 2,0,0,?_⟩
  simp [trunc]

variable {P Q : ℕ → ℤ[X]}

lemma add (h : Regular P) (g : Regular Q) : Regular (fun m => P m + Q m) := by
  obtain ⟨c,d,u,e,v,w,h⟩ := h
  obtain ⟨a,b,r,f,s,t,g⟩ := g
  refine ⟨c+a,d+b,u+r,e+f,v+s,w+t,fun m => ?_⟩
  rw [trunc_add,h,g]
  ext <;> simp [plus] <;> ring

lemma neg (h : Regular P) : Regular (fun m => -P m) := by
  obtain ⟨c,d,u,e,v,w,h⟩ := h
  refine ⟨-c,-d,-u,-e,-v,-w,fun m => ?_⟩
  rw [trunc_neg,h]
  ext <;> simp [Triple.neg] <;> ring

lemma mul (h : Regular P) (g : Regular Q) : Regular (fun m => P m * Q m) := by
  obtain ⟨c,d,u,e,v,w,h⟩ := h
  obtain ⟨a,b,r,f,s,t,g⟩ := g
  refine ⟨c*a,c*b+d*a,c*r+u*a,c*f+d*b+e*a,c*s+d*r+u*b+v*a,c*t+u*r+w*a,fun m => ?_⟩
  rw [trunc_times,h,g]
  ext <;> simp [times] <;> ring

lemma total (f : ℕ → ℕ → ℤ[X]) (k : ℕ) (h : ∀ i < k, Regular (f i)) :
    Regular (fun m => ∑ i ∈ range k, f i m) := by
  induction k with
  | zero => simpa using fixed 0
  | succ k ih =>
    simp_rw [sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

lemma linear {x : ℕ → ℕ} (h : AffineEntry x) :
    Regular (fun m => C (x m : ℤ)*X) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨0,u,v,0,0,0,fun m => ?_⟩
  rw [trunc_scale,h]
  simp [trunc,scale,coeff_X]

lemma rising {x : ℕ → ℕ} (h : AffineEntry x) (k : ℕ) :
    Regular (fun m => rise (x m) k) := by
  induction k with
  | zero => exact fixed 1
  | succ k ih =>
    simp_rw [rise]
    exact ((linear h).add (fixed _)).mul ih

variable {a : ℕ → ℕ → ℕ}
lemma cap_affine (h : ∀ i, AffineEntry (fun m => a m i)) (k : ℕ) :
    AffineEntry (fun m => cap (a m) k) := by
  induction k with
  | zero => exact ⟨0,0,by simp⟩
  | succ k ih =>
    obtain ⟨u,v,h1⟩ := ih
    obtain ⟨c,d,h2⟩ := h k
    refine ⟨u+c,v+d,fun m => ?_⟩
    dsimp only at h1 h2 ⊢
    rw [cap_succ,h1,h2];ring

lemma cell (h : ∀ i, AffineEntry (fun m => a m i)) (k j : ℕ) :
    Regular (fun m => F (a m) k j) := by
  induction d : k+j using Nat.strong_induction_on generalizing k j with
  | h d ih =>
    conv => arg 1; ext m; rw [F_eq]
    by_cases hk : k = 0
    · simp only [hk,↓reduceIte]
      exact fixed _
    by_cases hj : j < k
    · simp only [hk,hj,↓reduceIte]
      apply neg
      apply total (fun i m => C (k.choose i:ℤ)*F (a m) i j)
      intro i hi
      exact (fixed _).mul (ih (i+j) (by omega) i j rfl)
    · simp only [hk,hj,↓reduceIte]
      apply neg
      apply total (fun i m => C (j.choose i:ℤ)*rise (cap (a m) k) (j-i)*F (a m) k i)
      intro i hi
      exact ((fixed _).mul (rising (cap_affine h k) _)).mul (ih (k+i) (by omega) k i rfl)

theorem scaled_regular (h : ∀ i, AffineEntry (fun m => a m i)) (n : ℕ) :
    Regular (fun m => scaled (a m) n) :=
  total (fun i m => C (n.choose i:ℤ) * F (a m) i n) (n+1)
    (fun i _ => (fixed _).mul (cell h i n))

end Regular
end HLTV
end Variacao

/-! ## One-parameter family -/
section Familia
/-! A 14-dimensional family with two varying entries. The degree bound reduces interpolation to three integer computations. -/
namespace HLTV
open Triple
set_option maxHeartbeats 3000000

def family (h : ℕ) : List ℕ :=
  [1,1,1,1,1,h,1,1,1,h,1,1,1,1]

lemma family_length (h : ℕ) : (family h).length = 14 := rfl

lemma family_positive {h : ℕ} (hh : 1 ≤ h) : Positive (family h) := by
  simpa [Positive,family] using (show 0 < h from hh)

theorem family_profile (i : ℕ) :
    AffineEntry (fun m => profile (family (m+1)) i) := by
  refine ⟨13-i,if i < 5 then 2 else if i < 9 then 1 else 0,fun m => ?_⟩
  change (List.take (14-i) (family (m+1))).sum - 1 = _
  by_cases hi : 14 ≤ i
  · rw [Nat.sub_eq_zero_of_le hi]
    simp [show ¬ i < 5 by omega,show ¬ i < 9 by omega];omega
  · have hu : i ≤ 13 := by omega
    interval_cases i <;> norm_num [family,List.take_succ_cons] <;> omega

set_option maxHeartbeats 0 in
private theorem first :
    calculate (family 1) = ⟨87178291200,11899836748800,783405919296000⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem second :
    calculate (family 2) = ⟨87178291200,13873944833280,1043192970346176⟩ := by
  decide +kernel

theorem family_certificate (m : ℕ) :
    calculate (family (m+1)) =
      ⟨87178291200,11899836748800 + 1974108084480*(m:ℤ),
        783405919296000 + 260617156974720*(m:ℤ) - 830105924544*(m:ℤ)^2⟩ := by
  obtain ⟨c,d,u,e,v,w,he⟩ := Regular.scaled_regular family_profile 14
  have hh (i : ℕ) : calculate (family (i+1)) =
      ⟨c,d+u*(i:ℤ),e+v*(i:ℤ)+w*(i:ℤ)^2⟩ := by
    rw [calculate_eq,family_length]
    exact he i
  have h0 := Triple.mk.inj ((hh 0).symm.trans first)
  have h1 := Triple.mk.inj ((hh 1).symm.trans second)
  have h2 := Triple.mk.inj ((hh 320).symm.trans integers14)
  norm_num at h0 h1 h2
  obtain ⟨rfl,rfl,rfl⟩ := h0
  have hu : u = 1974108084480 := by linarith [h1.2.1]
  have hv : v = 260617156974720 := by linarith [h1.2.2,h2.2.2]
  have hw : w = -830105924544 := by linarith [h1.2.2,h2.2.2]
  rw [hh,hu,hv,hw]
  ext <;> simp; ring

end HLTV
end Familia

/-! ## Thresholds -/
section Limiares
/-! The two entries h are in positions 6 and 10, counting from 1. The thresholds concern the quadratic coefficients of this family. -/
namespace HLTV
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem family_formulas (K : Type) [Field K] [CharZero K] (m : ℕ) :
    (ehrhart K (family (m+1))).coeff 2 =
      (34873839000 + 11601547230*(m:K) - 36952721*(m:K)^2) / 3880800 ∧
    mu 14 (ehrhart K (family (m+1))) 2 =
      (28340512200 + 10459123570*(m:K) - 36952721*(m:K)^2) / 3880800 := by
  have h := quadratic_values K (family_certificate m)
  rw [family_length,show Nat.factorial 14 = 87178291200 by decide +kernel,
    show Nat.choose 14 2 = 91 by decide +kernel] at h
  rw [h.1,h.2]
  push_cast
  norm_num
  constructor <;> ring

private lemma e_sign (m : ℕ) :
    (34873839000 + 11601547230*(m:ℝ) - 36952721*(m:ℝ)^2) / 3880800 < 0 ↔
      318 ≤ m+1 := by
  rw [div_lt_iff₀ (by norm_num), zero_mul]
  have hm := Nat.cast_nonneg (α:=ℝ) m
  by_cases h : 318 ≤ m+1
  · have hh : (317:ℝ) ≤ m := by exact_mod_cast (show 317 ≤ m by omega)
    exact iff_of_true (by linarith only [hh,sq_nonneg ((m:ℝ)-317)]) h
  · have hh : (m:ℝ) ≤ 316 := by exact_mod_cast (show m ≤ 316 by omega)
    exact iff_of_false (by linarith only [hm,hh,mul_nonneg hm (sub_nonneg.mpr hh)]) h

private lemma mu_sign (m : ℕ) :
    (28340512200 + 10459123570*(m:ℝ) - 36952721*(m:ℝ)^2) / 3880800 < 0 ↔
      287 ≤ m+1 := by
  rw [div_lt_iff₀ (by norm_num), zero_mul]
  have hm := Nat.cast_nonneg (α:=ℝ) m
  by_cases h : 287 ≤ m+1
  · have hh : (286:ℝ) ≤ m := by exact_mod_cast (show 286 ≤ m by omega)
    exact iff_of_true (by linarith only [hh,sq_nonneg ((m:ℝ)-286)]) h
  · have hh : (m:ℝ) ≤ 285 := by exact_mod_cast (show m ≤ 285 by omega)
    exact iff_of_false (by linarith only [hm,hh,mul_nonneg hm (sub_nonneg.mpr hh)]) h

theorem thresholds (h : ℕ) (hh : 1 ≤ h) :
    (mu 14 (ehrhart ℝ (family h)) 2 < 0 ↔ 287 ≤ h) ∧
    ((ehrhart ℝ (family h)).coeff 2 < 0 ↔ 318 ≤ h) := by
  cases h with
  | zero => omega
  | succ m =>
    rw [(family_formulas ℝ m).1,(family_formulas ℝ m).2]
    exact ⟨mu_sign m,e_sign m⟩

theorem family_disproof (h : ℕ) (hh : 287 ≤ h) :
    (family h).length = 14 ∧ Positive (family h) ∧ ¬MagicPositive (family h) :=
  ⟨rfl, family_positive (by omega), magic_fails (family_positive (by omega))
    (by rw [family_length];decide) ((thresholds h (by omega)).1.mpr hh)⟩

theorem all_expansions (h : ℕ) (hh : 1 ≤ h) (μ : ℕ → ℝ) (hμ : MagicExpansion (family h) μ) :
    μ 2 < 0 ↔ 287 ≤ h := by
  rw [magic_unique (family_positive hh) hμ 2 (by rw [family_length];decide)]
  exact (thresholds h hh).1

end HLTV
end Limiares

/-! ## Dimension -/
/-! Both the dimension and the degree equal the length of b. -/
noncomputable section Dimensao
namespace HLTV
open Finset Polynomial
variable {b : List ℕ}

private lemma cap_pos (hb : Positive b) (hn : 2 ≤ b.length) {k : ℕ} (hk : 0 < k) :
    1 ≤ cap (profile b) k := by
  apply le_trans _ (cap_mono (profile b) (show 1 ≤ k from hk))
  have h := List.length_le_sum_of_one_le b hb
  rw [cap_succ,cap_zero,zero_add]
  simp [profile]
  omega

theorem full_dimension (hb : Positive b) (hn : 2 ≤ b.length) :
    affineSpan ℝ (polytope b) = ⊤ := by
  rw [polytope_eq_region hb]
  let u : Fin b.length → ℝ := fun _ => 1
  have hu : u ∈ region b := ⟨fun _ => le_rfl,fun _ => by simp [u]⟩
  have hv (j : Fin b.length) : (Pi.single j 1 : Fin b.length → ℝ) ∈ vectorSpan ℝ (region b) := by
    have hj : Pi.single j 1 + u ∈ region b := by
      constructor
      · intro i
        simp [u,Pi.single_apply]
        split <;> norm_num
      · intro s
        simp only [Pi.add_apply,u,add_sub_cancel_right,Pi.single_apply]
        rw [sum_ite_eq']
        split
        next h => exact_mod_cast cap_pos hb hn (card_pos.mpr ⟨j,h⟩)
        next => exact Nat.cast_nonneg _
    simpa using vsub_mem_vectorSpan ℝ hj hu
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ _ _ ⟨u,hu⟩).mpr
  rw [Submodule.eq_top_iff']
  intro x
  have he : x = ∑ i, x i • (Pi.single i 1 : Fin b.length → ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i))

lemma lower_count (hb : Positive b) (hn : 2 ≤ b.length) (t : ℕ) :
    t^b.length ≤ count b (b.length*t) := by
  rw [count_eq hb]
  let box := Fintype.piFinset (fun _ : Fin b.length => range t)
  have hbox : box.card = t^b.length := by simp [box,Fintype.card_piFinset]
  rw [←hbox]
  apply card_le_card
  intro x hx
  refine mem_points.mpr ⟨subset_univ _,?_⟩
  rw [Fintype.mem_piFinset] at hx
  intro s
  by_cases hs : s = ∅
  · simp [hs]
  have hle : s.card ≤ b.length := by simpa using card_le_univ s
  have hc := cap_pos hb hn (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
  calc
    _ ≤ ∑ _i ∈ s, t := sum_le_sum fun i _ => (mem_range.mp (hx i)).le
    _ = s.card*t := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ b.length*t := Nat.mul_le_mul_right _ hle
    _ ≤ _ := Nat.le_mul_of_pos_right _ hc

private lemma degree_lower (p : ℝ[X]) (n : ℕ)
    (h : ∀ t : ℕ, (t:ℝ)^n ≤ eval ((n:ℝ)*t) p) : n ≤ p.natDegree := by
  by_contra! hdeg
  let B := ∑ i ∈ range (p.natDegree+1), |p.coeff i * (n:ℝ)^i|
  obtain ⟨t,ht⟩ := exists_nat_gt (max B 1)
  have ht1 := (le_max_right B 1).trans ht.le
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans_le ht1
  have htB := (le_max_left B 1).trans_lt ht
  have he : eval ((n:ℝ)*t) p ≤ B * (t:ℝ)^p.natDegree := by
    unfold B
    conv => lhs;arg 2;rw [p.as_sum_range_C_mul_X_pow]
    rw [eval_finsetSum,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht0.le _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (Nat.le_of_lt_succ (mem_range.mp hi)))
        (abs_nonneg _))
  have hf := ((h t).trans he).trans_lt (mul_lt_mul_of_pos_right htB (pow_pos ht0 _))
  rw [←pow_succ'] at hf
  exact (not_lt_of_ge (pow_le_pow_right₀ ht1 hdeg)) hf

theorem exact_degree (hb : Positive b) (hn : 2 ≤ b.length) :
    (ehrhart ℝ b).natDegree = b.length := by
  apply le_antisymm (degree_ehrhart _ _) (degree_lower _ _ ?_)
  intro t
  rw [←Nat.cast_mul,ehrhart_count ℝ hb]
  exact_mod_cast lower_count hb hn t

end HLTV
end Dimensao

#print axioms HLTV.direct_disproof
#print axioms HLTV.exact14
#print axioms HLTV.full_dimension
#print axioms HLTV.exact_degree
#print axioms HLTV.ehrhart_count
#print axioms HLTV.magic_exists
#print axioms HLTV.thresholds
#print axioms HLTV.family_disproof
