import Capacidades

/-! A binomial basis for the mixed differences. -/
noncomputable section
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
