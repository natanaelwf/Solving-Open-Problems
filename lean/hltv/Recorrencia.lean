import Contagem
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Symbolic interpolation. Multiplication by j! makes the j-th moment a polynomial with integral coefficients. -/
noncomputable section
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
