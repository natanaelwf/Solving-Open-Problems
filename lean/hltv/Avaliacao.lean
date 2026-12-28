import Recorrencia

/-! The polynomial counts lattice points for every natural t. -/
noncomputable section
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
