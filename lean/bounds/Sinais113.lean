import Expansao113

/-! Approximating a column at complex embeddings with one binary choice per entry. In the zero class the absolute error is at most 1. -/
noncomputable section
namespace D113
open Real

def InBin (u t : ℝ) (z : ℂ) := exp u ≤ max 1 ‖z‖ ∧ max 1 ‖z‖ ≤ exp (u+t)
def rt (z : ℂ) := (IsAlgClosed.exists_pow_nat_eq z (n:=2) (by decide)).choose
lemma rt_sq (z : ℂ) : rt z ^ 2 = z :=
  (IsAlgClosed.exists_pow_nat_eq z (n:=2) (by decide)).choose_spec

def sign (a x r : ℂ) := decide (‖r-rt a*rt x‖ ≤ ‖r+rt a*rt x‖)
def oriented (b : Bool) (a : ℂ) := if b then rt a else -rt a

lemma oriented_sq (a : ℂ) (b : Bool) : (oriented b a)^2=a := by
  unfold oriented
  split <;> simp [rt_sq]

lemma oriented_le (a x r : ℂ) :
    ‖r-oriented (sign a x r) a * rt x‖ ≤ ‖r+oriented (sign a x r) a * rt x‖ := by
  by_cases h : ‖r-rt a*rt x‖ ≤ ‖r+rt a*rt x‖
  · simp [oriented,sign,h]
  · simp only [oriented,sign,decide_eq_false h,Bool.false_eq_true,ite_false,neg_mul,sub_neg_eq_add,←sub_eq_add_neg]
    exact (lt_of_not_ge h).le

lemma root_est {a x r v : ℂ} {u t : ℝ} (ha : InBin u t a) (hx : InBin u t x)
    (hr : r^2=a*x+1) (hv : v^2=a*x) (hs : ‖r-v‖ ≤ ‖r+v‖) :
    ‖v‖ ≤ exp (u+t) ∧ ‖r-v‖ ≤ exp (-u) := by
  have he : ‖v‖^2=‖a‖*‖x‖ := by rw [←norm_pow,hv,norm_mul]
  have hp : ‖r-v‖*‖r+v‖ = 1 := by
    rw [←norm_mul,show (r-v)*(r+v)=1 by linear_combination hr-hv,norm_one]
  constructor
  · have hl := mul_le_mul ((le_max_right _ _).trans ha.2)
      ((le_max_right _ _).trans hx.2) (norm_nonneg _) (exp_pos _).le
    nlinarith only [hl,he,exp_pos (u+t)]
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
  rw [←hp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hu : exp u ≤ 1
  · have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg (r+v))
    exact hu.trans (by nlinarith only [hm,hp,norm_nonneg (r+v)])
  have hl := mul_le_mul ((le_max_iff.mp ha.1).resolve_left hu)
    ((le_max_iff.mp hx.1).resolve_left hu) (exp_pos _).le (norm_nonneg _)
  have hh : exp u ≤ ‖v‖ := by nlinarith only [he,hl,norm_nonneg v]
  have hm := norm_sub_le (r+v) (r-v)
  rw [show r+v-(r-v)=2*v by ring,norm_mul,Complex.norm_ofNat] at hm
  linarith

lemma column {a p : Fin 3 → ℂ} {x : ℂ} {u t : ℝ} {b : Fin 3 → Bool}
    (ha : ∀ i, InBin u t (a i)) (hx : InBin u t x)
    (hp : ∀ i, p i^2=a i*x+1) (hb : ∀ i, sign (a i) x (p i) = b i) :
    Approx (fun i => oriented (b i) (a i)) (rt x) p u t := by
  have he (i : Fin 3) := root_est (ha i) hx (hp i) (v:=oriented (b i) (a i)*rt x)
    (by rw [mul_pow,oriented_sq,rt_sq]) (by rw [←hb i];exact oriented_le _ _ _)
  exact ⟨fun i => (he i).1,fun i => (he i).2⟩

end D113
