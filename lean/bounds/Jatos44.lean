import Dados44

/-! Relative jet bounds. The product and quotient rules come from JSP300.JetScalar. The power estimate also covers primes dividing the degree of the cover. -/
namespace ATG44
open Erdos364 IsUltrametricDist
variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x y : K} {σ τ : ℝ}

def Rel (J : Jet K L) (σ : ℝ) (x : K) : Prop := ‖J.D x‖ * σ ≤ ‖x‖

namespace Rel
omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma mono (h : Rel J σ x) (hle : τ ≤ σ) : Rel J τ x :=
  (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans h

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma ctrl (h : Rel J σ x) (hx : ‖x‖ ≤ 1) : J.Controlled σ x := ⟨hx,le_trans h hx⟩

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma of_ctrl (h : J.Controlled σ x) (hx : τ ≤ ‖x‖) (hs : 0 ≤ σ) :
    Rel J (σ*τ) x := by
  unfold Rel
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (mul_nonneg (norm_nonneg _) hs)).trans
    (mul_le_of_le_one_left (norm_nonneg _) h.2)

omit [IsUltrametricDist K] in
lemma mul (h : Rel J σ x) (h' : Rel J σ y) (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    Rel J σ (x*y) := Jet.scalar_product hs hs' h h'

omit [IsUltrametricDist K] in
lemma div (h : Rel J σ x) (h' : Rel J σ y) (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    Rel J σ (x/y) := Jet.scalar_div hs hs' h h'

omit [IsUltrametricDist K] in
lemma mul_good (h : Rel J σ x) (h' : J.Good y) (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    ‖J.D (x*y)‖*σ ≤ ‖x‖ := Jet.scalar_mul hs hs' h h'

lemma of_nat {p : ℕ} (hp : p.Prime) (hlt : ‖(p:K)‖ < 1)
    (hs : 0 ≤ σ) (hsp : σ ≤ ‖(p:K)‖) (n : ℕ) : Rel J σ (n:K) := by
  have hd := (show J.Good (p:K) from natCast_mem J.integral p).2
  rw [sub_zero] at hd
  exact Jet.scalar_nat hp hlt hs (hsp.trans hlt.le)
    ((mul_le_of_le_one_left hs hd).trans hsp) n

omit [IsUltrametricDist K] in
lemma power_error (J : Jet K L) (x : K) (n : ℕ) :
    ‖J.D (x^(n+1)) - J.f (((n:K)+1)*x^n) * J.D x‖ ≤ ‖x‖^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := J.mul (x^(n+1)) x
    rw [norm_pow,← pow_succ ‖x‖] at he
    have ht : ‖J.f x * (J.D (x^(n+1)) - J.f (((n:K)+1)*x^n) * J.D x)‖ ≤ ‖x‖^(n+1+1) := by
      rw [norm_mul,J.iso,pow_succ' _ (n+1)]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    have h := (norm_add_le_max _ _).trans (max_le he ht)
    rw [pow_succ x (n+1)]
    simp only [Nat.cast_succ,map_mul,map_pow,map_add,map_one] at h ⊢
    convert h using 2
    ring

omit [IsUltrametricDist K] in
lemma root {n : ℕ} (h : Rel J σ (x^(n+1))) (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    Rel J (σ*‖((n+1:ℕ):K)‖) x := by
  by_cases hx : x = 0
  · simp [Rel,hx,J.D_zero]
  have he := power_error J x n
  have he' : ‖-(J.D (x^(n+1)) - J.f (((n:K)+1)*x^n) * J.D x)‖ * σ ≤ ‖x‖^(n+1) := by
    rw [norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs').trans he
  unfold Rel at h ⊢
  rw [norm_pow] at h
  have e := mul_le_mul_of_nonneg_right (norm_add_le_max (J.D (x^(n+1)))
    (-(J.D (x^(n+1)) - J.f (((n:K)+1)*x^n) * J.D x))) hs
  rw [max_mul_of_nonneg _ _ hs] at e
  have t := e.trans (max_le h he')
  rw [← sub_eq_add_neg, sub_sub_cancel,norm_mul,J.iso,norm_mul,norm_pow,pow_succ'] at t
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) n)
  rw [Nat.cast_succ]
  convert t using 1
  ring

end Rel

lemma mul_small {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : a*b ≤ a :=
  mul_le_of_le_one_right ha hb

lemma small_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : a*b ≤ b :=
  mul_le_of_le_one_left hb ha

lemma mul_unit {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : 0 ≤ b) : a*b ≤ 1 :=
  (small_mul ha hb0).trans hb

omit [IsUltrametricDist L] in
lemma nat_norm (K : Type*) [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    ‖(n:K)‖ ≤ 1 := norm_natCast_le_one K n

lemma root_control {a : ℕ} (h : x^2 = a) (ht : τ ≤ ‖x‖) :
    J.Controlled (‖(2:K)‖ * τ) x := by
  have hn : ‖x‖^2 = ‖(a:K)‖ := by rw [← norm_pow,h]
  have hx : ‖x‖ ≤ 1 := by nlinarith [nat_norm K a]
  have he := Rel.power_error J x 1
  norm_num at he
  have hj : J.Good (x^2) := h.symm ▸ (show J.Good (a:K) from natCast_mem J.integral a)
  have hd := hj.2
  rw [sub_zero] at hd
  have h' := Jet.plus hd (show ‖-(J.D (x^2)-J.f (2*x)*J.D x)‖ ≤ 1 by
    rw [norm_neg,map_mul]; exact he.trans (hn.le.trans (nat_norm K a)))
  rw [← sub_eq_add_neg,sub_sub_cancel,norm_mul,J.iso,norm_mul] at h'
  refine ⟨hx,?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    (norm_nonneg _)).trans h'

end ATG44
