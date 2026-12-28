import Tamanho113

noncomputable section
namespace D113
open ATG44 NumberField Real
open scoped Classical

lemma gap_est {q f L h : ℝ} (hh : 1 ≤ h) (_hq : 0 ≤ q) (hf : 0 ≤ f)
    (h₁ : 1 ≤ f+q) (h₂ : q ≤ 1+f) (hl : exp (-7*h)*q ≤ f*L)
    (hL : L ≤ q*exp (6*h)+exp (6*h)) :
    max 1 q ≤ exp (20*h)*f := by
  have h3 : 3 ≤ exp (20*h) := by linarith [add_one_le_exp (20*h)]
  by_cases hb : 1/2 ≤ f
  · exact (max_le (by linarith : 1 ≤ 3*f) (by linarith : q ≤ 3*f)).trans
      (mul_le_mul_of_nonneg_right h3 hf)
  have h4 : q ≤ 2 := by linarith
  have h5 : L ≤ 3*exp (6*h) := by
    linarith only [hL,mul_le_mul_of_nonneg_right h4 (exp_pos (6*h)).le]
  have h6 : exp (-7*h) ≤ 6*exp (6*h)*f := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2*q by linarith) (exp_pos (-7*h)).le,
      hl,mul_le_mul_of_nonneg_left h5 hf]
  have h7 : 12*exp (6*h) ≤ exp (-7*h)*exp (20*h) := by
    rw [← exp_add,show -7*h+20*h=7*h+6*h by ring,exp_add]
    have hx : 12 ≤ exp (7*h) := by
      rw [show 7*h=7*h/2+7*h/2 by ring,exp_add]
      nlinarith [add_one_le_exp (7*h/2)]
    exact mul_le_mul_of_nonneg_right hx (exp_pos _).le
  refine (max_le (by norm_num : (1:ℝ)≤2) h4).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos (-7*h))
  linarith only [h6,mul_le_mul_of_nonneg_right h7 hf]

namespace Trio
variable {E : Type} [Field E] [NumberField E] {H : ℝ} {P : Trio E}

def Safe (P : Trio E) (H : ℝ) : Prop :=
  ∀ σ : E →+* ℂ, exp (-5*(deg E:ℝ)*H) ≤ ‖σ (P.r^2)‖

lemma Small.le (h : P.Small H) : H ≤ (deg E:ℝ)*H :=
  le_mul_of_one_le_left (by linarith [h.large]) (deg_one E)

lemma Small.bound_V (h : P.Small H) (Y : P.Cover) (σ : E →+* ℂ) :
    ‖σ (P.V Y.t)‖ ≤ exp (6*((deg E:ℝ)*H)) ∧
    ‖σ (P.V (-Y.t))‖ ≤ exp (6*((deg E:ℝ)*H)) :=
  ⟨((h.V (h.t Y)).mono (by linarith [h.le])).2 σ,
   ((h.V (h.t Y).neg).mono (by linarith [h.le])).2 σ⟩

lemma Small.lower_B (h : P.Small H) (σ : E →+* ℂ) :
    exp (-2*((deg E:ℝ)*H)) ≤ ‖σ P.B‖ := by
  rw [show -2*((deg E:ℝ)*H) = -(deg E:ℝ)*(2*H) by ring]
  exact h.B.lower (by linarith [h.large]) P.Bn σ

lemma Cover.arch_gap (Y : P.Cover) (h : P.Small H) (hs : P.Safe H)
    {X : Point E} (hx : X.w = Y.w) : X.Gap (20*((deg E:ℝ)*H)) := by
  intro σ
  let T := (deg E:ℝ)*H
  rw [hx,show (max 1 ‖σ Y.w‖)^12 = max 1 ‖σ (Y.w^12)‖ by
    rw [map_pow,norm_pow]
    rcases le_total 1 ‖σ Y.w‖ with hu|hu
    · rw [max_eq_right hu,max_eq_right (one_le_pow₀ hu)]
    · rw [max_eq_left hu,one_pow,max_eq_left (pow_le_one₀ (norm_nonneg _) hu)]]
  apply gap_est (L:=‖σ (P.A Y.s-P.V (-Y.t))‖) (h.large.trans h.le)
    (norm_nonneg _) (norm_nonneg _)
  · rw [map_sub,map_one,norm_sub_rev]
    have ht := norm_sub_norm_le (1:ℂ) (σ (Y.w^12))
    rw [norm_one] at ht
    linarith
  · rw [map_sub,map_one]
    have ht := norm_sub_norm_le (σ (Y.w^12)) (1:ℂ)
    rw [norm_one] at ht
    linarith
  · rw [←norm_mul,←map_mul,Y.contact,map_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [map_mul,norm_mul,map_mul,norm_mul,map_ofNat,Complex.norm_ofNat,
      show -7*((deg E:ℝ)*H) = -2*((deg E:ℝ)*H) + -5*(deg E:ℝ)*H by ring,exp_add]
    exact mul_le_mul ((h.lower_B σ).trans (by linarith [norm_nonneg (σ P.B)]))
      (hs σ) (exp_pos _).le (by positivity)
  · rw [map_sub,←Y.hw,map_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.bound_V Y σ).1 (norm_nonneg _))
      (h.bound_V Y σ).2

end Trio
end D113
