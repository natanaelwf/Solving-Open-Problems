import Distancia113

noncomputable section
namespace D113
open ATG44 NumberField Real OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Weighted
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {H : ℝ}

lemma abs_log_le {x : E} (hx : x ≠ 0) (σ : E →+* ℂ) :
    |log ‖σ x‖| ≤ 2 * deg E * height x := by
  have ha : (𝔼 τ : E →+* ℂ, |log ‖τ x‖|) = 2 * archMax x - archLog x := by
    unfold archMax archLog
    rw [Finset.mul_expect,← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro τ _
    exact log_max_abs (norm_pos_iff.mpr ((map_ne_zero τ).mpr hx))
  have hf : -archLog x ≤ finMax x :=
    (total_log x).le (total_max hx) (fun v => log_le_log (v.abv.pos hx) (le_max_right _ _))
  have hb : (𝔼 τ : E →+* ℂ, |log ‖τ x‖|) ≤ 2*height x := by
    unfold height
    linarith [fin_nonneg hx]
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Embeddings.card,
    div_le_iff₀ (Nat.cast_pos.mpr (deg_pos E))] at hb
  have ht := Finset.single_le_sum (f:=fun τ : E →+* ℂ => |log ‖τ x‖|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  rw [mul_right_comm]
  exact ht.trans hb

lemma both {z : ℂ} (hz : z ≠ 0) {T : ℝ} (h : |log ‖z‖| ≤ T) :
    ‖z^12‖ ≤ exp (12*T) ∧ ‖(z^12)⁻¹‖ ≤ exp (12*T) := by
  have he : log ‖z^12‖ = 12*log ‖z‖ := by rw [norm_pow,log_pow];push_cast;rfl
  rw [← log_le_iff_le_exp (norm_pos_iff.mpr (pow_ne_zero _ hz)),
    ← log_le_iff_le_exp (norm_pos_iff.mpr (inv_ne_zero (pow_ne_zero _ hz))),
    norm_inv,log_inv,he]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

namespace Trio.Cover
variable {P : Trio E} (Y : P.Cover) {T : ℝ}

lemma upper_r (h : P.Small H) (h0 : 0 ≤ T) (σ : E →+* ℂ)
    (hw : |log ‖σ Y.w‖| ≤ T) :
    ‖σ (P.r^2)‖ ≤ exp (12*T+8*((deg E:ℝ)*H)) := by
  have hn := (map_ne_zero σ).mpr Y.wn
  obtain ⟨hw₁,hw₂⟩ := both hn hw
  obtain ⟨hv,hv'⟩ := h.bound_V Y σ
  let C := exp (12*T+6*((deg E:ℝ)*H))
  have hC : exp (6*((deg E:ℝ)*H)) ≤ C := exp_monotone (by linarith)
  have ha : ‖σ (P.A Y.s)‖ ≤ C := by
    unfold C
    rw [←Y.hw,map_mul,map_pow,norm_mul,exp_add]
    exact mul_le_mul hw₁ hv (norm_nonneg _) (exp_pos _).le
  have ha' : ‖σ (P.A (-Y.s))‖ ≤ C := by
    unfold C
    rw [show P.A (-Y.s) = (Y.w^12)⁻¹*P.V (-Y.t) by
      rw [←Y.other,inv_mul_cancel_left₀ (pow_ne_zero _ Y.wn)],map_mul,map_inv₀,map_pow,
      norm_mul,exp_add]
    exact mul_le_mul hw₂ hv' (norm_nonneg _) (exp_pos _).le
  have he : 4*‖σ P.B‖*‖σ (P.r^2)‖ ≤ 4*C := by
    rw [← Complex.norm_ofNat (n:=4),← norm_mul,← norm_mul,← map_ofNat σ 4,
      ←map_mul,←map_mul,← P.diff Y.s Y.t,map_sub,map_add,map_add]
    apply (norm_sub_le _ _).trans
    rw [map_ofNat,Complex.norm_ofNat]
    linarith only [norm_add_le (σ (P.A Y.s)) (σ (P.A (-Y.s))),
      norm_add_le (σ (P.V Y.t)) (σ (P.V (-Y.t))),ha,ha',hv,hv',hC]
  apply le_of_mul_le_mul_left _ (exp_pos (-2*((deg E:ℝ)*H)))
  rw [←exp_add,show -2*((deg E:ℝ)*H)+(12*T+8*((deg E:ℝ)*H)) =
    12*T+6*((deg E:ℝ)*H) by ring]
  change _ ≤ C
  linarith only [he,mul_le_mul_of_nonneg_right (h.lower_B σ) (norm_nonneg (σ (P.r^2)))]

lemma upper_x (h : P.Small H) (h0 : 0 ≤ T) (hw : ∀ σ : E →+* ℂ, |log ‖σ Y.w‖| ≤ T) :
    Box (12*T+10*((deg E:ℝ)*H)) P.x := by
  refine ⟨h.x,fun σ => ?_⟩
  have hr := Y.upper_r h h0 σ (hw σ)
  have hD := h.large.trans h.le
  have ht : ‖σ P.a‖*‖σ P.x‖ ≤ 2*exp (12*T+8*((deg E:ℝ)*H)) := by
    rw [←norm_mul,←map_mul,show P.a*P.x=P.r^2-1 by rw [P.hr];ring,map_sub,map_one]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith only [hr,one_le_exp (by linarith : 0 ≤ 12*T+8*((deg E:ℝ)*H))]
  have ha := h.a.lower (by linarith [h.large]) P.an σ
  apply le_of_mul_le_mul_left _ (exp_pos (-(deg E:ℝ)*H))
  rw [←exp_add,show -(deg E:ℝ)*H+(12*T+10*((deg E:ℝ)*H)) =
    deg E*H+(12*T+8*((deg E:ℝ)*H)) by ring, exp_add]
  exact ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hD,add_one_le_exp ((deg E:ℝ)*H)]) (exp_pos _).le)

end Trio.Cover
end D113
