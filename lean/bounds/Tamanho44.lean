import Aplicacao44
import Corpo44

/-! Relating the Diophantine size to the height of the coordinate. -/
noncomputable section
namespace ATG44.Params
open Erdos364 NumberField Real Relative
variable {P : Params}

lemma v_pos (P : Params) : 0 < (P.v:ℝ) := by
  have := P.ev
  have := P.hG
  have hv : 0 < P.v := Nat.pos_of_ne_zero fun h => by
    have hh := P.ev
    rw [h] at hh
    nlinarith
  exact_mod_cast hv

lemma V_bound {t : ℂ} (ht : t^2 = P.G) : ‖P.V t‖ ≤ 2*(P.v:ℝ) := by
  have hn : ‖t‖^2 = P.G := by rw [← norm_pow,ht,Complex.norm_natCast]
  have he := congrArg (Nat.cast : ℕ → ℝ) P.ev
  push_cast at he
  rw [V]
  apply (norm_add_le _ _).trans
  rw [norm_neg,Complex.norm_natCast,norm_mul,Complex.norm_ofNat]
  nlinarith [P.v_pos,norm_nonneg t,sq_nonneg (P.D:ℝ)]

lemma A_bound {s : ℂ} (P : Params) :
    2*(P.u:ℝ) ≤ ‖P.A s‖+‖P.A (-s)‖ := by
  have h : P.A s + P.A (-s) = 2*P.u := by unfold A;ring
  have hh := norm_add_le (P.A s) (P.A (-s))
  rwa [h,norm_mul,Complex.norm_ofNat,Complex.norm_natCast] at hh

namespace Data
variable (Y : P.Data ℂ)

lemma reciprocal : (Y.w^12)⁻¹ * P.V (-Y.t) = P.A (-Y.s) := by
  apply mul_left_cancel₀ Y.An
  calc
    _ = Y.w^12*P.V Y.t*((Y.w^12)⁻¹*P.V (-Y.t)) := by rw [Y.hw]
    _ = Y.w^12*(Y.w^12)⁻¹*(P.V Y.t*P.V (-Y.t)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ Y.wn),one_mul,pairA Y.hs,pairV Y.ht]

lemma size_lower {d : ℕ} (hu : d*P.v ≤ P.u) :
    (d:ℝ) ≤ 2 * max (‖Y.w‖^12) (‖Y.w‖^12)⁻¹ := by
  have h0 : (d:ℝ)*P.v ≤ P.u := by exact_mod_cast hu
  have ha := P.A_bound (s:=Y.s)
  rw [← Y.hw,← Y.reciprocal,norm_mul,norm_mul,norm_inv,norm_pow] at ha
  have hb := mul_le_mul_of_nonneg_left (V_bound Y.ht)
    (by positivity : 0 ≤ ‖Y.w‖^12)
  have hc := mul_le_mul_of_nonneg_left (V_bound (P:=P) (t:=-Y.t) (by rw [neg_sq,Y.ht]))
    (by positivity : 0 ≤ (‖Y.w‖^12)⁻¹)
  apply le_of_mul_le_mul_right _ P.v_pos
  rcases le_total (‖Y.w‖^12) (‖Y.w‖^12)⁻¹ with h|h
  · rw [max_eq_right h]
    linarith only [h0,ha,hb,hc,mul_le_mul_of_nonneg_right h P.v_pos.le]
  · rw [max_eq_left h]
    linarith only [h0,ha,hb,hc,mul_le_mul_of_nonneg_right h P.v_pos.le]

lemma away {d : ℕ} (hu : d*P.v ≤ P.u) (hd : 8192 < d) :
    ‖Y.w‖ ≤ 1/2 ∨ 2 ≤ ‖Y.w‖ := by
  by_contra! hh
  have ht : (8192:ℝ) < d := by exact_mod_cast hd
  have h1 : ‖Y.w‖^12 ≤ 4096 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hh.2.le 12).trans
    norm_num
  have h2 : (‖Y.w‖^12)⁻¹ ≤ 4096 := by
    rw [← inv_pow]
    have he : ‖Y.w‖⁻¹ ≤ 2 := by
      rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr Y.wn)]
      linarith [hh.1]
    apply (pow_le_pow_left₀ (by positivity) he 12).trans
    norm_num
  linarith [Y.size_lower hu,max_le h1 h2]

lemma log_lower {d : ℕ} (hu : d*P.v ≤ P.u) (hd : 0 < d) :
    (log d - log 2) / 12 ≤ |log ‖Y.w‖| := by
  have hp := norm_pos_iff.mpr Y.wn
  have ht := log_le_log (by exact_mod_cast hd : (0:ℝ)<d) (Y.size_lower hu)
  rw [log_mul (by norm_num) (by positivity)] at ht
  rcases le_total (‖Y.w‖^12) (‖Y.w‖^12)⁻¹ with h|h
  · rw [max_eq_right h,log_inv,log_pow] at ht
    push_cast at ht
    linarith [neg_le_abs (log ‖Y.w‖)]
  · rw [max_eq_left h,log_pow] at ht
    push_cast at ht
    linarith [le_abs_self (log ‖Y.w‖)]

end Data

lemma size_bound (P : Params) (spec : FlatInequality) {d : ℕ} (hu : d*P.v ≤ P.u) :
    log d ≤ 96 * log P.loss + 2521 := by
  by_cases hd : 8192 < d
  · obtain ⟨E,f,n,hg,he,⟨X⟩⟩ := Roots.bounded_field P
    have hfar : X.Far := fun σ => (X.map σ).away hu hd
    have hb := X.height_bound spec hfar he
    have ha := arch_gap X.wn ((log d - log 2)/12)
      (fun σ => (X.map σ).log_lower hu (by omega))
    linarith [log2_le]
  · have ht : log d ≤ 13 := by
      rcases Nat.eq_zero_or_pos d with hd'|hd'
      · simp [hd']
      have ha : (d:ℝ) ≤ 2^13 := by exact_mod_cast (by omega : d ≤ 2^13)
      have hh := log_le_log (by positivity) ha
      rw [log_pow] at hh
      push_cast at hh
      linarith [log2_le]
    linarith [log_natCast_nonneg P.loss]

end ATG44.Params
