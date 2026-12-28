import Ganho44
import JSP300.Interval

noncomputable section
namespace ATG44
open Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted Real Filter Relative
open scoped Classical BigOperators
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {P : Params}

lemma log2_le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma log8_le : log 8 ≤ 3 := by
  have h := log_pow (2:ℝ) 3
  norm_num at h
  linarith [log2_le]
lemma log12_le : log 12 ≤ 4 := by
  have h := log_pow (2:ℝ) 4
  norm_num at h
  linarith [log2_le,log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ)≤16)]

namespace Params.Data
variable (X : P.Data E) {r : 𝓞 F} (hr : r^2 = 3)
  (s : Input F E) {N : ℕ}

def metricTerm (s : Input F E) (v : FinPlace E) :=
  (s.flag v).psi + 2*band.width*s.δ v - 2*(s.flag v).w*s.flatS v

lemma total_metric (hN : 0 < N) (hx : (s.x 0:E) = N) (hy : (s.x 1:E) = (N:E)*X.Q)
    (hf : ∀ v, s.flag v = X.marker hr v) : Total (metricTerm s) (wsum (metricTerm s)) := by
  apply total_wsum'
  filter_upwards [X.almost_cold,X.almost_zero s hN hx hy] with v hv hz
  rw [metricTerm,hf v,hz,X.zero_gain hr v hv.1 hv.2]
  have hw : (X.marker hr v).w = 0 := ite_eq_right hv.1
  rw [hw]
  ring

lemma weighted_bound (hN : 0 < N) (hx : (s.x 0:E) = N) (hy : (s.x 1:E) = (N:E)*X.Q)
    (hf : ∀ v, s.flag v = X.marker hr v)
    (hs : ∀ v, X.hotPlace v → s.flatS v = log 2/2)
    (hb : s.FlatBound) :
    0.84 * wsum X.mass + band.width * (-log P.loss) +
        2*band.width*(log N-finMax X.w-archLog (X.w+1)) ≤
      band.width*(s.flatJ + band.len + log 12 + 4*Score.theta) := by
  have hl := ((X.total_mass.mul 0.84).add ((total_nat E P.loss).mul band.width)).add
    ((X.lower_total N).mul (2*band.width))
  have hh := X.total_metric hr s hN hx hy hf
  have he : wsum (metricTerm s) ≤
      band.width*(s.flatJ + band.len + log 12 + 4*Score.theta) := hb
  apply le_trans _ he
  apply hl.le hh
  intro v
  have hfee : 2*(s.flag v).w*s.flatS v = X.mass v*log 2 := by
    rw [hf v]
    change 2*X.mass v*s.flatS v = _
    by_cases ha : X.hotPlace v
    · rw [hs v ha];ring
    · rw [mass,ite_eq_right ha];ring
  dsimp only [metricTerm]
  rw [hfee,hf v]
  have hδ := mul_le_mul_of_nonneg_left (X.delta_lower v s hN hx hy)
    (show 0 ≤ 2*band.width by linarith [width_est.1])
  linarith only [hδ,X.gain hr v]

def Limit (P : Params) (C : ℝ) := 4*log P.loss + 3*C + 24

lemma stable_large (h : X.Far) {C : ℝ} (hc : 0 ≤ C) (hh : Limit P C < height X.w) :
    band.width < wsum X.mass / 2 - height X.w - log 2 := by
  unfold Limit at hh
  linarith only [X.mass_lower h,hh,log_natCast_nonneg P.loss,hc,width_est.2,log2_le,log12_le]

lemma bounded (h : X.Far) {C : ℝ} (hc : 0 ≤ C) (hN : 0 < N)
    (hx : (s.x 0:E) = N) (hy : (s.x 1:E) = (N:E)*X.Q)
    (hf : ∀ v, s.flag v = X.marker hr v)
    (hs : ∀ v, X.hotPlace v → s.flatS v = log 2/2)
    (hj : s.flatJ ≤ 2*log N+C) (hb : s.FlatBound) :
    height X.w ≤ Limit P C := by
  have hsum := X.weighted_bound hr s hN hx hy hf hs hb
  have ha := arch_one (x:=X.w)
  have hj' : s.flatJ + band.len + log 12 + 4*Score.theta ≤ 2*log N+C+4 := by
    rw [length]
    linarith only [Score.theta_upper,log12_le,log8_le,hj]
  have hr : 0 ≤ band.width := by linarith [width_est.1]
  have hlog : log N-height X.w-1 ≤ log N-finMax X.w-archLog (X.w+1) := by
    unfold height
    linarith only [ha,log2_le]
  have hw : 0.84*wsum X.mass ≤
      band.width*(2*height X.w+log P.loss+C+6) := by
    linarith only [hsum,mul_le_mul_of_nonneg_left hj' hr,mul_le_mul_of_nonneg_left hlog hr]
  have hpos := height_nonneg X.wn
  have hl := log_natCast_nonneg P.loss
  have hw' := hw.trans (mul_le_mul_of_nonneg_right width_est.2
    (by linarith only [hpos,hl,hc]))
  unfold Limit
  linarith only [hw',X.mass_lower h,hl,hc,log2_le,log12_le]

end Params.Data
end ATG44
