import Estavel44
import FlatInput

/-! From the weights and denominator terms to the global inequality. -/
noncomputable section
namespace ATG44
open Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted Real Filter Relative
open scoped Classical BigOperators
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {P : Params}

lemma width_est : 4 ≤ band.width ∧ band.width ≤ 4.042 := by
  rw [width,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [Score.root_bounds.1,Score.root_bounds.2]

lemma gain_est (c : ℝ) (hc : 0 < c) :
    0.84*c ≤ Stability.psi c (c/2) c - c*log 2 := by
  have he : c/2/c = 1/2 := by field_simp
  have hh : Stability.factor (c/2/c) = 1 := by
    rw [he]
    have h := Stability.factor_sq (q:=1/2) le_rfl (by norm_num)
    have hp := (Stability.factor_range (q:=1/2) le_rfl (by norm_num)).1
    nlinarith
  rw [Stability.optimal_gain hc (by rw [he]) (by rw [he];norm_num) (by rw [hh,one_mul])]
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith [Score.root_bounds.1]

namespace Params.Data
variable (X : P.Data E) {r : 𝓞 F} (hr : r^2 = 3) (v : FinPlace E)

omit [Algebra F E] in
lemma mass_pos (h : X.hotPlace v) : 0 < X.mass v := by
  rw [mass,ite_eq_left h]
  exact neg_pos.mpr (log_neg (X.ap_pos v) (X.ap_lt v h))

omit [Algebra F E] in
lemma gain : 0.84 * X.mass v + band.width*log (v.abv P.loss) ≤
    (X.marker hr v).psi - X.mass v*log 2 := by
  rw [Relative.Flag.psi,Relative.psi]
  change _ ≤ Stability.psi (X.mass v) (X.charge v) (X.mass v) - _
  have h0 := log_nonpos (v.abv.nonneg _) (abv_nat v P.loss)
  by_cases h : X.hotPlace v
  · rw [charge,ite_eq_left h]
    refine le_trans ?_ (gain_est _ (X.mass_pos v h))
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by linarith [width_est.1]) h0)
  · rw [charge,ite_eq_right h,mass,ite_eq_right h,Stability.inactive_score,min_eq_right h0,width]
    simp

omit [Algebra F E] in
lemma zero_gain (hc : ¬X.hotPlace v) (hu : v.abv (P.loss:E) = 1) :
    (X.marker hr v).psi = 0 := by
  rw [Relative.Flag.psi,Relative.psi]
  change Stability.psi (X.mass v) (X.charge v) (X.mass v) = 0
  rw [charge,ite_eq_right hc,mass,ite_eq_right hc,Stability.inactive_score,hu]
  simp

lemma den_abv : v.abv (X.w+1) * max 1 (v.abv X.Q) ≤ max 1 (v.abv X.w) := by
  obtain ⟨σ,hσ⟩ := CoverField.realization v
  rw [abv_hom σ hσ,abv_hom σ hσ,abv_hom σ hσ,map_add,map_one,← X.map_Q]
  exact (X.map σ).q_bound

def lower (N : ℕ) :=
  -log (v.abv (N:E)) - log (max 1 (v.abv X.w)) + log (v.abv (X.w+1))

lemma lower_total (N : ℕ) :
    Total (fun v => X.lower v N) (log N - finMax X.w - archLog (X.w+1)) := by
  simpa only [neg_neg,sub_eq_add_neg,archLog,lower] using
    (((total_nat E N).neg.sub (total_max X.wn)).add (total_log (X.w+1)))

variable (s : Input F E) {N : ℕ}
lemma delta_lower (hN : 0 < N) (hx : (s.x 0:E) = N) (hy : (s.x 1:E) = (N:E)*X.Q) :
    X.lower v N ≤ s.δ v := by
  have hn := abv_nat_pos v hN
  have hn' : 0 < max 1 (v.abv X.Q) := by positivity
  have hd := v.abv.pos X.denom
  have ht := log_le_log (mul_pos hd hn') (X.den_abv v)
  rw [log_mul hd.ne' hn'.ne'] at ht
  rw [Input.δ,hx,hy,map_mul,show max (v.abv N) (v.abv N * v.abv X.Q) =
    v.abv N * max 1 (v.abv X.Q) by rw [mul_max_of_nonneg _ _ hn.le,mul_one],
    log_mul hn.ne' hn'.ne',lower]
  linarith

lemma almost_zero (hN : 0 < N) (hx : (s.x 0:E) = N) (hy : (s.x 1:E) = (N:E)*X.Q) :
    ∀ᶠ v in cofinite, s.δ v = 0 := by
  have hn := eventual_unit (Nat.cast_ne_zero.mpr hN.ne' : (N:E) ≠ 0)
  have he : ∀ᶠ v : FinPlace E in cofinite, v.abv X.Q ≤ 1 := by
    by_cases hq : X.Q = 0
    · simp [hq]
    filter_upwards [eventual_unit hq] with v hv
    exact hv.le
  filter_upwards [hn,he] with v hv hq
  rw [Input.δ,hx,hy,map_mul,hv,one_mul,max_eq_left hq,log_one,neg_zero]

end Params.Data
end ATG44
