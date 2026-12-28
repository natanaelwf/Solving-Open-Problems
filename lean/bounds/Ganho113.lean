import Estavel113
import Espectral44

/-! From the weights and denominator terms to the global inequality. -/
noncomputable section
namespace D113
open ATG44 Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted Real Filter Relative
open scoped Classical BigOperators
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E]

namespace Point
variable (X : Point E) {r : 𝓞 F} (hr : r^2 = 3) (v : FinPlace E)

omit [Algebra F E] in
lemma mass_pos (h : X.hotPlace v) : 0 < X.mass v := by
  rw [mass,ite_eq_left h]
  exact neg_pos.mpr (log_neg (X.adjust_pos v) (X.adjust_lt v h))

omit [Algebra F E] in
lemma gain : 0.84 * X.mass v + band.width*log (v.abv X.loss) ≤
    (X.marker hr v).psi - X.mass v*log 2 := by
  rw [Relative.Flag.psi,Relative.psi]
  change _ ≤ Stability.psi (X.mass v) (X.charge v) (X.mass v) - _
  have h0 := log_nonpos (v.abv.nonneg _) (abv_nat v X.loss)
  by_cases h : X.hotPlace v
  · rw [charge,ite_eq_left h]
    refine le_trans ?_ (gain_est _ (X.mass_pos v h))
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by linarith [width_est.1]) h0)
  · rw [charge,ite_eq_right h,mass,ite_eq_right h,Stability.inactive_score,min_eq_right h0,width]
    simp

omit [Algebra F E] in
lemma zero_gain (hc : ¬X.hotPlace v) (hu : v.abv (X.loss:E) = 1) :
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

end Point
end D113
