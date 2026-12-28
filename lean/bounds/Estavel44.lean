import Alturas44
import Bandeiras44
import JSP300.StabilityLines

noncomputable section
namespace ATG44.Params.Data
open Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted Stability Quadratic Real Filter
open scoped Classical
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {P : Params} (X : P.Data E) {r : 𝓞 F} (hr : r^2 = 3)
  (hr' : algebraMap F E (r:F) = X.r)

include hr' in
lemma label_unique (z : Fin 2 → E) (hz : z ≠ 0) :
    ∃ i : Fin 12, ∀ v, X.hotPlace v → (X.marker hr v).cross z = 0 → X.idx v = i := by
  by_cases h : ∃ v, X.hotPlace v ∧ (X.marker hr v).cross z = 0
  · obtain ⟨v,hv,hcv⟩ := h
    have hn : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra! hh
      exact hz (funext fun j => by fin_cases j <;> simp [hh])
    have he (b : FinPlace E) (hb : X.hotPlace b) (hc : (X.marker hr b).cross z = 0) :
        incident (embed X.hr) sq_root (z 0) (z 1) (X.idx b) := by
      obtain ⟨ha,ha'⟩ := X.alpha hr hr' b hb
      rw [Relative.Flag.cross,ha,ha',basis] at hc
      unfold incident
      linear_combination -hc
    exact ⟨X.idx v,fun b hb hc => unique_direction (embed X.hr) sq_root X.pri
      (by rw [embed_root];exact X.hz) hn (he b hb hc) (he v hv hcv)⟩
  · exact ⟨0,fun a ha hc => (h ⟨a,ha,hc⟩).elim⟩

include hr' in
lemma stable (hs : Relative.band.width < wsum X.mass / 2 - height X.w - log 2) :
    Relative.Stable (X.marker hr) := by
  refine ⟨_,hs,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := X.label_unique hr hr' z hz
  let g : FinPlace E → ℝ := fun v =>
    if (X.marker hr v).cross z = 0 then -X.mass v/2 else X.mass v/2
  have hg : Total g (wsum g) := by
    apply total_wsum'
    filter_upwards [X.total_mass.eventually] with v hv
    simp [g,hv]
  have hl := (X.total_mass.div 2).sub (X.proximity_total i)
  have hm : wsum X.mass / 2 - (finMax X.w + archLog (X.w-X.ζ^i.val)) ≤ wsum g := by
    apply hl.le hg
    intro v
    have hp := X.proximity_nonneg v i
    dsimp only [g]
    split
    · rename_i hc
      by_cases ha : X.hotPlace v
      · have hh := X.mass_le_proximity v ha
        rw [hi v ha hc] at hh
        linarith
      · rw [mass,ite_eq_right ha]
        linarith
    · linarith
  change _ ≤ wsum g
  linarith [X.proximity_upper i]

end ATG44.Params.Data
