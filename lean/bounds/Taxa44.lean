import Linhas44
import Espectral44

noncomputable section
namespace ATG44
open Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted Real Filter Relative Quadratic
open scoped Classical BigOperators Matrix ComplexConjugate
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {P : Params}

lemma arch_unit_log {r : E} (hr : r^2=3) :
    (𝔼 σ : E →+* ℂ, log ‖σ (2+r)‖) = 0 := by
  have hh (v : FinPlace E) : v.abv (2+r) = 1 := by
    apply (pow_left_inj₀ (v.abv.nonneg _) zero_le_one v.deg_pos.ne').mp
    rw [one_pow,v.abv_pow_deg,plus_finite hr]
  have h := (total_log (2+r)).unique (total_zero.congr (fun v => by rw [hh v,log_one]))
  exact neg_eq_zero.mp h

namespace Params.Data
variable (X : P.Data E) {r : 𝓞 F} (hr : r^2=3) (hr' : algebraMap F E (r:F) = X.r)
  (s : Input F E) (v : FinPlace E)

omit [NumberField E] in
lemma target_form (σ : E →+* ℂ) (i : Fin 12) :
    let x := σ (embed X.hr (basis i).x)
    let y := σ (embed X.hr (basis i).y)
    x^2-σ X.r*x*y+y^2 = (σ (2+X.r))^i.val := by
  have he := congrArg (σ.comp (embed X.hr)) (flag_form i.val)
  simp only [RingHom.comp_apply,map_pow,map_add,map_sub,map_mul,map_ofNat,embed_root] at he
  rw [map_add,map_ofNat]
  exact he

include hr' in
lemma fee_formula (h : X.hotPlace v) (σ : E →+* ℂ) {a : ℝ} (ha : 0 < a) :
    (X.marker hr v).fee σ ((a:ℂ) • Gram.form (σ X.r)) =
      (log 2 + ((X.idx v).val:ℝ) * log ‖σ (2+X.r)‖) / 2 := by
  let z := fun i => σ ((X.marker hr v).α E i)
  obtain ⟨h0,h1⟩ := X.alpha hr hr' v h
  have h0' : z 0 = σ (embed X.hr (basis (X.idx v)).x) := congrArg σ h0
  have h1' : z 1 = σ (embed X.hr (basis (X.idx v)).y) := congrArg σ h1
  have hs : (σ X.r)^2 = 3 := by rw [← map_pow,X.hr,map_ofNat]
  have hd := Gram.metric hs ha z (by rw [h0'];exact real_embed X.hr σ _)
    (by rw [h1'];exact real_embed X.hr σ _)
  rw [h0',h1',X.target_form σ (X.idx v)] at hd
  have hp : 0 < ‖σ (2+X.r)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (left_ne_zero_of_mul_eq_one (plus_unit X.hr)))
  unfold Relative.Flag.fee
  dsimp only
  rw [Gram.det_form hs,hd,norm_pow,norm_div,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.norm_ofNat,
    log_div (by positivity) ha.ne',log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  push_cast
  ring

include hr' in
lemma flat_fee (hf : ∀ v, s.flag v = X.marker hr v)
    (hM : ∀ σ, ∃ a : ℝ, 0 < a ∧ s.flatXi σ = (a:ℂ) • Gram.form (σ X.r))
    (h : X.hotPlace v) : s.flatS v = log 2/2 := by
  have hh (σ : E →+* ℂ) :
      (s.flag v).fee σ (s.flatXi σ) =
        (1/2:ℝ) * (log 2 + ((X.idx v).val:ℝ)*log ‖σ (2+X.r)‖) := by
    obtain ⟨a,ha,hA⟩ := hM σ
    rw [hA,hf v,X.fee_formula hr hr' v h σ ha]
    ring
  unfold Input.flatS
  simp_rw [hh]
  rw [← Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.mul_expect,arch_unit_log X.hr]
  ring

end Params.Data
end ATG44
