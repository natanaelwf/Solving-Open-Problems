import Lugares113

/-! The product formula and absolute logarithmic height. -/
noncomputable section
namespace D113
open ATG44 NumberField Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E]

namespace Point
variable (X : Point E) (v : FinPlace E)

def term := 12 * log (max 1 (v.abv X.w)) - log (v.abv (X.w^12-1))
    + log (v.abv 12) + 4*log (v.abv X.loss)

lemma term_eq : X.term v = -log (X.adjust v) := by
  have ha := v.abv.pos (sub_ne_zero.mpr X.off)
  have hb : 0 < (max 1 (v.abv X.w))^12 := by positivity
  have hc := v.abv.pos (by norm_num : (12:E) ≠ 0)
  rw [term,adjust,log_div (X.ap_pos v).ne' (pow_pos (abv_nat_pos v X.loss_pos) _).ne',
    log_pow,ap,log_div (div_pos ha hb).ne' hc.ne',log_div ha.ne' hb.ne',log_pow]
  norm_num
  ring

lemma term_le_mass : X.term v ≤ X.mass v := by
  rw [X.term_eq v,mass]
  split
  · exact le_rfl
  · rename_i h
    exact neg_nonpos.mpr <| log_nonneg <| (one_le_div (pow_pos (abv_nat_pos v X.loss_pos) 4)).mpr
      (le_of_not_gt h)

lemma total_term : Total X.term
    (12 * finMax X.w + archLog (X.w^12-1) - log 12 - 4*log X.loss) := by
  have h12 : Total (fun v : FinPlace E => log (v.abv 12)) (-log 12) := by
    simpa using total_nat E 12
  have ht := ((((total_max X.wn).mul 12).sub (total_log (X.w^12-1))).add h12).add
    ((total_nat E X.loss).mul 4)
  convert ht using 1
  · rfl
  unfold archLog
  ring


def Gap (C : ℝ) := ∀ σ : E →+* ℂ, (max 1 ‖σ X.w‖)^12 ≤ exp C * ‖σ (X.w^12-1)‖

lemma large_arch {C : ℝ} (h : X.Gap C) : 12 * archMax X.w ≤ C + archLog (X.w^12-1) := by
  unfold archMax archLog
  rw [Finset.mul_expect,← Fintype.expect_const (ι:=E →+* ℂ) C,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  have hn := (map_ne_zero σ).mpr (sub_ne_zero.mpr X.off)
  have he := log_le_log (by positivity) (h σ)
  rw [log_pow,log_mul (exp_pos _).ne' (norm_ne_zero_iff.mpr hn),log_exp] at he
  simpa using he

lemma mass_lower {C : ℝ} (h : X.Gap C) :
    12 * height X.w - C - log 12 - 4 * log X.loss ≤ wsum X.mass := by
  have hm := X.total_term.le X.total_mass X.term_le_mass
  unfold height
  linarith [X.large_arch h]

def proximity (i : Fin 12) := log (max 1 (v.abv X.w)) - log (v.abv (X.w-X.ζ^i.val))

lemma proximity_total (i : Fin 12) :
    Total (fun a => X.proximity a i) (finMax X.w + archLog (X.w-X.ζ^i.val)) := by
  simpa only [sub_neg_eq_add,proximity,archLog] using (total_max X.wn).sub (total_log (X.w-X.ζ^i.val))

lemma proximity_upper (i : Fin 12) :
    finMax X.w + archLog (X.w-X.ζ^i.val) ≤ height X.w + log 2 := by
  have hz (σ : E →+* ℂ) : ‖σ (X.ζ^i.val)‖ = 1 := by
    rw [map_pow,norm_pow]
    have h := Erdos364.Directions.unit_norm (n:=12) (by decide)
      (show (σ X.ζ)^12=1 by rw [← map_pow,X.pri.pow_eq_one,map_one])
    rw [h,one_pow]
  unfold height
  linarith [arch_unit (x:=X.w) hz]

lemma proximity_nonneg (i : Fin 12) : 0 ≤ X.proximity v i := by
  unfold proximity
  apply sub_nonneg.mpr
  apply log_le_log (v.abv.pos (X.off_pow i.val))
  obtain ⟨σ,hσ⟩ := Erdos364.CoverField.realization v
  rw [abv_hom σ hσ,abv_hom σ hσ,map_sub,map_pow,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg,norm_pow,show ‖σ X.ζ‖ = 1 from (X.map σ).zunit,one_pow,max_comm]

lemma mass_le_proximity (h : X.hotPlace v) : X.mass v ≤ X.proximity v (X.idx v) := by
  rw [mass,ite_eq_left h,proximity]
  have hs := log_le_log (v.abv.pos (X.off_pow _)) ((X.idx_bound v h).trans (X.ap_le_adjust v))
  linarith [log_nonneg (le_max_left 1 (v.abv X.w))]

end Point
end D113
