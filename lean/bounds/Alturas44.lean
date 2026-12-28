import Lugares44

/-! The product formula and absolute logarithmic height. -/
noncomputable section
namespace ATG44
open NumberField Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Weighted
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E]

def archLog (x : E) := 𝔼 σ : E →+* ℂ, log ‖σ x‖
def archMax (x : E) := 𝔼 σ : E →+* ℂ, log (max 1 ‖σ x‖)
def finMax (x : E) := wsum (fun v : FinPlace E => log (max 1 (v.abv x)))
def height (x : E) := finMax x + archMax x

lemma total_nat (E : Type) [Field E] [NumberField E] (n : ℕ) :
    Total (fun v : FinPlace E => log (v.abv (n:E))) (-log (n:ℝ)) := by
  simpa only [map_natCast,Complex.norm_natCast,Fintype.expect_const] using total_log (n:E)

lemma total_max {x : E} (hx : x ≠ 0) :
    Total (fun v : FinPlace E => log (max 1 (v.abv x))) (finMax x) := by
  apply total_wsum'
  filter_upwards [eventual_unit hx] with v hv
  simp [hv]

lemma fin_nonneg {x : E} (hx : x ≠ 0) : 0 ≤ finMax x :=
  total_zero.le (total_max hx) (fun _v => log_nonneg (le_max_left _ _))

lemma arch_nonneg (x : E) : 0 ≤ archMax x :=
  Finset.le_expect Finset.univ_nonempty (fun _σ _ => log_nonneg (le_max_left _ _))

lemma height_nonneg {x : E} (hx : x ≠ 0) : 0 ≤ height x :=
  add_nonneg (fin_nonneg hx) (arch_nonneg x)

lemma arch_unit {x y : E} (hy : ∀ σ : E →+* ℂ, ‖σ y‖ = 1) :
    archLog (x-y) ≤ archMax x + log 2 := by
  unfold archLog archMax
  rw [← Fintype.expect_const (ι := E →+* ℂ) (log 2),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  rw [map_sub]
  by_cases h : σ x - σ y = 0
  · rw [h,norm_zero,log_zero]
    exact add_nonneg (log_nonneg (le_max_left _ _)) (log_nonneg (by norm_num))
  rw [← log_mul (by positivity) (by norm_num)]
  apply log_le_log (norm_pos_iff.mpr h)
  apply (norm_sub_le _ _).trans
  rw [hy]
  linarith [le_max_left (1:ℝ) ‖σ x‖,le_max_right (1:ℝ) ‖σ x‖]

lemma arch_one {x : E} : archLog (x+1) ≤ archMax x + log 2 := by
  rw [← sub_neg_eq_add]
  exact arch_unit (fun σ => by simp)

lemma log_max_abs {r : ℝ} (hr : 0 < r) :
    |log r| = 2 * log (max 1 r) - log r := by
  rcases le_total 1 r with h|h
  · rw [max_eq_right h,abs_of_nonneg (log_nonneg h)];ring
  · rw [max_eq_left h,log_one,abs_of_nonpos (log_nonpos hr.le h)];ring

lemma arch_gap {x : E} (hx : x ≠ 0) (l : ℝ)
    (h : ∀ σ : E →+* ℂ, l ≤ |log ‖σ x‖|) :
    l ≤ 2 * height x := by
  have hl : l ≤ 2 * archMax x - archLog x := by
    unfold archMax archLog
    rw [Finset.mul_expect,← Finset.expect_sub_distrib]
    refine Finset.le_expect Finset.univ_nonempty fun σ _ => ?_
    rw [← log_max_abs (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx))]
    exact h σ
  have hf : -archLog x ≤ finMax x := by
    exact (total_log x).le (total_max hx) (fun v => log_le_log (v.abv.pos hx) (le_max_right _ _))
  unfold height
  linarith [fin_nonneg hx]

variable {P : Params}
namespace Params.Data
variable (X : P.Data E) (v : FinPlace E)

def term := 12 * log (max 1 (v.abv X.w)) - log (v.abv (X.w^12-1))
    + log (v.abv 12) + 4*log (v.abv P.loss)

lemma term_eq : X.term v = -log (X.ap v)+4*log (v.abv P.loss) := by
  have ha := v.abv.pos (sub_ne_zero.mpr X.off)
  have hb : 0 < (max 1 (v.abv X.w))^12 := by positivity
  have hc := v.abv.pos (by norm_num : (12:E) ≠ 0)
  rw [term,ap,log_div (div_pos ha hb).ne' hc.ne',log_div ha.ne' hb.ne',log_pow]
  norm_num
  ring

lemma term_le_mass : X.term v ≤ X.mass v := by
  rw [X.term_eq v,mass]
  split
  · linarith [log_nonpos (v.abv.nonneg (P.loss:E)) (abv_nat v P.loss)]
  · rename_i h
    have ht := log_le_log (pow_pos (abv_nat_pos v P.loss_pos) 4)
      (le_of_not_gt (show ¬X.ap v < v.abv P.loss ^ 4 from h))
    rw [log_pow] at ht
    norm_num at ht
    linarith

lemma total_term : Total X.term
    (12 * finMax X.w + archLog (X.w^12-1) - log 12 - 4*log P.loss) := by
  have h12 : Total (fun v : FinPlace E => log (v.abv 12)) (-log 12) := by
    simpa using total_nat E 12
  have ht := ((((total_max X.wn).mul 12).sub (total_log (X.w^12-1))).add h12).add
    ((total_nat E P.loss).mul 4)
  convert ht using 1
  · rfl
  unfold archLog
  ring


def Far := ∀ σ : E →+* ℂ, ‖σ X.w‖ ≤ 1/2 ∨ 2 ≤ ‖σ X.w‖

lemma large_gap (h : X.Far) (σ : E →+* ℂ) :
    (max 1 ‖σ X.w‖)^12 ≤ 2*‖σ (X.w^12 - 1)‖ := by
  rw [map_sub,map_pow,map_one]
  rcases h σ with hh|hh
  · rw [max_eq_left (by linarith : ‖σ X.w‖ ≤ 1),one_pow,norm_sub_rev]
    have ha := norm_sub_norm_le (1:ℂ) (σ X.w ^ 12)
    rw [norm_one,norm_pow] at ha
    have ht := pow_le_pow_left₀ (norm_nonneg _) hh 12
    linarith
  · rw [max_eq_right (by linarith : 1 ≤ ‖σ X.w‖)]
    have ha := norm_sub_norm_le (σ X.w^12) (1:ℂ)
    rw [norm_one,norm_pow] at ha
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 12
    linarith

lemma large_arch (h : X.Far) : 12 * archMax X.w ≤ log 2 + archLog (X.w^12-1) := by
  unfold archMax archLog
  rw [Finset.mul_expect,← Fintype.expect_const (ι:=E →+* ℂ) (log 2),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  have hn := (map_ne_zero σ).mpr (sub_ne_zero.mpr X.off)
  have he := log_le_log (by positivity) (X.large_gap h σ)
  rw [log_pow,log_mul (by norm_num) (norm_ne_zero_iff.mpr hn)] at he
  simpa using he

lemma mass_lower (h : X.Far) :
    12 * height X.w - log 2 - log 12 - 4 * log P.loss ≤ wsum X.mass := by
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
  have hs := log_le_log (v.abv.pos (X.off_pow _)) (X.idx_bound v h)
  linarith [log_nonneg (le_max_left 1 (v.abv X.w))]

end Params.Data
end ATG44
