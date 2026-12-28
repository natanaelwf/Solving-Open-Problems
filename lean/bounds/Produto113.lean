import Sinais113
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {u : (K →+* ℂ) → ℝ} {t H : ℝ}

structure Strip (K : Type) [Field K] [NumberField K] (u : (K →+* ℂ) → ℝ) (t H : ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ u σ
  width : 0 ≤ t
  large : 8*deg K ≤ H
  thin : deg K*t ≤ H/2
  high : ∃ σ, H ≤ u σ

lemma log24 : log 24 < 4 := by
  have he := log_le_log (by norm_num : (0:ℝ)<24) (by norm_num : (24:ℝ)≤2^5)
  rw [log_pow] at he
  push_cast at he
  linarith [log_two_lt_d9]

lemma Strip.small_prod (h : Strip K u t H) : (∏ σ, 24*exp (-u σ+t)) < 1 := by
  obtain ⟨σ,hσ⟩ := h.high
  have he := single_le_sum (s:=univ) (f:=u) (fun i _ => h.nonneg i) (mem_univ σ)
  have hd := mul_lt_mul_of_pos_left log24 (Nat.cast_pos.mpr (deg_pos K) : 0 < (deg K:ℝ))
  rw [←exp_log (by norm_num : (0:ℝ)<24)]
  simp_rw [←exp_add]
  rw [←exp_sum,exp_lt_one_iff,sum_add_distrib,sum_add_distrib,sum_neg_distrib,
    sum_const,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,nsmul_eq_mul]
  change (deg K:ℝ)*log 24 + (-∑ i, u i + deg K*t) < 0
  linarith only [h.large,h.thin,hσ,he,hd]

def FitsBin (u : (K →+* ℂ) → ℝ) (t : ℝ) (x : K) := ∀ σ, InBin (u σ) t (σ x)
def colors (a : Fin 3 → K) (x : K) (p : Fin 3 → K) (σ : K →+* ℂ) (i : Fin 3) :=
  sign (σ (a i)) (σ x) (σ (p i))

variable {a p q r : Fin 3 → K} {x y z : K}

omit [NumberField K] in
lemma column_at (ha : ∀ i, FitsBin u t (a i)) (hx : FitsBin u t x)
    (hp : ∀ i, p i^2=a i*x+1) {s : (K →+* ℂ) → Fin 3 → Bool} (hc : colors a x p = s)
    (σ : K →+* ℂ) :
    Approx (fun i => oriented (s σ i) (σ (a i))) (rt (σ x)) (σ ∘ p) (u σ) t := by
  apply column (fun i => ha i σ) (hx σ)
  · intro i
    rw [Function.comp_apply,←map_pow,hp,map_add,map_mul,map_one]
  · rw [←hc];intro i;rfl

omit [NumberField K] in
lemma int_column (ha : ∀ i, IsIntegral ℤ (a i)) (hx : IsIntegral ℤ x)
    (hp : ∀ i, p i^2=a i*x+1) : ∀ i, IsIntegral ℤ (p i) :=
  fun i => IsIntegral.of_pow (n:=2) (by decide)
    (by rw [hp];exact ((ha i).mul hx).add isIntegral_one)

theorem Strip.exclude (h : Strip K u t H) (hi : Function.Injective a)
    (ha : ∀ i, FitsBin u t (a i)) (ha' : ∀ i, IsIntegral ℤ (a i))
    (hx : FitsBin u t x) (hy : FitsBin u t y) (hz : FitsBin u t z)
    (hx' : IsIntegral ℤ x) (hy' : IsIntegral ℤ y) (hz' : IsIntegral ℤ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : ∀ i, p i^2=a i*x+1) (hq : ∀ i, q i^2=a i*y+1) (hr : ∀ i, r i^2=a i*z+1)
    {s : (K →+* ℂ) → Fin 3 → Bool} (hps : colors a x p = s) (hqs : colors a y q = s)
    (hrs : colors a z r = s) : False := by
  have hn := det_ne hi hxy hxz hyz hp hq hr
  have hint := int_det (int_column ha' hx' hp) (int_column ha' hy' hq) (int_column ha' hz' hr)
  apply h.small_prod.not_ge
  apply (prod_lower hint hn).trans
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => ?_)
  rw [map_det]
  exact approx_det (h.nonneg σ) h.width (column_at ha hx hp hps σ)
    (column_at ha hy hq hqs σ) (column_at ha hz hr hrs σ)

end D113
