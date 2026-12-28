import Dujella.Cubic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Evaluation of the one-dimensional integrals used for the cubic region. -/
noncomputable section
namespace D17.Slice
open Set Real MeasureTheory

def weight (p y : ℝ) : ℝ := (y*(1-y))^p
def beta (p : ℝ) := Gamma (p+1)^2 / Gamma (p+1+(p+1))

theorem beta_eval {p : ℝ} (hp : -1 < p) :
    IntegrableOn (weight p) (Ioo 0 1) ∧ (∫ y in Ioo (0:ℝ) 1, weight p y) = beta p := by
  let z : ℂ := ↑(p+1)
  let f (y : ℝ) := (y:ℂ)^(z-1)*(1-(y:ℂ))^(z-1)
  have hz : 0 < z.re := by simp [z]; linarith
  have he : EqOn f (fun y => (weight p y:ℂ)) (Ioc 0 1) := by
    intro y hy
    have h1 := hy.1.le
    have h2 := sub_nonneg.mpr hy.2
    dsimp only [f,z,weight]
    rw [Real.mul_rpow h1 h2,Complex.ofReal_mul,Complex.ofReal_cpow h1,Complex.ofReal_cpow h2]
    push_cast
    simp
  have hi : IntegrableOn f (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hz hz)
  have he' : Complex.betaIntegral z z = ↑(∫ y in Ioc (0:ℝ) 1, weight p y) := by
    rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioc he
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  constructor
  · exact (hi.congr_fun he measurableSet_Ioc).re
  · have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hz hz
    rw [he',show z+z = ↑(p+1+(p+1)) by simp [z],Complex.Gamma_ofReal,
      Complex.Gamma_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_inj] at h
    have hp' : 0 < p+1+(p+1) := by linarith
    rw [beta,eq_div_iff (Gamma_pos_of_pos hp').ne',mul_comm,sq]
    exact h.symm

def arch := Gamma (1/3)^2 / (2 * Gamma (2/3))

theorem beta_main : beta (-(2/3)) = 2*arch := by
  unfold beta arch
  rw [show -(2/3:ℝ)+1 = 1/3 by norm_num,show (1/3:ℝ)+1/3 = 2/3 by norm_num]
  ring

theorem gamma_identity : arch * 6 / π^2 = 4 / Gamma (2/3)^3 := by
  have h := Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1:ℝ)-1/3=2/3 by norm_num,mul_one_div,sin_pi_div_three] at h
  have h1 := congrArg (· ^ 2) h
  dsimp only at h1
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num)] at h1
  have hg := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 2/3)
  unfold arch
  field_simp
  linarith only [congrArg (fun t => t * Gamma (2/3)) h1]

end D17.Slice
