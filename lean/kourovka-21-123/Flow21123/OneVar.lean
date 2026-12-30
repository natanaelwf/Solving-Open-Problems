import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Truncated exponentials and logarithms

For an element `f` of a `ℚ`-algebra put `expP N f = Σ_{i≤N} f^i/i!`, `plusP N f = expP N f - 1`
and `logP N f = Σ_{0<i≤N} (-1)^{i-1} f^i/i`. The one-variable identities are proved in `ℚ[t]`
modulo `t^{N+1}`, by comparing derivatives.
-/

namespace Flow
noncomputable section
open Finset

section general
variable {R S : Type*} [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S]
def expTerm (f : R) (j : ℕ) : R := (j.factorial : ℚ)⁻¹ • f^j
def expP (N : ℕ) (f : R) : R := ∑ i ∈ range (N+1), expTerm f i
/-- The exponential without its constant term. -/
def plusP (N : ℕ) (f : R) : R := ∑ i ∈ range N, expTerm f (i+1)
def logTerm (f : R) (j : ℕ) : R := ((-1)^j*((j+1 : ℕ):ℚ)⁻¹) • f^(j+1)
def logP (N : ℕ) (f : R) : R := ∑ i ∈ range N, logTerm f i

@[simp] lemma term0 (f : R) : expTerm f 0 = 1 := by simp [expTerm]
@[simp] lemma term1 (f : R) : expTerm f 1 = f := by simp [expTerm]
lemma expP_eq (N : ℕ) (f : R) : expP N f = 1 + plusP N f := by
  rw [expP,sum_range_succ',term0,plusP,add_comm]
lemma expP_zero (N : ℕ) : expP N (0 : R) = 1 := by
  rw [expP_eq,plusP,sum_eq_zero (by intros; simp [expTerm]),add_zero]
lemma map_expP (φ : R →ₐ[ℚ] S) (N : ℕ) (f : R) : φ (expP N f) = expP N (φ f) := by
  simp only [expP,expTerm,map_sum,map_smul,map_pow]
lemma map_plusP (φ : R →ₐ[ℚ] S) (N : ℕ) (f : R) : φ (plusP N f) = plusP N (φ f) := by
  simp only [plusP,expTerm,map_sum,map_smul,map_pow]
lemma map_logP (φ : R →ₐ[ℚ] S) (N : ℕ) (f : R) : φ (logP N f) = logP N (φ f) := by
  simp only [logP,logTerm,map_sum,map_smul,map_pow]
end general

/-! ## The one-variable identities -/

namespace OneVar
open Polynomial
variable (N : ℕ)

lemma dvd_of_derivative {d : ℚ[X]} (h : X^N ∣ derivative d) (h0 : d.coeff 0 = 0) :
    X^(N+1) ∣ d := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  obtain _|k := k
  · exact h0
  have := h k (by omega)
  rw [coeff_derivative] at this
  exact (mul_eq_zero.mp this).resolve_right (by positivity)

lemma dlog (a : ℚ[X]) : (1+a) * derivative (logP N a) = (1-(-a)^N) * derivative a := by
  have h : derivative (logP N a) = (∑ i ∈ range N, (-a)^i) * derivative a := by
    simp only [logP,logTerm,map_sum,sum_mul,derivative_smul,derivative_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel,neg_pow a i]
    have hi : ((i+1:ℕ):ℚ) ≠ 0 := by positivity
    rw [show (C ((i+1:ℕ):ℚ)) * a^i * derivative a = ((i+1:ℕ):ℚ) • (a^i*derivative a) by
      rw [smul_eq_C_mul,mul_assoc],← mul_smul,mul_assoc ((-1:ℚ)^i),inv_mul_cancel₀ hi,mul_one,
      smul_eq_C_mul]
    simp [mul_assoc]
  have hg := mul_neg_geom_sum (-a) N
  rw [h,← mul_assoc,← hg]
  ring

lemma dexp (a : ℚ[X]) :
    derivative (plusP N a) = (expP N a - expTerm a N) * derivative a := by
  rw [expP,sum_range_succ,add_sub_cancel_right,plusP]
  simp only [expTerm,map_sum,sum_mul,derivative_smul,derivative_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel]
  have hi : ((i+1:ℕ):ℚ) ≠ 0 := by positivity
  have hf : (i.factorial:ℚ) ≠ 0 := by positivity
  rw [show (C ((i+1:ℕ):ℚ)) * a^i * derivative a = ((i+1:ℕ):ℚ) • (a^i*derivative a) by
      rw [smul_eq_C_mul,mul_assoc],← mul_smul,smul_mul_assoc]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

lemma coeff_zero_of_dvd {a : ℚ[X]} (h : X ∣ a) : a.coeff 0 = 0 := X_dvd_iff.mp h

lemma plus_dvd {a : ℚ[X]} (h : X ∣ a) : X ∣ plusP N a :=
  dvd_sum fun i _ => by
    rw [expTerm,smul_eq_C_mul]; exact (h.trans (dvd_pow_self _ (Nat.succ_ne_zero i))).mul_left _
lemma log_dvd {a : ℚ[X]} (h : X ∣ a) : X ∣ logP N a :=
  dvd_sum fun i _ => by
    rw [logTerm,smul_eq_C_mul]; exact (h.trans (dvd_pow_self _ (Nat.succ_ne_zero i))).mul_left _

/-- `log (exp t) = t` modulo `t^{N+1}`. -/
theorem log_exp : X^(N+1) ∣ logP N (plusP N X) - (X:ℚ[X]) := by
  have hP : (X:ℚ[X]) ∣ plusP N X := plus_dvd N dvd_rfl
  apply dvd_of_derivative
  · have h1 := dlog N (plusP N X)
    rw [dexp,derivative_X,mul_one,expP_eq] at h1
    have hd : X^N ∣ (1+plusP N X) * derivative (logP N (plusP N X) - (X:ℚ[X])) := by
      rw [map_sub,mul_sub,h1,derivative_X]
      rw [show (1-(-plusP N X)^N)*(1+plusP N X-expTerm X N)-(1+plusP N X)*1 =
        (-plusP N X)^N*(-(1+plusP N X-expTerm X N)) + -expTerm (X:ℚ[X]) N by ring]
      refine dvd_add ((pow_dvd_pow_of_dvd (dvd_neg.mpr hP) N).mul_right _) (dvd_neg.mpr ?_)
      rw [expTerm,smul_eq_C_mul]; exact dvd_mul_left _ _
    refine IsCoprime.dvd_of_dvd_mul_left (IsCoprime.pow_left ?_) hd
    obtain ⟨Q,hQ⟩ := hP
    exact ⟨-Q,1,by rw [hQ]; ring⟩
  · rw [coeff_sub,coeff_zero_of_dvd (log_dvd N hP),coeff_X_zero,sub_zero]

/-- `exp (log (1+t)) = 1+t` modulo `t^{N+1}`. -/
theorem exp_log : X^(N+1) ∣ plusP N (logP N X) - (X:ℚ[X]) := by
  have hL : (X:ℚ[X]) ∣ logP N X := log_dvd N dvd_rfl
  set d := plusP N (logP N X) - (X:ℚ[X]) with hd
  have h0 : d.coeff 0 = 0 := by
    rw [hd,coeff_sub,coeff_zero_of_dvd (plus_dvd N hL),coeff_X_zero,sub_zero]
  have h : X^N ∣ (1+X)*derivative d - d := by
    have h1 := dlog N (X:ℚ[X])
    rw [derivative_X,mul_one] at h1
    have e : (1+X)*derivative d - d =
        (-X)^N*(-(expP N (logP N X) - expTerm (logP N X) N)) - expTerm (logP N (X:ℚ[X])) N := by
      rw [hd,map_sub,derivative_X,dexp]
      rw [show (1+X)*((expP N (logP N X) - expTerm (logP N X) N)*derivative (logP N X) - 1)
          - (plusP N (logP N X) - (X:ℚ[X])) =
        (expP N (logP N X) - expTerm (logP N X) N)*((1+X)*derivative (logP N X))
          - (1+plusP N (logP N X)) by ring,h1,← expP_eq]
      ring
    rw [e]
    refine dvd_sub ((pow_dvd_pow_of_dvd (dvd_neg.mpr dvd_rfl) N).mul_right _) ?_
    rw [expTerm,smul_eq_C_mul]; exact (pow_dvd_pow_of_dvd hL N).mul_left _
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hc := h k (by omega)
    have ik := ih (by omega)
    rw [coeff_sub,add_mul,one_mul,coeff_add,coeff_derivative,ik,sub_zero] at hc
    have hx : (X*derivative d).coeff k = 0 := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul,coeff_derivative,ik,zero_mul]
    rw [hx,add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_right (by positivity)

end OneVar

end
end Flow
