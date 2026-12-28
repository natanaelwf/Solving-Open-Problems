import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Triangular change of basis, including existence and uniqueness. -/
noncomputable section
namespace HLTV
open Finset Polynomial
variable {K : Type} [CommRing K]

def magic (n : ℕ) (μ : ℕ → K) : K[X] :=
  ∑ i ∈ range (n+1), C (μ i) * (X^i * (1+X)^(n-i))

def mu (n : ℕ) (P : K[X]) (j : ℕ) : K :=
  P.coeff j - ∑ i ∈ range j, if _ : i < j then
    mu n P i * ((n-i).choose (j-i) : K) else 0
termination_by j

lemma mu_eq (n : ℕ) (P : K[X]) (j : ℕ) :
    mu n P j = P.coeff j - ∑ i ∈ range j, mu n P i * ((n-i).choose (j-i) : K) := by
  rw [mu]
  congr 1
  exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]

lemma magic_coeff (n : ℕ) (μ : ℕ → K) (j : ℕ) (hj : j ≤ n) :
    (magic n μ).coeff j =
      (∑ i ∈ range j, μ i * ((n-i).choose (j-i) : K)) + μ j := by
  simp only [magic,finsetSum_coeff,coeff_C_mul,coeff_X_pow_mul',coeff_one_add_X_pow]
  have h : range (j+1) ⊆ range (n+1) := range_mono (by omega)
  rw [←sum_subset h (by
    intro i hi hn
    have hh : ¬ i ≤ j := fun he => hn (mem_range.mpr (by omega))
    simp [hh]),sum_range_succ]
  simp only [le_refl,↓reduceIte,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [(mem_range.mp hi).le]

theorem magic_mu {n : ℕ} (P : K[X]) (hP : P.natDegree ≤ n) : magic n (mu n P) = P := by
  ext j
  by_cases hj : j ≤ n
  · rw [magic_coeff n _ _ hj,mu_eq n P j]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega),magic,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),coeff_one_add_X_pow,
    Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem mu_unique {n : ℕ} (P : K[X]) (μ : ℕ → K) (he : magic n μ = P)
    (j : ℕ) (hj : j ≤ n) : μ j = mu n P j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [mu_eq,←he,magic_coeff _ _ _ hj,he]
    have hs : ∑ i ∈ range j, μ i * ((n-i).choose (j-i) : K) =
        ∑ i ∈ range j, mu n P i * ((n-i).choose (j-i) : K) := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hj)]
    rw [hs]
    ring

theorem mu_two (n : ℕ) (P : K[X]) :
    mu n P 2 = P.coeff 2 - (P.coeff 0 * (n.choose 2:K) +
      (P.coeff 1 - P.coeff 0 * (n:K)) * ((n-1:ℕ):K)) := by
  rw [mu_eq, sum_range_succ,sum_range_succ,sum_range_zero,mu_eq n P 1,
    sum_range_succ,sum_range_zero,mu_eq n P 0,sum_range_zero]
  simp

end HLTV
