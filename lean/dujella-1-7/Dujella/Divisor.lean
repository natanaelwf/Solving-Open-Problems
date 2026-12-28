import Dujella.Counting
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! A divisor bound in an integer scale, with arbitrary fixed exponent. -/
noncomputable section
namespace D17
open Finset Filter

private theorem exponent_bound (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ j : ℕ, (j+1)^k ≤ C*2^j := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨(N+1)^k+2,by omega,fun j => ?_⟩
  by_cases h : N ≤ j+1
  · have h1 := (div_lt_iff₀ (show (0:ℝ) < 2^(j+1) by positivity)).mp (hN (j+1) h)
    rw [one_mul] at h1
    have h2 : (j+1)^k < 2^(j+1) := by exact_mod_cast h1
    rw [pow_succ,mul_comm] at h2
    exact h2.le.trans (Nat.mul_le_mul_right _ (by omega))
  · refine le_trans (Nat.pow_le_pow_left (show j+1 ≤ N+1 by omega) k) ?_
    exact le_trans (by omega : (N+1)^k ≤ (N+1)^k+2)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem divisor_power (k : ℕ) : ∃ B : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^k ≤ B*n := by
  obtain ⟨C,hc,hC⟩ := exponent_bound k
  refine ⟨C^(2^k),fun n hn => ?_⟩
  have hprod : ∏ p ∈ n.primeFactors, p^(n.factorization p) = n :=
    Nat.factorization_prod_pow_eq_self hn.ne'
  rw [Nat.card_divisors hn.ne',← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^k then C else 1)*p^(n.factorization p) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      split
      · exact (hC _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hp2 _))
      · rename_i h
        rw [one_mul]
        refine le_trans (Nat.pow_le_pow_left (show n.factorization p + 1 ≤
          2^n.factorization p from Nat.lt_two_pow_self) k) ?_
        rw [← pow_mul,mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (le_of_not_gt h) _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,hprod,← Finset.prod_filter, Finset.prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right hc
      exact (Finset.card_le_card (t:=Finset.range (2^k))
        (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range _)

theorem uniform_divisors (k : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ u^k → n.divisors.card ≤ u := by
  obtain ⟨B,hB⟩ := divisor_power (k+1)
  filter_upwards [eventually_ge_atTop B] with u hu n hn he
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le u) (Nat.succ_ne_zero k)).mp
  rw [pow_succ' u]
  exact (hB n hn).trans (Nat.mul_le_mul hu he)

structure Large (U : ℤ) : Prop where
  bot : 10 ≤ U
  tau : ∀ m : ℕ, 0 < m → (m:ℤ) ≤ U^5000 → (m.divisors.card:ℤ) ≤ U

theorem eventually_large : ∀ᶠ u : ℕ in atTop, Large u := by
  filter_upwards [eventually_ge_atTop 10,uniform_divisors 5000] with u hu hd
  refine ⟨by exact_mod_cast hu,fun m hm he => ?_⟩
  exact_mod_cast hd m hm (by exact_mod_cast he)

namespace Large
variable {U a b : ℤ} {i j : ℕ} (h : Large U)
include h
theorem pos : 0 < U := lt_of_lt_of_le (by decide) h.bot
theorem one : 1 ≤ U := h.pos
theorem rpos : 0 < (U:ℝ) := by exact_mod_cast h.pos
theorem rone : 1 ≤ (U:ℝ) := by exact_mod_cast h.one
theorem grow (he : i ≤ j) : U^i ≤ U^j := pow_le_pow_right₀ h.one he
theorem rgrow (he : i ≤ j) : (U:ℝ)^i ≤ (U:ℝ)^j := pow_le_pow_right₀ h.rone he
theorem plus (ha : a ≤ U^i) (hb : b ≤ U^i) : a+b ≤ U^(i+1) := by
  rw [pow_succ]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ U from le_trans
    (by decide) h.bot) (pow_nonneg h.pos.le i)]
theorem times (ha : |a| ≤ U^i) (hb : |b| ≤ U^j) : |a*b| ≤ U^(i+j) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul ha hb (abs_nonneg _) (pow_nonneg h.pos.le _)
theorem divisors {m : ℤ} (hm : m ≠ 0) (he : |m| ≤ U^5000) :
    size (m.natAbs.divisors : Set ℕ) ≤ U := by
  rw [size_finset]
  have h1 := h.tau m.natAbs (Int.natAbs_pos.mpr hm) (by rwa [Int.natCast_natAbs])
  exact_mod_cast h1
end Large
end D17
