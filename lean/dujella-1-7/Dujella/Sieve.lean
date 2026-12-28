import Dujella.Area
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section
namespace D17
open ArithmeticFunction Set
variable {f : Cost}

theorem mobius_delta {a m : ℕ} (ha : 0 < a) (hm : a ≤ m) :
    (∑ d ∈ Finset.Icc 1 m, if d ∣ a then (moebius d:ℝ) else 0) =
      if a = 1 then (1:ℝ) else 0 := by
  have eq : (Finset.Icc 1 m).filter (fun d => d ∣ a) = a.divisors := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,ha.ne'⟩
    · exact fun h => ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
        (Nat.le_of_dvd ha h.1).trans hm⟩,h.1⟩
  rw [← Finset.sum_filter,eq,← Int.cast_sum,← coe_zeta_mul_apply,
    coe_zeta_mul_moebius,one_apply]
  split <;> simp

theorem Shape.outside (h : Shape f) (P : Mask) {x : ℝ} (_hx : 0 ≤ x)
    {d : ℕ} (hd : d ∉ Finset.Icc 1 ⌊x⌋₊) :
    count f P (x/(d:ℝ)^2) = 0 := by
  apply h.lt_one
  by_cases he : d = 0
  · simp [he]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr he
  have hdx : x < (d:ℝ) := lt_of_not_ge (fun hl => hd (Finset.mem_Icc.mpr ⟨hd1,Nat.le_floor hl⟩))
  have hd2 : 1 ≤ (d:ℝ) := by exact_mod_cast hd1
  exact (div_lt_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr (by nlinarith)

theorem Shape.sieve (h : Shape f) (P : Mask) {x : ℝ} (hx : 0 ≤ x) :
    count f (cop P) x = ∑' d : ℕ, (moebius d:ℝ) *
      count f (fun p => P (scale d p)) (x/(d:ℝ)^2) := by
  rw [tsum_eq_sum (s:=Finset.Icc 1 ⌊x⌋₊) (fun d hd => by rw [h.outside _ hx hd,mul_zero])]
  have he : grid f (cop P) x = {v ∈ grid f P x | content v = 1} := by
    ext v
    simp only [grid,cop,mem_setOf_eq]
    tauto
  have hf := h.finite P x
  rw [count,he,size_filter hf]
  calc
    _ = ∑ p ∈ hf.toFinset, ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        if d ∣ content p then (moebius d:ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hh := hf.mem_toFinset.mp hp
      exact (mobius_delta hh.1.content_pos (Finset.mem_Icc.mp (h.content_bound hh)).2).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← h.scale_bij P x hd1, size_filter hf,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp

theorem Shape.by_content (h : Shape f) {x : ℝ} (hx : 0 ≤ x) :
    count f full x = ∑' d : ℕ, count f (cop full) (x/(d:ℝ)^2) := by
  rw [tsum_eq_sum (s:=Finset.Icc 1 ⌊x⌋₊) (fun _ hd => h.outside _ hx hd)]
  rw [count,size_fibers (h.fin x) content (Finset.Icc 1 ⌊x⌋₊) (fun _ hv => h.content_bound hv)]
  exact Finset.sum_congr rfl fun d hd => h.gcd_bij x (Finset.mem_Icc.mp hd).1

end D17
