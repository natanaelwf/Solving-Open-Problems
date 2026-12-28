import Dujella.ResidueRatio

/-! A finite rational expression for the congruence factor. -/
namespace Dujella
open D17

def localPairs (q : ℕ) : Finset Vec :=
  (Finset.range q ×ˢ Finset.range q).filter (fun v =>
    Nat.Coprime (Nat.gcd (v.1+1) (v.2+1)) q)

def accepted (k t : ℕ) : Finset Vec :=
  (localPairs (k^2)).filter (fun v => k^2 ∣ 4*t^3*cubic (v.1+1,v.2+1)^2)

def delta (k : ℕ) : ℚ :=
  (∑ i ∈ Finset.Icc 1 (k^2), ((accepted k i).card : ℚ) / (localPairs (k^2)).card) / (k^2:ℕ)

noncomputable section
open Real

theorem pairs_size (q : ℕ) :
    size (residues q (restricted q full)) = ((localPairs q).card:ℝ) := by
  rw [← size_finset]
  congr 1
  ext v
  simp [residues,box,restricted,full,content,localPairs]

theorem accepted_size (k t : ℕ) :
    size (residues (k^2) (restricted (k^2) (pass k t))) = ((accepted k t).card:ℝ) := by
  rw [← size_finset]
  congr 1
  ext v
  simp only [residues,box,restricted,pass,content,localPairs,accepted,Set.mem_setOf_eq,
    Finset.mem_coe,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  tauto

theorem delta_formula (k : ℕ) (hk : 0 < k) :
    average cusp (k^2) (pass k) = 4 / Gamma (2/3)^3 * (delta k:ℝ) := by
  unfold average delta
  push_cast
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [density_ratio cusp_shape (pow_pos hk 2) (pass_period k i) (pass_units k i),
    primitive_cusp,pairs_size,accepted_size]
  ring

theorem delta_pos (k : ℕ) (hk : 0 < k) : 0 < delta k := by
  have h := cube_average_pos hk
  rw [delta_formula k hk] at h
  have h2 := Gamma_pos_of_pos (show (0:ℝ)<2/3 by norm_num)
  exact_mod_cast (pos_of_mul_pos_right h (by positivity))

theorem delta_le_one (k : ℕ) (hk : 0 < k) : delta k ≤ 1 := by
  have hq : 0 < k^2 := pow_pos hk _
  have h0 : (0:ℚ) < (localPairs (k^2)).card := by
    have h := res_nonzero hq
    rw [pairs_size] at h
    exact_mod_cast (Nat.cast_pos (α:=ℝ)).mp h
  apply (div_le_iff₀ (by positivity : (0:ℚ) < (↑(k^2:ℕ):ℚ))).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 (k^2), (1:ℚ) := by
      refine Finset.sum_le_sum (fun i _ => (div_le_iff₀ h0).mpr ?_)
      rw [one_mul]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = _ := by simp

theorem scale_identity (k : ℕ) :
    4 * root3 ((k:ℝ)^2/4) = (2:ℝ)^(4/3:ℝ) * (k:ℝ)^(2/3:ℝ) := by
  have hp := root3_nn (by positivity : 0 ≤ (k:ℝ)^2/4)
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,root3_pow (by positivity),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  norm_num
  ring

theorem coefficientC_formula (k : ℕ) (hk : 0 < k) :
    coefficientC k = (2:ℝ)^(4/3:ℝ) / (3*Gamma (2/3)^3) * (k:ℝ)^(2/3:ℝ) * delta k := by
  rw [coefficientC,delta_formula k hk]
  calc
    _ = (4 * root3 ((k:ℝ)^2/4)) * (delta k:ℝ) / (3*Gamma (2/3)^3) := by ring
    _ = _ := by rw [scale_identity]; ring

end
end Dujella
