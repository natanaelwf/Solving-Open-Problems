import Dujella.Cells

noncomputable section
namespace D17

def err (x : ℝ) := x ^ (5/6:ℝ)

namespace Slice
open Real Set

def radius (x y : ℝ) := √x * weight (-(1/3)) y
variable {x y r : ℝ}

theorem wt_pos (hy : y ∈ Ioo (0:ℝ) 1) (p : ℝ) : 0 < weight p y :=
  Real.rpow_pos_of_pos (mul_pos hy.1 (sub_pos.mpr hy.2)) p

theorem radius_pos (hx : 0 < x) (hy : y ∈ Ioo (0:ℝ) 1) : 0 < radius x y :=
  mul_pos (sqrt_pos_of_pos hx) (wt_pos hy _)

theorem radius_iff (hx : 0 < x) (hy : y ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    r ≤ radius x y ↔ (r*y)*(r*(1-y))*r ≤ (√x)^3 := by
  have hp := mul_pos hy.1 (sub_pos.mpr hy.2)
  have h1 : weight (-(1/3)) y ^ 3 * (y*(1-y)) = 1 := by
    rw [weight,← Real.rpow_mul_natCast hp.le,show -(1/3:ℝ)*(↑(3:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']
  rw [← pow_le_pow_iff_left₀ hr (radius_pos hx hy).le (by decide : (3:ℕ) ≠ 0),
    ← mul_le_mul_iff_of_pos_right hp,radius,mul_pow,mul_assoc,h1,mul_one]
  ring_nf

theorem region_iff {p : Vec} (hx : 0 ≤ x) :
    p ∈ region x ↔ Pos p ∧ (p.1:ℝ)*p.2*((p.1:ℝ)+p.2) ≤ (√x)^3 := by
  have he : ((√x)^3)^2 = x^3 := by rw [← pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt hx]
  change (Pos p ∧ (cubic p:ℝ)^2 ≤ x^3) ↔ _
  rw [← he,pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)]
  simp [cubic,line]

theorem radius_sq (hx : 0 ≤ x) (hy : y ∈ Ioo (0:ℝ) 1) :
    radius x y ^ 2 = x * weight (-(2/3)) y := by
  have hp := mul_pos hy.1 (sub_pos.mpr hy.2)
  rw [radius,mul_pow,Real.sq_sqrt hx,weight,← Real.rpow_mul_natCast hp.le,weight]
  norm_num

theorem radius_le (hx : 1 ≤ x) (hy : y ∈ Ioo (0:ℝ) 1) :
    radius x y ≤ err x * weight (-(5/6)) y := by
  have hp := mul_pos hy.1 (sub_pos.mpr hy.2)
  have h1 : y*(1-y) ≤ 1 :=
    (mul_le_mul hy.2.le (by linarith [hy.1] : 1-y ≤ 1) (sub_nonneg.mpr hy.2.le)
      zero_le_one).trans_eq (one_mul _)
  rw [radius,Real.sqrt_eq_rpow]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ) ≤ 5/6))
    ?_ (wt_pos hy _).le (Real.rpow_nonneg (zero_le_one.trans hx) _)
  exact Real.rpow_le_rpow_of_exponent_ge hp h1 (by norm_num)

theorem radius_tail (hx : 0 < x) (hy : y ∈ Ioo (0:ℝ) 1) (hl : err x ≤ radius x y) :
    radius x y ^ 2 ≤ err x * weight (-(5/6)) y := by
  have h0 := mul_pos hy.1 (sub_pos.mpr hy.2)
  have he : 0 < err x := Real.rpow_pos_of_pos hx _
  have hw := wt_pos hy (-(5/6))
  have h1 : radius x y ^ 5 = err x ^ 3 * weight (-(5/6)) y ^ 2 := by
    rw [radius,mul_pow,err,weight,weight,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast h0.le,
      ← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast h0.le]
    norm_num
  apply le_of_sq_le_sq _ (mul_pos he hw).le
  apply le_of_mul_le_mul_left _ he
  calc
    _ ≤ radius x y * (radius x y ^ 2)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = radius x y ^ 5 := by ring
    _ = _ := by rw [h1]; ring

end Slice
end D17
