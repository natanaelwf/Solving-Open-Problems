import Dujella.Archimedean

/-! Transfer the estimate to a periodic mask and then to primitive pairs. -/
noncomputable section
namespace D17
open Real ArithmeticFunction

variable {x C : ℝ} {f : Cost} {P : Mask} {q : ℕ}
theorem err_nn (hx : 0 ≤ x) : 0 ≤ err x := Real.rpow_nonneg hx _
theorem err_div (hx : 0 ≤ x) (m : ℕ) :
    err (x/(m:ℝ)^2) = err x / (m:ℝ)^(5/3:ℝ) := by
  rw [err,Real.div_rpow hx (sq_nonneg _),← Real.rpow_natCast_mul (Nat.cast_nonneg _),err]
  norm_num

theorem Shape.lower_error (h : Shape f) (hC : 0 < C)
    (hc : powerBound (count f full) (area f) C) (hq : 0 < q) (hp : Period q P)
    (hx : 0 ≤ x) :
    localArea f q P * x - count f P x ≤ C * (q:ℝ)^2 * err x := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  have hq2 : 0 < (q:ℝ)^2 := by positivity
  have h1 := h.pack hp (mul_div_cancel₀ x hq2.ne').le
  have h2 := hc (x/(q:ℝ)^2) (div_nonneg hx hq2.le)
  have h3 : err (x/(q:ℝ)^2) ≤ err x :=
    Real.rpow_le_rpow (by positivity) (div_le_self hx (one_le_pow₀ hq1)) (by norm_num)
  have h4 := (abs_le.mp h2).1
  have h5 := mul_le_mul_of_nonneg_left h3 hC.le
  have h6 : size (residues q P) ≤ (q:ℝ)^2 := by
    rw [← res_full]
    exact size_le (res_fin _ _) (fun _ hv => ⟨hv.1,trivial⟩)
  unfold localArea
  rw [show area f / (q:ℝ)^2 * size (residues q P) * x =
    area f * (x/(q:ℝ)^2) * size (residues q P) by ring]
  linarith only [h1,mul_le_mul_of_nonneg_right h4 (size_nn (residues q P)),
    mul_le_mul_of_nonneg_right h5 (size_nn (residues q P)),
    mul_le_mul_of_nonneg_left h6 (mul_nonneg hC.le (err_nn hx))]

theorem Shape.power_periodic (h : Shape f) (hC : 0 < C)
    (hc : powerBound (count f full) (area f) C) (hq : 0 < q) (hp : Period q P) :
    powerBound (count f P) (localArea f q P) (C+C*(q:ℝ)^2) := by
  intro x hx
  let Q : Mask := fun v => ¬P v
  have he : Period q Q := fun u v h => not_congr (hp u v h)
  have ht : localArea f q P + localArea f q Q = area f := by
    unfold localArea Q
    rw [← mul_add,res_total,div_mul_cancel₀ _ (by positivity)]
  have ht' : count f P x + count f Q x = count f full x := count_total h P x
  have h1 := h.lower_error hC hc hq hp hx
  have h2 := h.lower_error hC hc hq he hx
  have h3 := (abs_le.mp (hc x hx)).2
  rw [abs_le]
  constructor
  · linarith only [h1,mul_nonneg hC.le (err_nn hx)]
  · linarith only [h2,h3,ht',congrArg (· * x) ht]

def zeta53 := ∑' m : ℕ, 1 / (m:ℝ)^(5/3:ℝ)

theorem summable53 : Summable (fun m : ℕ => 1 / (m:ℝ)^(5/3:ℝ)) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

theorem pos53 : 0 < zeta53 :=
  summable53.tsum_pos (fun _ => by positivity) 1 (by norm_num)

theorem Shape.power_sieve (h : Shape f) (hC : 0 < C)
    (hc : powerBound (count f full) (area f) C) (hq : 0 < q) (hp : Period q P) :
    powerBound (count f (cop P)) (density f q P) ((C+C*(q:ℝ)^2)*zeta53) := by
  intro x hx
  let L := C+C*(q:ℝ)^2
  let R (m : ℕ) : Mask := fun v => P (scale m v)
  let F (m : ℕ) := (moebius m:ℝ) * count f (R m) (x/(m:ℝ)^2)
  let G (m : ℕ) := (moebius m:ℝ) * (localArea f q (R m)/(m:ℝ)^2) * x
  let B (m : ℕ) := (L*err x)*(1/(m:ℝ)^(5/3:ℝ))
  have hF : Summable F := by
    exact summable_of_ne_finset_zero (s:=Finset.Icc 1 ⌊x⌋₊) fun m hm => by
      unfold F
      rw [h.outside (R m) hx hm,mul_zero]
  have hB : Summable B := summable53.mul_left _
  have hd (m : ℕ) : ‖F m - G m‖ ≤ B m := by
    have hm : |(moebius m:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=m))
    have hl := h.power_periodic hC hc hq (hp.scaled m) (x/(m:ℝ)^2) (by positivity)
    rw [Real.norm_eq_abs,show F m - G m = (moebius m:ℝ) *
      (count f (R m) (x/(m:ℝ)^2)-localArea f q (R m)*(x/(m:ℝ)^2)) by unfold F G; ring,
      abs_mul]
    refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans ?_
    rw [one_mul]
    refine hl.trans_eq ?_
    rw [err_div hx]
    unfold B L
    ring
  have hs := Summable.of_norm_bounded B hB hd
  have hG : Summable G := by
    have ha := hF.sub hs
    simpa only [sub_sub_cancel] using ha
  have h1 : (∑' m, F m) = count f (cop P) x := (h.sieve P hx).symm
  have h2 : (∑' m, G m) = density f q P * x := by
    unfold G
    rw [tsum_mul_right]
    rfl
  rw [← h1,← h2,← hF.tsum_sub hG,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hd hB).trans_eq ?_)
  unfold B L
  rw [tsum_mul_left]
  unfold zeta53
  ring

end D17
