import Dujella.Sieve
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

noncomputable section
namespace D17
open Filter Topology ArithmeticFunction

def density (f : Cost) (d : ℕ) (P : Mask) :=
  ∑' m : ℕ, (moebius m:ℝ) * (localArea f d (fun u => P (scale m u)) / (m:ℝ)^2)

def primitiveArea (f : Cost) := density f 1 full
def basel : ℝ := ∑' m : ℕ, 1 / (m:ℝ)^2

variable {f : Cost}
private theorem summed_limit (h : Shape f) (P : ℕ → Mask) (b c : ℕ → ℝ)
    (hb : ∀ m, |b m| ≤ 1) (hc : ∀ m, LinearLimit (count f (P m)) (c m)) :
    LinearLimit (fun x => ∑' m : ℕ, b m * count f (P m) (x/(m:ℝ)^2))
      (∑' m : ℕ, b m * (c m / (m:ℝ)^2)) := by
  obtain ⟨C,hC,hbnd⟩ := h.bound
  let F (x : ℝ) (m : ℕ) := b m * count f (P m) (x/(m:ℝ)^2) / x
  have hs : Summable (fun m : ℕ => C * (1/(m:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left C
  unfold LinearLimit
  simp_rw [← tsum_div_const]
  apply tendsto_tsum_of_dominated_convergence (f:=F) hs
  · intro m
    by_cases hm : m = 0
    · subst m
      simp [F,h.lt_one _ (show (0:ℝ) < 1 by norm_num)]
    have ha := (hc m).scale (show 0 < (m:ℝ)^2 by positivity)
    unfold LinearLimit at ha
    exact (ha.const_mul _).congr' (Eventually.of_forall fun x => by
      dsimp [F]; ring)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx m
    have h0 : 0 ≤ x/(m:ℝ)^2 := div_nonneg hx.le (sq_nonneg _)
    have h1 := (h.count_le (P m) (le_refl _)).trans (hbnd _ h0)
    unfold F
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hx,abs_of_nonneg (count_nn _ _ _)]
    apply (div_le_iff₀ hx).mpr
    calc
      _ ≤ 1 * (C * (x/(m:ℝ)^2)) := mul_le_mul (hb m) h1 (count_nn _ _ _) zero_le_one
      _ = _ := by ring

theorem Shape.primitive_periodic (h : Shape f) {d : ℕ} (hd : 0 < d) {P : Mask}
    (hp : Period d P) : LinearLimit (count f (cop P)) (density f d P) := by
  have hb : ∀ m : ℕ, |(moebius m:ℝ)| ≤ 1 :=
    fun m => by exact_mod_cast (abs_moebius_le_one (n:=m))
  have hh := summed_limit h (fun m u => P (scale m u)) _ _ hb
    (fun m => h.periodic hd (hp.scaled m))
  unfold LinearLimit at *
  exact hh.congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [h.sieve P hx])

theorem Shape.primitive (h : Shape f) :
    LinearLimit (count f (cop full)) (primitiveArea f) :=
  h.primitive_periodic (d:=1) one_pos (fun _ _ _ => Iff.rfl)

theorem Shape.density_nn (h : Shape f) {d : ℕ} (hd : 0 < d) {P : Mask} (hp : Period d P) :
    0 ≤ density f d P := by
  refine ge_of_tendsto (h.primitive_periodic hd hp) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact div_nonneg (count_nn _ _ _) hx

theorem Shape.mass (h : Shape f) : area f = primitiveArea f * basel := by
  have hh := summed_limit h (fun _ => cop full) (fun _ => 1) (fun _ => primitiveArea f)
    (fun _ => by simp) (fun _ => h.primitive)
  have hlim : LinearLimit (count f full) (primitiveArea f * basel) := by
    unfold LinearLimit at *
    simp only [one_mul] at hh
    unfold basel
    rw [← tsum_mul_left]
    simp only [← mul_div_assoc,mul_one]
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [h.by_content hx]
  exact tendsto_nhds_unique h.limit hlim

theorem Shape.primitive_pos (h : Shape f) : 0 < primitiveArea f := by
  have hh : 0 ≤ primitiveArea f := h.density_nn (d:=1) one_pos (fun _ _ _ => Iff.rfl)
  exact hh.lt_of_ne fun he => by
    have hp := h.area_pos
    rw [h.mass,← he,zero_mul] at hp
    exact (lt_irrefl 0 hp)

end D17
