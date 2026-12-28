import Dujella.PowerSieve
import Dujella.Principal

/-! A summable relative error on the dilates gives a linear remainder. -/
noncomputable section
namespace D17
open Real Filter

def logBound (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |f x - b*x*log x| ≤ C*x

private theorem sixth_step {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    a^6-b^6 ≤ 6*a^5*(a-b) := by
  rw [← geom_sum₂_mul a b 6]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
  calc
    _ ≤ ∑ _i ∈ Finset.range 6, a^5 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have ha := hb.trans h
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h _) (pow_nonneg ha i)).trans
      rw [← pow_add,show i+(6-1-i) = 5 by omega]
    _ = _ := by simp

def sixth (x : ℝ) := x ^ (1/6:ℝ)
private theorem sixth_pow {x : ℝ} (hx : 0 ≤ x) : sixth x ^ 6 = x := by
  rw [sixth,← Real.rpow_mul_natCast hx]
  norm_num

private theorem sixth_five {x : ℝ} (hx : 0 ≤ x) : sixth x ^ 5 = err x := by
  rw [sixth,← Real.rpow_mul_natCast hx,err]
  norm_num

private theorem sixth_diff {x : ℝ} (hx : 0 ≤ x) :
    1 / err (x+1) ≤ 6*sixth (x+1) - 6*sixth x := by
  have hx' : 0 ≤ x+1 := by positivity
  have h1 : 0 ≤ sixth x := Real.rpow_nonneg hx _
  have h2 : sixth x ≤ sixth (x+1) := Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have h3 := sixth_step h1 h2
  rw [sixth_pow hx',sixth_pow hx,sixth_five hx'] at h3
  apply (div_le_iff₀ (show 0 < err (x+1) from Real.rpow_pos_of_pos (by positivity) _)).mpr
  linarith only [h3]

theorem err_sum {x : ℝ} (hx : 0 < x) :
    (∑ i ∈ Finset.Icc 1 ⌊x⌋₊, err (x/i)) ≤ 6*x := by
  have h (n : ℕ) : (∑ i ∈ Finset.Icc 1 n, 1 / err i) ≤ 6*sixth n := by
    induction n with
    | zero => simp [sixth,Real.zero_rpow (by norm_num : (1/6:ℝ) ≠ 0)]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
      linarith only [ih,sixth_diff (Nat.cast_nonneg (α:=ℝ) n)]
  have he := err_nn hx.le
  have h1 : sixth ⌊x⌋₊ ≤ sixth x :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx.le) (by norm_num)
  calc
    _ = err x * ∑ i ∈ Finset.Icc 1 ⌊x⌋₊, 1 / err i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold err
      rw [Real.div_rpow hx.le (Nat.cast_nonneg _)]
      ring
    _ ≤ err x * (6 * sixth x) :=
      mul_le_mul_of_nonneg_left ((h _).trans (by linarith)) he
    _ = 6*x := by
      rw [mul_left_comm,err,sixth,← Real.rpow_add hx]
      norm_num

theorem powerBound.harmonic {f : ℝ → ℝ} {b C : ℝ} (h : powerBound f b C)
    (hb : 0 ≤ b) (hC : 0 ≤ C) : logBound (harmonicSum f) b := by
  refine ⟨6*C+b,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp := zero_lt_one.trans_le hx
  have h1 : |harmonicSum f x-b*x*harm ⌊x⌋₊| ≤ C*(6*x) := by
    unfold harmonicSum harm
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (err_sum hp) hC)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show b*x*(1/(i:ℝ)) = b*(x/i) by ring]
    exact h _ (by positivity)
  obtain ⟨h2,h3⟩ := harm_floor hx
  have h4 := mul_nonneg hb hp.le
  rw [abs_le] at h1 ⊢
  constructor <;> linarith only [h1,h4,mul_le_mul_of_nonneg_left h2 h4,
    mul_le_mul_of_nonneg_left h3 h4]

theorem logBound.transfer {f g : ℝ → ℝ} {b L : ℝ} (h : logBound f b)
    (he : ∀ᶠ x in atTop, f x - L*x ≤ g x ∧ g x ≤ f x + L*x) : logBound g b := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+L,?_⟩
  filter_upwards [hC,he] with x hh he'
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,he']

theorem logBound.rescale {f : ℝ → ℝ} {b t : ℝ} (h : logBound f b) (ht : 0 < t) :
    logBound (fun x => f (x/t)) (b/t) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨(C+|b*log t|)/t,?_⟩
  have hh : Tendsto (fun x : ℝ => x/t) atTop atTop := tendsto_id.atTop_div_const ht
  filter_upwards [hh.eventually hC,eventually_gt_atTop (0:ℝ)] with x hc hx
  rw [Real.log_div hx.ne' ht.ne'] at hc
  rw [show f (x/t) - b/t*x*log x = (f (x/t)-b*(x/t)*(log x-log t)) -
    b*log t*(x/t) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (b*log t),abs_of_pos (div_pos hx ht)]
  exact (add_le_add hc (le_refl _)).trans_eq (by ring)


theorem logBound.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, logBound (f i) (b i)) :
    logBound (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨C,hC⟩ := h a (by simp)
    obtain ⟨L,hL⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨C+L,?_⟩
    filter_upwards [hC,hL] with x hc hl
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    rw [abs_le] at hc hl ⊢
    constructor <;> linarith only [hc,hl]

variable {f : Cost} {P : ℕ → Mask} {k q : ℕ} {A : ℝ → Set Node} {C : ℝ}

theorem Shape.hyper_remainder (h : Shape f) (hC : 0 < C)
    (hc : powerBound (count f full) (area f) C)
    (hq : 0 < q) (hp : PeriodicMasks q P) (hm : ∀ t, Period q (P t)) :
    logBound (fun x => size (hyper f P x)) (average f q P) := by
  have aux (i : ℕ) (hi : i ∈ Finset.Icc 1 q) :
      logBound (fun x => size (part f P x q i)) (density f q (P i) / (q:ℝ)) := by
    obtain ⟨L,hL,hb⟩ := h.bound
    have h1 := h.power_sieve hC hc hq (hm i)
    have h2 := h1.harmonic (h.density_nn hq (hm i)) (mul_pos (by positivity) pos53).le
    have he : harmonicSum (count f (cop (P i))) =
        (fun x => size (hyper f (fun _ => P i) x)) := by
      funext x
      exact (h.hyper_size _ _).symm
    rw [he] at h2
    apply (h2.rescale (by positivity : (0:ℝ) < q)).transfer (L:=L)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact ⟨(sub_le_self _ (mul_nonneg hL.le hx)).trans (part_lo h hq hp x hi),
      (part_hi h hq hp x i).trans (add_le_add (le_refl _) (hb x hx))⟩
  have he : (fun x => size (hyper f P x)) =
      (fun x => ∑ i ∈ Finset.Icc 1 q, size (part f P x q i)) := by
    funext x
    exact size_fibers (h.hyper_fin P x) (fun z => slot q z.1) (Finset.Icc 1 q)
      (fun _ _ => slot_range hq _)
  rw [he]
  exact logBound.sum (Finset.Icc 1 q) (f:=fun i x => size (part f P x q i)) aux

theorem Forest.remainder (H : Forest k f P A) (hC : 0 < C)
    (hc : powerBound (count f full) (area f) C) :
    logBound (fun x => size (inc (A x))) (average f (k^2) P) := by
  obtain ⟨B,hB⟩ := H.comparison
  exact (H.shape.hyper_remainder hC hc (pow_pos H.hk 2) H.time H.masks).transfer hB

theorem quad_remainder (hk : 0 < k) :
    logBound (fun x => size (inc (quadsBase k x))) (average cusp (k^2) (pass k)) := by
  obtain ⟨C,hC,h⟩ := cusp_power
  rw [← cusp_area] at h
  exact (Node.cusp_forest hk).remainder hC h

end D17
