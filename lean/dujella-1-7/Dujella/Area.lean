import Dujella.Shape
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real

/-! A lattice limit from packing and the least upper bound property. -/
noncomputable section
namespace D17
open Filter Set Topology

def slopes (f : Cost) := {z : ℝ | ∃ x : ℝ, 0 < x ∧ count f full x / x = z}
def area (f : Cost) := sSup (slopes f)

def LinearLimit (a : ℝ → ℝ) (c : ℝ) :=
  Tendsto (fun x => a x / x) atTop (𝓝 c)

theorem LinearLimit.scale {a : ℝ → ℝ} {c t : ℝ} (h : LinearLimit a c) (ht : 0 < t) :
    LinearLimit (fun x => a (x/t)) (c/t) := by
  unfold LinearLimit at *
  have he : Tendsto (fun x : ℝ => x/t) atTop atTop := tendsto_id.atTop_div_const ht
  refine ((h.comp he).div_const t).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply]
  field_simp
  ring

lemma between_sq {x : ℝ} (hx : 0 ≤ x) :
    ∃ d : ℕ, (d:ℝ)^2 ≤ x ∧ x < ((d:ℝ)+1)^2 := by
  have he : ∃ n : ℕ, x < (n:ℝ)^2 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (x+1)
    exact ⟨n,by nlinarith⟩
  have hp : 0 < Nat.find he := by
    by_contra! h
    have ht := Nat.find_spec he
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at ht
    nlinarith
  refine ⟨Nat.find he-1,le_of_not_gt (Nat.find_min he (by omega)),?_⟩
  rw [← Nat.cast_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  exact Nat.find_spec he

variable {f : Cost}
theorem Shape.area_bound (h : Shape f) {x : ℝ} (hx : 0 < x) :
    count f full x / x ≤ area f := by
  apply le_csSup _ (show count f full x / x ∈ slopes f from ⟨x,hx,rfl⟩)
  obtain ⟨C,_,hb⟩ := h.bound
  refine ⟨C,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (div_le_iff₀ hy).mpr (hb y hy.le)

theorem Shape.area_pos (h : Shape f) : 0 < area f := by
  have hv : Pos (1,1) := ⟨by decide,by decide⟩
  have hx : 0 < f (1,1) := zero_lt_one.trans_le (h.one hv)
  exact lt_of_lt_of_le (div_pos (size_pos (h.fin _) ⟨(1,1),hv,trivial,le_rfl⟩) hx)
    (h.area_bound hx)

private theorem area_aux {b x y z d : ℝ} (hb : 0 ≤ b) (hy : 0 < y)
    (hz : b*y < z) (h1 : 1 ≤ d) (h2 : 3*b*y/(z-b*y)+1 < d+1)
    (hx : x < (d+1)^2*y) : b*x < z*d^2 := by
  have hd : 0 < d := by linarith
  have hh : 3*b*y < d*(z-b*y) := (div_lt_iff₀ (by linarith : 0 < z-b*y)).mp (by linarith)
  have h3 := mul_lt_mul_of_pos_right hh hd
  have h4 := mul_nonneg (mul_nonneg hb hy.le) (sub_nonneg.mpr h1)
  linarith only [h3,h4,mul_le_mul_of_nonneg_left hx.le hb]

theorem Shape.limit (h : Shape f) : LinearLimit (count f full) (area f) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    by_cases hneg : b < 0
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact hneg.trans_le (div_nonneg (count_nn _ _ _) hx.le)
    have hb0 := le_of_not_gt hneg
    have hn : (slopes f).Nonempty := ⟨_,1,one_pos,rfl⟩
    obtain ⟨_,⟨y,hy,rfl⟩,hz⟩ := exists_lt_of_lt_csSup hn hb
    have hh := (lt_div_iff₀ hy).mp hz
    let B := 3*b*y/(count f full y-b*y)+1
    have hB : 1 ≤ B := le_add_of_nonneg_left (div_nonneg (by positivity) (by linarith))
    filter_upwards [eventually_gt_atTop (B^2*y)] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity : 0 ≤ B^2*y) hx
    obtain ⟨d,hd,hx'⟩ := between_sq (div_nonneg hx0.le hy.le)
    have hxl := (div_lt_iff₀ hy).mp hx'
    have hxb : B < (d:ℝ)+1 := by
      have : B^2 < ((d:ℝ)+1)^2 := lt_of_mul_lt_mul_right (hx.trans hxl) hy.le
      nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    have d1 : 1 ≤ (d:ℝ) := by
      have hdp : 0 < (d:ℝ) := by linarith
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp hdp).ne')
    exact (lt_div_iff₀ hx0).mpr ((area_aux hb0 hy hh d1 hxb hxl).trans_le
      (h.dilate ((le_div_iff₀ hy).mp hd)))
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (h.area_bound hx).trans_lt hb

def localArea (f : Cost) (d : ℕ) (P : Mask) :=
  area f / (d:ℝ)^2 * size (residues d P)

theorem Shape.periodic (h : Shape f) {d : ℕ} (hd : 0 < d) {P : Mask}
    (hp : Period d P) : LinearLimit (count f P) (localArea f d P) := by
  have hd2 : 0 < (d:ℝ)^2 := by positivity
  let Q : Mask := fun v => ¬ P v
  have hq : Period d Q := fun u v he => not_congr (hp u v he)
  have aux (R : Mask) : LinearLimit
      (fun x => count f full (x/(d:ℝ)^2) * size (residues d R)) (localArea f d R) := by
    have ha := h.limit.scale hd2
    unfold LinearLimit at *
    exact (ha.mul_const _).congr' (Eventually.of_forall fun x => by
      simp only; ring)
  have total : area f - localArea f d Q = localArea f d P := by
    apply sub_eq_iff_eq_add.mpr
    unfold localArea Q
    rw [← mul_add,res_total,div_mul_cancel₀ _ hd2.ne']
  have hu := (show Tendsto _ _ _ from h.limit).sub (show Tendsto _ _ _ from aux Q)
  rw [total] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ _ _ from aux P) hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right (h.pack hp (mul_div_cancel₀ x hd2.ne').le) hx.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hle := h.pack hq (mul_div_cancel₀ x hd2.ne').le
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hx.le
    rw [← count_total h P x]
    change _ ≤ _ + count f Q x - _
    linarith

end D17
