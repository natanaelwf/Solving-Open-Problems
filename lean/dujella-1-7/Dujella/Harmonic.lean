import Dujella.Density
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Summing a linear counting asymptotic over positive integral dilations. -/
noncomputable section
namespace D17
open Real Filter Topology
def LogLimit (a : ℝ → ℝ) (c : ℝ) :=
  Tendsto (fun x => a x / (x*log x)) atTop (𝓝 c)

def harm (m : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 m, 1/(i:ℝ)

private theorem log_step {x : ℝ} (h : 0 < x) :
    1/(x+1) ≤ log (x+1)-log x ∧ log (x+1)-log x ≤ 1/x := by
  have h1 := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h2 := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div (by positivity) h.ne'] at h1
  rw [log_div h.ne' (by positivity)] at h2
  rw [show (x+1)/x-1=1/x by field_simp] at h1
  rw [show x/(x+1)-1= -(1/(x+1)) by field_simp] at h2
  exact ⟨by linarith,h1⟩

theorem harm_bound (m : ℕ) : log ((m:ℝ)+1) ≤ harm m ∧ harm m ≤ 1+log m := by
  induction m with
  | zero => norm_num [harm]
  | succ m ih =>
    have he : harm (m+1) = harm m + 1/((m:ℝ)+1) := by
      unfold harm
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1),Nat.cast_add,Nat.cast_one]
    rw [he,Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [ih.1,(log_step (show 0 < (m:ℝ)+1 by positivity)).2]
    · rcases Nat.eq_zero_or_pos m with rfl|h
      · norm_num [harm]
      · linarith only [ih.2,(log_step (show 0 < (m:ℝ) by positivity)).1]

theorem harm_floor {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ harm ⌊x⌋₊ ∧ harm ⌊x⌋₊ ≤ 1+log x := by
  have hp := zero_lt_one.trans_le hx
  exact ⟨(log_le_log hp (Nat.lt_floor_add_one x).le).trans (harm_bound _).1,
    (harm_bound _).2.trans (add_le_add (le_refl _)
      (log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)) (Nat.floor_le hp.le)))⟩

theorem LogLimit.add_linear {a : ℝ → ℝ} {c : ℝ} (ha : LogLimit a c) (b : ℝ) :
    LogLimit (fun x => a x + b*x) c := by
  have hb : Tendsto (fun x => b / log x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  unfold LogLimit at *
  have ht := ha.add hb
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have := log_pos hx
  have := zero_lt_one.trans hx
  field_simp
  ring

theorem LogLimit.transfer {a b : ℝ → ℝ} {c C : ℝ} (ha : LogLimit a c)
    (hh : ∀ᶠ x in atTop, a x - C*x ≤ b x ∧ b x ≤ a x + C*x) : LogLimit b c := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto _ _ _ from ha.add_linear (-C)) (show Tendsto _ _ _ from ha.add_linear C) ?_ ?_
  · filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with x hx hx'
    rw [neg_mul,← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right hx.1 (mul_nonneg (by linarith) (log_nonneg hx'.le))
  · filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with x hx hx'
    exact div_le_div_of_nonneg_right hx.2 (mul_nonneg (by linarith) (log_nonneg hx'.le))

theorem LogLimit.rescale {a : ℝ → ℝ} {c q : ℝ} (ha : LogLimit a c) (hq : 0 < q) :
    LogLimit (fun x => a (x/q)) (c/q) := by
  unfold LogLimit at *
  have he : Tendsto (fun x : ℝ => x/q) atTop atTop := tendsto_id.atTop_div_const hq
  have hl : Tendsto (fun x => log q / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ht := ((ha.comp he).div_const q).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hl)
  rw [sub_zero,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),he.eventually (eventually_gt_atTop 1)] with x hx hy
  have lx := log_pos hx
  have hx' : 0 < x := by linarith
  have ly := log_pos hy
  simp only [Function.comp_apply]
  rw [show 1 - log q / log x = log (x/q)/log x by
    rw [log_div hx'.ne' hq.ne',sub_div,div_self lx.ne']]
  field_simp
  ring

def harmonicSum (a : ℝ → ℝ) (x : ℝ) :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, a (x/m)

theorem harmonic_limit {a : ℝ → ℝ} {b L : ℝ} (ha : LinearLimit a b)
    (hb : 0 ≤ b) (hL : 0 < L) (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ a x ∧ a x ≤ L*x) :
    LogLimit (harmonicSum a) b := by
  have hbound {e : ℝ} (he : 0 < e) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 < y →
      |a y - b*y| ≤ e*y+K := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp ha) e he)
    refine ⟨(L+b)*|N|,by positivity,fun y hy => ?_⟩
    by_cases hn : N ≤ y
    · have hh := hN y hn
      rw [Real.dist_eq,div_sub' hy.ne',mul_comm y b,abs_div,abs_of_pos hy] at hh
      exact ((div_lt_iff₀ hy).mp hh).le.trans (le_add_of_nonneg_right (by positivity))
    · have h1 := h y hy.le
      have h2 := mul_le_mul_of_nonneg_left ((le_of_not_ge hn).trans (le_abs_self _))
        (show 0 ≤ L+b by positivity)
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hb hy.le,mul_nonneg hL.le hy.le]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/2
  have he : 0 < e := half_pos hε
  obtain ⟨K,hK,hbnd⟩ := hbound he
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_gt_atTop ((e+K+b)/e))] with x hx hl
  have hx' := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hs : |harmonicSum a x - b*x*harm ⌊x⌋₊| ≤ e*x*harm ⌊x⌋₊ + K*x := by
    let I := Finset.Icc 1 ⌊x⌋₊
    unfold harmonicSum harm
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ m ∈ I, (e*x*(1/(m:ℝ))+K) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
        rw [show b*x*(1/(m:ℝ)) = b*(x/m) by ring,
          show e*x*(1/(m:ℝ)) = e*(x/m) by ring]
        exact hbnd _ (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        apply add_le_add (le_refl _)
        dsimp [I]
        rw [Nat.card_Icc,Nat.add_sub_cancel,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.floor_le hx'.le) hK
  have h1 := harm_floor hx.le
  have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hl) hx'
  have h3 := mul_le_mul_of_nonneg_left h1.2 (mul_nonneg he.le hx'.le)
  have h4 := mul_le_mul_of_nonneg_left h1.2 (mul_nonneg hb hx'.le)
  have h5 := mul_le_mul_of_nonneg_left h1.1 (mul_nonneg hb hx'.le)
  rw [Real.dist_eq,div_sub' (mul_pos hx' hlog).ne',abs_div,abs_of_pos (mul_pos hx' hlog),
    div_lt_iff₀ (mul_pos hx' hlog),abs_lt]
  rw [abs_le] at hs
  have h6 : ε*x*log x = 2*e*x*log x := by unfold e; ring
  constructor <;> linarith only [hs,h2,h3,h4,h5,h6,mul_nonneg hb hx'.le]

end D17
