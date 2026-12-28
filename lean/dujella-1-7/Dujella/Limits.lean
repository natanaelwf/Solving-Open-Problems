import Dujella.Negligible
import Dujella.Nonsplit
import Mathlib.NumberTheory.ZetaValues

/-! Removing the exceptional sets and evaluating the change in logarithmic scale. -/
noncomputable section
namespace D17
open Filter Topology Real Asymptotics

variable {n : ℤ} {k : ℕ}

theorem triangle_constant : primitiveArea triangle = 3 / π^2 := by
  have ht := triangle_shape.mass
  rw [triangle_area,show basel = π^2 / 6 from hasSum_zeta_two.tsum_eq] at ht
  apply (eq_div_iff (by positivity : π^2 ≠ 0)).mpr
  linarith only [ht]

theorem limitA (hk : 0 < k) :
    Tendsto (fun N : ℕ => (D3 ((k:ℤ)^2) N:ℝ) / ((N:ℝ)*log N)) atTop (𝓝 (3 / π^2)) := by
  have hp := square_principal hk
  rw [triangle_constant] at hp
  unfold LogLimit at hp
  have hh := (hp.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).add
    (add_log (error3_limit (by positivity : (k:ℤ)^2 ≠ 0)))
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun N => by
    dsimp only [Function.comp_apply]
    rw [triple_decomposition,add_div])

theorem limitB (hn : ∀ t : ℤ, t^2 ≠ n) :
    Tendsto (fun N : ℕ => (D3 n N:ℝ) / N) atTop (𝓝 (coefficientB n)) := by
  have hp := nonsplit_principal hn
  unfold LinearLimit at hp
  have hh := (hp.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).add
    (error3_limit (Dn.nonsquare_ne_zero (fun ⟨t,h⟩ => hn t h)))
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun N => by
    dsimp only [Function.comp_apply]
    rw [triple_decomposition,add_div])

theorem LogLimit.cube {f : ℝ → ℝ} {b c : ℝ} (hf : LogLimit f c) (hb : 0 < b) :
    Tendsto (fun x : ℝ => f (root3 (b*x)) / (root3 x*log x))
      atTop (𝓝 (c*root3 b/3)) := by
  have ht : Tendsto (fun x : ℝ => root3 (b*x)) atTop atTop :=
    root3_top.comp (tendsto_id.const_mul_atTop hb)
  have hl : Tendsto (fun x : ℝ => log b / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  unfold LogLimit at hf
  have hh := (((hf.comp ht).mul_const (root3 b)).div_const 3).mul
    (hl.add (tendsto_const_nhds (x:=(1:ℝ))))
  rw [zero_add,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually (eventually_gt_atTop 1)] with x hx hbx
  have hx' := zero_lt_one.trans hx
  have h1 := log_pos hx
  have h2 := log_pos hbx
  have h3 := root3_pos (mul_pos hb hx')
  have h4 := root3_pos hx'
  simp only [Function.comp_apply]
  have he : log b / log x + 1 = 3*log (root3 (b*x))/log x := by
    rw [root3,Real.log_rpow (mul_pos hb hx'),log_mul hb.ne' hx'.ne']
    field_simp
  rw [he]
  field_simp
  rw [root3_mul hb.le hx'.le]
  ring

def coefficientC (k : ℕ) :=
  average cusp (k^2) (pass k) * root3 ((k:ℝ)^2/4) / 3

theorem coefficientC_pos (hk : 0 < k) : 0 < coefficientC k :=
  div_pos (mul_pos (cube_average_pos hk) (root3_pos (by positivity))) (by norm_num)

theorem limitC (hk : 0 < k) :
    Tendsto (fun N : ℕ => (Dn.count ((k:ℤ)^2) N:ℝ) / (root3 N * log N))
      atTop (𝓝 (coefficientC k)) := by
  have hp := (quad_principal hk).cube (by positivity : 0 < (k:ℝ)^2/4)
  have hh := (hp.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).add
    (add_log (error4_limit hk))
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun N => by
    dsimp only [Function.comp_apply]
    rw [quad_decomposition hk,add_div]
    rfl)

theorem equivalent_of_limit {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ N in atTop, 0 < g N)
    (h : Tendsto (fun N => f N / g N) atTop (𝓝 c)) :
    f ~[atTop] (fun N => c*g N) := by
  apply (isEquivalent_iff_tendsto_one (hg.mono (fun _ h1 => (mul_pos hc h1).ne'))).mpr
  have hh := h.div_const c
  rw [div_self hc.ne'] at hh
  exact hh.congr' (Eventually.of_forall fun N => by rw [Pi.div_apply,div_div,mul_comm])

end D17
