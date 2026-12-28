import Contato44
import JSP300.CoverFieldLabels
import Mathlib.Analysis.Real.Sqrt

namespace ATG44
open Erdos364 IsUltrametricDist Directions Quadratic CoverField
noncomputable section
variable {K L : Type*} [NormedField K] [NormedField L] [CharZero K]
  [IsUltrametricDist K] [IsUltrametricDist L] {P : Params}
  {σ : ℝ} {J : Jet K L}

omit [IsUltrametricDist K] [CharZero K] in
lemma ctrl_pow {x : K} (h : J.Controlled σ x) (hs : 0 < σ) (hs' : σ ≤ 1) (n : ℕ) :
    J.Controlled σ (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact J.good_one.controlled hs'
  | succ n ih => rw [pow_succ]; exact ih.mul h hs hs'

omit [CharZero K] in
lemma ctrl_cofactor {x y : K} (h : J.Controlled σ x) (g : J.Controlled σ y)
    (hs : 0 < σ) (hs' : σ ≤ 1) : J.Controlled σ (cofactor x y) := by
  have h2 := ctrl_pow h hs hs' 2
  have g2 := ctrl_pow g hs hs' 2
  have hxy := h.mul g hs hs'
  exact (((h.add g hs hs').mul ((h2.add hxy hs hs').add g2 hs hs') hs hs').mul
    ((h2.sub hxy hs hs').add g2 hs hs') hs hs').mul
      ((ctrl_pow h hs hs' 6).add (ctrl_pow g hs hs' 6) hs hs') hs hs'

namespace Params.Data
variable (X : P.Data K) (i : Fin 12)

omit [CharZero K] [IsUltrametricDist K] in
lemma q_eq : X.Q = Orbit.coord X.r X.ζ X.w := by
  unfold Q Y Orbit.coord
  rw [← add_sub_assoc]

omit [IsUltrametricDist K] in
lemma target : (X.ζ^i.val)^12 = 1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,X.pri.pow_eq_one,one_pow]

lemma rel_near (h : X.Active) (hi : ‖X.w - X.ζ^i.val‖ ≤ X.near)
    {p : ℕ} (hp : p.Prime) (hlt : ‖(p:K)‖ < 1) (hg : J.Good X.r) :
    Rel J (‖(P.loss:K)‖ * ‖(p:K)‖) (X.w - X.ζ^i.val) := by
  let t := X.ζ^i.val
  have hz := Jet.good_zeta X.hr hg X.hz
  have ht : J.Good t := J.integral.pow_mem hz i.val
  have hw := (X.rel_w J).ctrl (X.unit h).le
  have hc := ctrl_cofactor hw (ht.controlled X.rsmall) X.rpos X.rsmall
  have hf : (X.w-t)*cofactor X.w t = X.w^12-1 := by
    rw [factor,X.target i]
  have he : ‖(12:K)‖ ≤ ‖cofactor X.w t‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (X.off_pow i))
    rw [← norm_mul (X.w-X.ζ^i.val) (cofactor _ _)]
    change _ ≤ ‖(X.w-t)*cofactor X.w t‖
    rw [hf,← X.near_eq h]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have hn := norm_pos_iff.mp ((norm_pos_iff.mpr (by norm_num : (12:K) ≠ 0)).trans_le he)
  have hle := mul_small (norm_nonneg (P.loss:K)) hlt.le
  have hc' := Rel.of_ctrl hc he X.rpos.le
  have hcost : ‖(P.loss:K)‖ ≤ X.rootCost * ‖(12:K)‖ := by
    rw [X.cost_eq]
    exact mul_small (mul_nonneg X.rpos.le (norm_nonneg _)) X.gsmall
  change Rel J _ (X.w-t)
  rw [(eq_div_iff hn).mpr hf]
  exact (X.rel_diff J hp hlt).div (hc'.mono (hle.trans hcost))
    (by positivity) (hle.trans (nat_norm K _))

def axial := (X.w+1)*embed X.hr (basis i).v-X.Y*embed X.hr (basis i).u
def shift := X.Y*embed X.hr (basis i).x-(X.w+1)*embed X.hr (basis i).y
def coef := X.ζ * embed X.hr (basis i).x - embed X.hr (basis i).y

omit [CharZero K] [IsUltrametricDist K] in
lemma shift_eq : X.shift i = (X.w-X.ζ^i.val) * X.coef i := by
  have hz : X.ζ^2-embed X.hr root*X.ζ+1=0 := by rw [embed_root]; exact X.hz
  have hh := Directions.difference (embed X.hr) root X.ζ (X.ζ^i.val) X.w _
    (Directions.fits _ sq_root hz i.val)
  unfold wedge at hh
  rw [embed_root] at hh
  unfold shift coef basis Y
  linear_combination -hh

lemma coef_norm : ‖X.coef i‖ = 1 := by
  rw [coef,norm_sub_rev]
  exact flag_slope_unit X.hr X.hz i.val

omit [CharZero K] [IsUltrametricDist K] in
lemma decomposition :
    X.w+1 = X.axial i * embed X.hr (basis i).x + X.shift i * embed X.hr (basis i).u ∧
    X.Y = X.axial i * embed X.hr (basis i).y + X.shift i * embed X.hr (basis i).v := by
  have h := congrArg (embed X.hr) (basis i).det
  rw [map_sub,map_mul,map_mul,map_one] at h
  unfold axial shift
  constructor
  · linear_combination -(X.w+1)*h
  · linear_combination -X.Y*h

lemma shift_norm : ‖X.shift i‖ = ‖X.w-X.ζ^i.val‖ := by
  rw [X.shift_eq i,norm_mul,X.coef_norm i,mul_one]

lemma axial_ctrl (h : X.Active) (hg : J.Good X.r) : J.Controlled X.rootCost (X.axial i) := by
  have hz := Jet.good_zeta X.hr hg X.hz
  have hw := (X.rel_w J).ctrl (X.unit h).le
  have hX := hw.add (J.good_one.controlled X.rsmall) X.rpos X.rsmall
  have hY := ((hz.controlled X.rsmall).mul hw X.rpos X.rsmall).add
    ((hg.controlled X.rsmall).sub (hz.controlled X.rsmall) X.rpos X.rsmall) X.rpos X.rsmall
  have hF := fun a => (Quadratic.integral X.hr hg a).controlled X.rsmall
  exact (hX.mul (hF _) X.rpos X.rsmall).sub (hY.mul (hF _) X.rpos X.rsmall) X.rpos X.rsmall

lemma axial_unit (h : X.Active) (hi : ‖X.w-X.ζ^i.val‖ ≤ X.near) :
    ‖X.axial i‖ = 1 := by
  have hx := Jet.inactive_coords X.hr X.hz (X.unit h)
  have hg : (zeroJet K).Good X.r := by
    refine ⟨?_,by simp [zeroJet]⟩
    rw [← embed_root X.hr]
    exact small X.hr _
  apply le_antisymm (X.axial_ctrl i h hg).1
  by_contra! hlt
  have hs : ‖X.shift i‖ < 1 := by rw [X.shift_norm i];exact hi.trans_lt (X.near_lt h)
  have hu (a b : O) : ‖X.axial i*embed X.hr a+X.shift i*embed X.hr b‖ < 1 := by
    refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul];exact (mul_small (norm_nonneg _) (small _ _)).trans_lt hlt
    · rw [norm_mul];exact (mul_small (norm_nonneg _) (small _ _)).trans_lt hs
  rcases hx.2.2 with ha|ha
  · rw [(X.decomposition i).1] at ha
    exact (hu _ _).ne ha
  · change ‖X.Y‖ = 1 at ha
    rw [(X.decomposition i).2] at ha
    exact (hu _ _).ne ha


omit [IsUltrametricDist K] in
lemma hot : (X.w+1)*flagHot X.hr X.Q i = X.axial i := by
  rw [flagHot,mul_sub,← mul_assoc _ X.Q,Q,mul_div_cancel₀ _ X.denom]
  rfl

omit [IsUltrametricDist K] in
lemma err : (X.w+1)*flagError X.hr X.Q i = X.shift i := by
  rw [flagError,mul_sub,← mul_assoc _ X.Q,Q,mul_div_cancel₀ _ X.denom]
  rfl

omit [IsUltrametricDist K] in
lemma ratio_eq : flagRatio X.hr X.Q i = X.shift i / X.axial i := by
  rw [← X.hot i,← X.err i,mul_div_mul_left _ _ X.denom]
  rfl

lemma hot_ne (h : X.Active) (hi : ‖X.w-X.ζ^i.val‖ ≤ X.near) :
    flagHot X.hr X.Q i ≠ 0 := by
  apply right_ne_zero_of_mul (a:=X.w+1)
  rw [X.hot i,← norm_ne_zero_iff,X.axial_unit i h hi]
  exact one_ne_zero

lemma ratio_bound (h : X.Active) (hi : ‖X.w-X.ζ^i.val‖ ≤ X.near) :
    ‖flagRatio X.hr X.Q i‖ ≤ X.near := by
  rw [X.ratio_eq i,norm_div,X.axial_unit i h hi,div_one,X.shift_norm i]
  exact hi

lemma rel_ratio (h : X.Active) (hi : ‖X.w-X.ζ^i.val‖ ≤ X.near)
    {p : ℕ} (hp : p.Prime) (hlt : ‖(p:K)‖ < 1) (hg : J.Good X.r) :
    Rel J (‖(P.loss:K)‖*‖(p:K)‖) (flagRatio X.hr X.Q i) := by
  let σ := ‖(P.loss:K)‖*‖(p:K)‖
  have hs : 0 ≤ σ := by unfold σ;positivity
  have hle : σ ≤ X.rootCost := (mul_small (norm_nonneg _) hlt.le).trans X.loss_root
  have hs' := hle.trans X.rsmall
  have hc : J.Good (X.coef i) := by
    rw [coef,sub_eq_add_neg]
    exact ((Jet.good_zeta X.hr hg X.hz).mul
      (Quadratic.integral X.hr hg _)).add (Quadratic.integral X.hr hg _).neg
  have hc' : Rel J σ (X.coef i) := by
    unfold Rel
    rw [X.coef_norm i]
    exact (hc.controlled hs').2
  have ha : Rel J X.rootCost (X.axial i) := by
    unfold Rel
    rw [X.axial_unit i h hi]
    exact (X.axial_ctrl i h hg).2
  rw [X.ratio_eq i,X.shift_eq i]
  exact ((X.rel_near i h hi hp hlt hg).mul hc' hs hs').div (ha.mono hle) hs hs'

lemma jet_ratio (h : X.Active) (hi : ‖X.w-X.ζ^i.val‖ ≤ X.near)
    {p : ℕ} (hp : p.Prime) (hlt : ‖(p:K)‖ < 1) (hg : J.Good X.r) :
    ‖J.D (flagRatio X.hr X.Q i)‖ ≤ Real.sqrt X.near := by
  have ha := X.rel_ratio i h hi hp hlt hg
  have hm := Real.sqrt_le_iff.mpr ⟨by positivity,X.near_sq h hp hlt⟩
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr X.near_pos)
  rw [← sq,Real.sq_sqrt X.near_pos.le]
  exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans
    (le_trans ha (X.ratio_bound i h hi))

end Params.Data
end
end ATG44
