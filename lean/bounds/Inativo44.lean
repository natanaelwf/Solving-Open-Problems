import Ativo44

namespace ATG44.Params.Data
open Erdos364 IsUltrametricDist Directions Quadratic CoverField
noncomputable section
variable {K L : Type*} [NormedField K] [NormedField L] [CharZero K]
  [IsUltrametricDist K] [IsUltrametricDist L] {P : Params}
  (X : P.Data K) {J : Jet K L}

omit [CharZero K] in
lemma add_one_unit {x : K} (h : ‖x‖ < 1) : ‖x+1‖ = 1 := by
  have hx : ‖(x+1)-1‖ < max ‖x+1‖ ‖(1:K)‖ := by
    rw [add_sub_cancel_right,norm_one]
    exact h.trans_le (le_max_right _ _)
  exact (norm_eq_of_close hx).trans norm_one

omit [IsUltrametricDist K] in
lemma zunit : ‖X.ζ‖ = 1 := unit_norm (by decide) X.pri.pow_eq_one

omit [IsUltrametricDist K] [CharZero K] in
lemma zeta_pair : X.ζ*(X.r-X.ζ) = 1 := by linear_combination -X.hz

omit [IsUltrametricDist K] in
lemma zunit' : ‖X.r-X.ζ‖ = 1 := by
  have hh := congrArg norm X.zeta_pair
  rwa [norm_mul,X.zunit,one_mul,norm_one] at hh

lemma q_bound :
    ‖X.w+1‖ * max 1 ‖X.Q‖ ≤ max 1 ‖X.w‖ := by
  rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,← norm_mul _ X.Q,
    Q,mul_div_cancel₀ _ X.denom]
  refine max_le ?_ ?_
  · rw [max_comm]
    simpa only [norm_one] using norm_add_le_max X.w 1
  · unfold Y
    refine (norm_add_le_max _ _).trans ?_
    rw [norm_mul,X.zunit,X.zunit',one_mul,max_comm]

lemma small_Q (hg : J.Good X.r) (hw : ‖X.w‖ < 1) :
    J.Controlled ‖(P.loss:K)‖ X.Q := by
  have hp := loss_gt P K
  have hb := nat_norm K P.loss
  have hz := (Jet.good_zeta X.hr hg X.hz).controlled hb
  have h := ((X.rel_w J).mono X.loss_root).ctrl hw.le
  have hX := h.add (J.good_one.controlled hb) hp hb
  have hY := (hz.mul h hp hb).add ((hg.controlled hb).sub hz hp hb) hp hb
  exact hY.div_unit hX (add_one_unit hw) hp hb

lemma large_Q (hg : J.Good X.r) (hw : 1 < ‖X.w‖) :
    J.Controlled ‖(P.loss:K)‖ X.Q := by
  have hp := loss_gt P K
  have hb := nat_norm K P.loss
  have hz := (Jet.good_zeta X.hr hg X.hz).controlled hb
  have h1 : Rel J ‖(P.loss:K)‖ 1 := by
    unfold Rel
    rw [norm_one]
    exact (J.good_one.controlled hb).2
  have hi : ‖X.w⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hw
  have ht := h1.div ((X.rel_w J).mono X.loss_root) hp.le hb
  rw [one_div] at ht
  have h := ht.ctrl hi.le
  have hX := h.add (J.good_one.controlled hb) hp hb
  have hY := hz.add (((hg.controlled hb).sub hz hp hb).mul h hp hb) hp hb
  have he : X.Q = (X.ζ+(X.r-X.ζ)*X.w⁻¹)/(X.w⁻¹+1) := by
    have hn := X.wn
    have hd := X.denom
    have hi' : X.w⁻¹+1 ≠ 0 := by
      rw [← norm_ne_zero_iff,add_one_unit hi];exact one_ne_zero
    rw [Q,div_eq_div_iff hd hi',Y]
    field_simp
    ring
  rw [he]
  exact hY.div_unit hX (add_one_unit hi) hp hb

def slope0 := if ‖X.Q‖ ≤ 1 then X.Q else X.Q⁻¹

lemma ctrl_inactive (hg : J.Good X.r) : J.Controlled ‖(P.loss:K)‖ X.slope0 := by
  have hp := loss_gt P K
  have hb := nat_norm K P.loss
  rcases lt_trichotomy ‖X.w‖ 1 with h|h|h
  · have hc := X.small_Q hg h
    rwa [slope0,ite_eq_left hc.1]
  · have hr := (X.rel_w J).mono X.loss_root
    have he := Jet.inactive_ratio X.hr X.hz h hp hb hg
      (Jet.good_zeta X.hr hg X.hz) (hr.ctrl h.le).2
    rw [inactive_coord X.hr X.hz h X.denom,← X.q_eq] at he
    exact he
  · have hc := X.large_Q hg h
    rwa [slope0,ite_eq_left hc.1]

omit [CharZero K] [IsUltrametricDist K] in
lemma slope0_bound : ‖X.slope0‖ ≤ 1 := by
  unfold slope0
  split
  · assumption
  · rename_i h
    rw [norm_inv]
    exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le

end
end ATG44.Params.Data
