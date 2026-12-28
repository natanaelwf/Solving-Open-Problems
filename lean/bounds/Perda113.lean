import Controle113

noncomputable section
namespace D113.Trio.Cover
open ATG44 Erdos364 IsUltrametricDist
variable {K L : Type} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L] {J : Jet K L} {ρ : ℝ}
  {P : Trio K} {Y : P.Cover}

structure Budget (Y : P.Cover) (J : Jet K L) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  one : ρ ≤ 1
  sm : P.Smooth J ρ
  s : ρ ≤ ‖4*Y.s‖
  t : ρ ≤ ‖4*Y.t‖
  b : ρ ≤ ‖4*P.B‖
  d : ρ ≤ ‖P.D^2‖
  tw : ρ ≤ ‖(12:K)‖

namespace Budget
variable (h : Y.Budget J ρ)
include h

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma sqpos : 0 < ρ^2 := pow_pos h.pos _
omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma sqle : ρ^2 ≤ ρ := by rw [sq]; exact mul_small h.pos.le h.one
omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma sqone : ρ^2 ≤ 1 := h.sqle.trans h.one
omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma cubeone : ρ^3 ≤ 1 := pow_le_one₀ h.pos.le h.one
omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma base : P.Smooth J (ρ^2) := h.sm.mono h.sqle
lemma ctrl_s : J.Controlled (ρ^2) Y.s :=
  Jet.Controlled.root2 (by rw [Y.hs];exact h.sm.B h.pos h.one) h.pos h.one h.s
lemma ctrl_t : J.Controlled (ρ^2) Y.t :=
  Jet.Controlled.root2 (by rw [Y.ht];exact h.sm.G h.pos h.one) h.pos h.one h.t

lemma ctrl_A : J.Controlled (ρ^2) (P.A Y.s) := h.base.A h.sqpos h.sqone h.ctrl_s
lemma ctrl_V : J.Controlled (ρ^2) (P.V Y.t) := h.base.V h.sqpos h.sqone h.ctrl_t
lemma ctrl_V' : J.Controlled (ρ^2) (P.V (-Y.t)) :=
  h.base.V h.sqpos h.sqone (h.ctrl_t.neg h.sqpos h.sqone)

lemma rel_A : Rel J (ρ^3) (P.A Y.s) := by
  rw [pow_succ]
  apply Rel.of_ctrl h.ctrl_A _ h.sqpos.le
  have h' := h.base.A h.sqpos h.sqone (h.ctrl_s.neg h.sqpos h.sqone)
  have ht := h.d
  rw [← P.pairA Y.hs,norm_mul] at ht
  exact ht.trans (mul_small (norm_nonneg _) h'.1)

lemma rel_V : Rel J (ρ^3) (P.V Y.t) := by
  rw [pow_succ]
  apply Rel.of_ctrl h.ctrl_V _ h.sqpos.le
  have ht := h.d
  rw [← P.pairV Y.ht,norm_mul] at ht
  exact ht.trans (mul_small (norm_nonneg _) h.ctrl_V'.1)

lemma rel_pow : Rel J (ρ^3) (Y.w^12) := by
  rw [show Y.w^12 = P.A Y.s / P.V Y.t from (eq_div_iff (P.Vn Y.ht)).mpr Y.hw]
  exact h.rel_A.div h.rel_V (pow_pos h.pos _).le h.cubeone

lemma rel_w : Rel J (ρ^4) Y.w := by
  have ht := Rel.root (n:=11) h.rel_pow (pow_pos h.pos _).le h.cubeone
  norm_num at ht
  rw [pow_succ]
  exact ht.mono (mul_le_mul_of_nonneg_left h.tw (pow_pos h.pos _).le)

lemma easy (ha : ρ ≤ ‖P.A Y.s-P.V Y.t‖) : Rel J (ρ^3) (Y.w^12-1) := by
  have he : Y.w^12-1 = (P.A Y.s-P.V Y.t) / P.V Y.t := by
    rw [eq_div_iff (P.Vn Y.ht),sub_mul,Y.hw,one_mul]
  have hc := Rel.of_ctrl (h.ctrl_A.sub h.ctrl_V h.sqpos h.sqone) ha h.sqpos.le
  rw [← pow_succ] at hc
  rw [he]
  exact hc.div h.rel_V (pow_pos h.pos _).le h.cubeone

omit [IsUltrametricDist L] in
lemma gap (ha : ¬ρ ≤ ‖P.A Y.s-P.V Y.t‖) : ρ ≤ ‖P.A Y.s-P.V (-Y.t)‖ := by
  have ht := h.t
  rw [← P.gapV Y.t,show P.V Y.t - P.V (-Y.t) = (P.A Y.s-P.V (-Y.t)) - (P.A Y.s-P.V Y.t) by ring,
    sub_eq_add_neg (P.A Y.s-P.V (-Y.t))] at ht
  have hm := ht.trans (norm_add_le_max _ _)
  rw [norm_neg] at hm
  exact (le_max_iff.mp hm).resolve_right ha

variable [CharZero K] {X : Point K}

lemma lower_r (hx : X.w = Y.w) (ha : X.Active)
    (he : ρ ≤ ‖P.A Y.s-P.V (-Y.t)‖) : ρ * Real.sqrt X.near ≤ ‖P.r‖ := by
  have ht := congrArg norm Y.contact
  rw [←hx,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,X.unit ha,one_pow,mul_one,←X.near_eq ha] at ht
  have hi : (ρ*Real.sqrt X.near)^2 ≤ ‖P.r‖^2 := by
    rw [mul_pow,Real.sq_sqrt X.near_pos.le,sq,mul_comm _ X.near,←mul_assoc]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h.tw X.near_pos.le) he
      h.pos.le (by have := X.near_pos;positivity)) ?_
    rw [ht]
    exact small_mul (h.sm.fourB h.pos h.one).1 (sq_nonneg _)
  nlinarith only [hi,norm_nonneg P.r]

lemma valid (hx : X.w = Y.w) (hc : X.rootCost = ρ^4) : X.Valid J := by
  refine ⟨by rw [hx,hc];exact h.rel_w,?_⟩
  intro ha
  have h3 : X.jetCost ≤ ρ^3 := by
    apply (X.jet_le' ha).trans
    rw [hc,pow_succ]
    exact mul_small (pow_pos h.pos _).le h.one
  rw [hx]
  by_cases hh : ρ ≤ ‖P.A Y.s-P.V Y.t‖
  · exact (h.easy hh).mono h3
  have ht := h.gap hh
  have hden := Rel.of_ctrl (h.ctrl_A.sub h.ctrl_V' h.sqpos h.sqone) ht h.sqpos.le
  have hb := Rel.of_ctrl (h.base.fourB h.sqpos h.sqone) h.b h.sqpos.le
  rw [← pow_succ] at hden hb
  have hr : Rel J X.jetCost P.r := by
    apply (Rel.of_ctrl h.sm.r (h.lower_r hx ha ht) h.pos.le).mono
    rw [Point.jetCost,hc,←pow_mul,←mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.pos.le h.one (by decide))
      (Real.sqrt_nonneg _)
  have h0 := X.jet_nonneg
  have h1 := h3.trans h.cubeone
  have he : Y.w^12-1 = 4*P.B*P.r^2*Y.w^12/(P.A Y.s-P.V (-Y.t)) :=
    (eq_div_iff (norm_pos_iff.mp (h.pos.trans_le ht))).mpr Y.contact
  rw [he]
  have hr2 : Rel J X.jetCost (P.r^2) := by rw [sq];exact hr.mul hr h0 h1
  exact (((hb.mono h3).mul hr2 h0 h1).mul (h.rel_pow.mono h3) h0 h1).div
    (hden.mono h3) h0 h1

end Budget
end D113.Trio.Cover
