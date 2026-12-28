import Jatos44

namespace ATG44.Params.Data
open Erdos364 IsUltrametricDist
noncomputable section
variable {K L : Type*} [NormedField K] [NormedField L] [CharZero K]
  [IsUltrametricDist K] [IsUltrametricDist L] {P : Params}
  (X : P.Data K) (J : Jet K L)

def baseCost := ‖(2:K)‖*‖X.t‖
def gapCost := ‖(4:K)‖*‖X.t‖
def denCost := X.baseCost * ‖(P.D:K)‖^2
def rootCost := X.denCost * ‖(12:K)‖

omit [IsUltrametricDist K] [CharZero K] in
lemma cost_eq :
    ‖(P.loss:K)‖ = X.rootCost * ‖(12:K)‖ * X.gapCost := by
  have ht : ‖(P.G:K)‖ = ‖X.t‖^2 := by rw [← X.ht,norm_pow]
  unfold Params.loss rootCost denCost gapCost baseCost
  push_cast
  rw [show (1152:K) = 12^2 * (2*4) by ring]
  simp only [norm_mul,norm_pow,ht]
  ring

omit [IsUltrametricDist K] in
lemma loss_gt (P : Params) (K : Type*) [NormedField K] [CharZero K] :
    0 < ‖(P.loss:K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr P.loss_pos.ne')

omit [IsUltrametricDist K] in
lemma tpos : 0 < ‖X.t‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hx := X.ht
  rw [h,zero_pow (by decide)] at hx
  exact (Nat.cast_ne_zero.mpr P.hG.ne') hx.symm

omit [CharZero K] in
lemma tsmall : ‖X.t‖ ≤ 1 := by
  have h := nat_norm K P.G
  rw [← X.ht,norm_pow] at h
  nlinarith

omit [CharZero K] in
lemma t_le_s : ‖X.t‖ ≤ ‖X.s‖ := by
  obtain ⟨k,hk⟩ := P.dv
  have h : ‖X.t‖^2 ≤ ‖X.s‖^2 := by
    rw [← norm_pow,← norm_pow,X.ht,X.hs,hk,Nat.cast_mul,norm_mul]
    exact mul_small (norm_nonneg _) (nat_norm K k)
  nlinarith [norm_nonneg X.s]

omit [IsUltrametricDist K] in
lemma bpos : 0 < X.baseCost := mul_pos (norm_pos_iff.mpr (by norm_num)) X.tpos
omit [IsUltrametricDist K] in
lemma dpos : 0 < X.denCost :=
  mul_pos X.bpos (pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr P.hD.ne')) 2)
omit [IsUltrametricDist K] in
lemma rpos : 0 < X.rootCost := mul_pos X.dpos (norm_pos_iff.mpr (by norm_num))
omit [IsUltrametricDist K] in
lemma gpos : 0 < X.gapCost := mul_pos (norm_pos_iff.mpr (by norm_num)) X.tpos

omit [CharZero K] in
lemma bsmall : X.baseCost ≤ 1 :=
  mul_unit (by simpa using nat_norm K 2) X.tsmall (norm_nonneg _)
omit [CharZero K] in
lemma gsmall : X.gapCost ≤ 1 :=
  mul_unit (by simpa using nat_norm K 4) X.tsmall (norm_nonneg _)
omit [CharZero K] in
lemma den_small : ‖(P.D:K)‖^2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (nat_norm K P.D)
omit [CharZero K] in
lemma dsmall : X.denCost ≤ 1 := mul_unit X.bsmall (den_small (K:=K) (P:=P)) (by positivity)
omit [CharZero K] in
lemma twelve_small (K : Type*) [NormedField K] [IsUltrametricDist K] : ‖(12:K)‖ ≤ 1 :=
  by simpa using nat_norm K 12
omit [CharZero K] in
lemma rsmall : X.rootCost ≤ 1 := mul_unit X.dsmall (twelve_small K) (norm_nonneg _)

lemma loss_root : ‖(P.loss:K)‖ ≤ X.rootCost := by
  rw [X.cost_eq]
  exact (mul_small (mul_nonneg X.rpos.le (norm_nonneg _)) X.gsmall).trans
    (mul_small X.rpos.le (twelve_small K))

lemma loss_den : ‖(P.loss:K)‖ ≤ X.denCost :=
  X.loss_root.trans (mul_small X.dpos.le (twelve_small K))

lemma loss_gap : ‖(P.loss:K)‖ ≤ X.baseCost * X.gapCost := by
  rw [X.cost_eq]
  apply mul_le_mul_of_nonneg_right _ X.gpos.le
  exact ((mul_small X.rpos.le (twelve_small K)).trans
    (mul_small X.dpos.le (twelve_small K))).trans
      (mul_small X.bpos.le (den_small (P:=P) (K:=K)))

lemma ctrlA {s : K} (hs : s^2 = P.B) (ht : ‖X.t‖ ≤ ‖s‖) :
    J.Controlled X.baseCost (P.A s) := by
  have hu : J.Good (P.u:K) := natCast_mem J.integral P.u
  have hm : J.Good (P.m:K) := natCast_mem J.integral P.m
  exact (hu.controlled X.bsmall).add
    ((hm.controlled X.bsmall).mul (root_control hs ht) X.bpos X.bsmall) X.bpos X.bsmall

lemma ctrlV {t : K} (ht : t^2 = P.G) (he : ‖X.t‖ ≤ ‖t‖) :
    J.Controlled X.baseCost (P.V t) := by
  have hv : J.Good (P.v:K) := natCast_mem J.integral P.v
  have h2 : J.Good 2 := by simpa using (show J.Good ((2:ℕ):K) from natCast_mem J.integral 2)
  exact (hv.neg.controlled X.bsmall).add
    ((h2.controlled X.bsmall).mul (root_control ht he) X.bpos X.bsmall) X.bpos X.bsmall

lemma ctrl_A : J.Controlled X.baseCost (P.A X.s) := X.ctrlA J X.hs X.t_le_s
lemma ctrl_V : J.Controlled X.baseCost (P.V X.t) := X.ctrlV J X.ht le_rfl
lemma ctrl_V' : J.Controlled X.baseCost (P.V (-X.t)) :=
  X.ctrlV J (by rw [neg_sq,X.ht]) (by rw [norm_neg])

include J in
lemma den_A : ‖(P.D:K)‖^2 ≤ ‖P.A X.s‖ := by
  have h := X.ctrlA J (s := -X.s) (by rw [neg_sq,X.hs]) (by rw [norm_neg];exact X.t_le_s)
  rw [← norm_pow,← pairA X.hs,norm_mul]
  exact mul_small (norm_nonneg _) h.1

include J in
lemma den_V : ‖(P.D:K)‖^2 ≤ ‖P.V X.t‖ := by
  rw [← norm_pow,← pairV X.ht,norm_mul]
  exact mul_small (norm_nonneg _) (X.ctrl_V' J).1

lemma rel_A : Rel J X.denCost (P.A X.s) :=
  Rel.of_ctrl (X.ctrl_A J) (X.den_A J) X.bpos.le
lemma rel_V : Rel J X.denCost (P.V X.t) :=
  Rel.of_ctrl (X.ctrl_V J) (X.den_V J) X.bpos.le

lemma rel_w : Rel J X.rootCost X.w := by
  have h : Rel J X.denCost (X.w^12) := by
    rw [(eq_div_iff X.Vn).mpr X.hw]
    exact (X.rel_A J).div (X.rel_V J) X.dpos.le X.dsmall
  simpa [rootCost] using h.root (n:=11) X.dpos.le X.dsmall


omit [CharZero K] in
lemma gap :
    X.gapCost ≤ ‖P.A X.s - P.V X.t‖ ∨ X.gapCost ≤ ‖P.A X.s - P.V (-X.t)‖ := by
  have h := norm_add_le_max (-(P.A X.s - P.V X.t)) (P.A X.s - P.V (-X.t))
  rw [show -(P.A X.s-P.V X.t)+(P.A X.s-P.V (-X.t)) = 4*X.t by unfold V;ring,
    norm_neg,norm_mul] at h
  exact le_max_iff.mp h

lemma rel_diff {p : ℕ} (hp : p.Prime) (hlt : ‖(p:K)‖ < 1) :
    Rel J (‖(P.loss:K)‖*‖(p:K)‖) (X.w^12-1) := by
  let σ := ‖(P.loss:K)‖*‖(p:K)‖
  have hs : 0 ≤ σ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs' : σ ≤ ‖(P.loss:K)‖ := mul_small (norm_nonneg _) hlt.le
  have hs1 : σ ≤ 1 := hs'.trans (nat_norm K _)
  have ht : σ ≤ ‖(p:K)‖ := small_mul (nat_norm K _) (norm_nonneg _)
  have hn : ∀ n : ℕ, Rel J σ (n:K) := Rel.of_nat hp hlt hs ht
  have hg := hs'.trans X.loss_gap
  have hd := hs'.trans X.loss_den
  rw [X.diff]
  refine Rel.div ?_ ((X.rel_V J).mono hd) hs hs1
  rcases X.gap with h|h
  · exact (Rel.of_ctrl ((X.ctrl_A J).sub (X.ctrl_V J) X.bpos X.bsmall) h X.bpos.le).mono hg
  have hb : Rel J σ (P.A X.s-P.V (-X.t)) :=
    (Rel.of_ctrl ((X.ctrl_A J).sub (X.ctrl_V' J) X.bpos X.bsmall) h X.bpos.le).mono hg
  have hne := norm_pos_iff.mp (X.gpos.trans_le h)
  rw [(eq_div_iff hne).mpr (product X.hs X.ht)]
  have hc : Rel J σ (4 * (P.B:K) * P.x^2) := by
    have ha := hn (4*P.B*P.x^2)
    push_cast at ha
    exact ha
  exact (hc.mul ((X.rel_A J).mono hd) hs hs1).div hb hs hs1

end
end ATG44.Params.Data
