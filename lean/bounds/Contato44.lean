import Local44

namespace ATG44
open Erdos364 IsUltrametricDist
noncomputable section
variable {K L : Type*} [NormedField K] [NormedField L] [CharZero K]
  [IsUltrametricDist K] [IsUltrametricDist L] {P : Params}

def zeroJet (K : Type*) [NormedField K] : Jet K K where
  f := RingHom.id K
  iso := fun _ => rfl
  D := fun _ => 0
  add := by simp [le_max_of_le_left (norm_nonneg _)]
  mul := by simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]

omit [CharZero K] in
lemma dvd_norm {a b : ℕ} (hab : a ∣ b) : ‖(b:K)‖ ≤ ‖(a:K)‖ := by
  obtain ⟨k,rfl⟩ := hab
  rw [Nat.cast_mul,norm_mul]
  exact mul_small (norm_nonneg _) (nat_norm K k)

omit [CharZero K] in
lemma unit_dvd {a b : ℕ} (h : ‖(b:K)‖ = 1) (hab : a ∣ b) : ‖(a:K)‖ = 1 :=
  le_antisymm (nat_norm K _) (h.ge.trans (dvd_norm hab))

omit [CharZero K] in
lemma norm_eq_of_close {x y : K} (h : ‖x-y‖ < max ‖x‖ ‖y‖) : ‖x‖ = ‖y‖ := by
  have ha := norm_add_le_max (x-y) y
  have hb := norm_add_le_max (-(x-y)) x
  rw [sub_add_cancel] at ha
  rw [norm_neg,neg_sub,sub_add_cancel] at hb
  rcases le_total ‖x‖ ‖y‖ with e|e
  · rw [max_eq_right e] at h
    exact e.antisymm ((le_max_iff.mp hb).resolve_left h.not_ge)
  · rw [max_eq_left e] at h
    exact ((le_max_iff.mp ha).resolve_left h.not_ge).antisymm e

namespace Params.Data
variable (X : P.Data K)

def dist12 := ‖X.w^12-1‖ / (max 1 ‖X.w‖)^12
def near := X.dist12 / ‖(12:K)‖
def Active := X.near < ‖(P.loss:K)‖^4

omit [IsUltrametricDist K] in
lemma dist_pos : 0 < X.dist12 :=
  div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr X.off)) (by positivity)

omit [CharZero K] in
lemma dist_bound : X.dist12 ≤ 1 := by
  have h := norm_add_le_max (X.w^12) (-1)
  rw [← sub_eq_add_neg,norm_pow,norm_neg,norm_one] at h
  rw [dist12,div_le_iff₀ (by positivity),one_mul]
  apply h.trans
  exact max_le (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
    (one_le_pow₀ (le_max_left _ _))

omit [IsUltrametricDist K] in
lemma near_pos : 0 < X.near :=
  div_pos X.dist_pos (norm_pos_iff.mpr (by norm_num))

omit [CharZero K] in
lemma near_lt (h : X.Active) : X.near < 1 :=
  lt_of_lt_of_le h (pow_le_one₀ (norm_nonneg _) (nat_norm K _))

lemma unit (h : X.Active) : ‖X.w‖ = 1 := by
  have hd := X.near_lt h
  rw [near,div_lt_iff₀ (norm_pos_iff.mpr (by norm_num)),one_mul] at hd
  have he := hd.trans_le (twelve_small K)
  rw [dist12,div_lt_iff₀ (by positivity),one_mul] at he
  have h' : ‖X.w^12‖ = ‖(1:K)‖ := by
    apply norm_eq_of_close
    rw [norm_pow,norm_one]
    apply he.trans_le
    rcases le_total 1 ‖X.w‖ with hh|hh
    · rw [max_eq_right hh]; exact le_max_left _ _
    · rw [max_eq_left hh,one_pow]; exact le_max_right _ _
  rw [norm_pow,norm_one] at h'
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
    (by simpa using h')

lemma near_eq (h : X.Active) : X.near * ‖(12:K)‖ = ‖X.w^12-1‖ := by
  rw [near,div_mul_cancel₀ _ (norm_pos_iff.mpr (by norm_num)).ne',dist12,X.unit h,
    max_self,one_pow,div_one]

lemma exists_close (h : X.Active) : ∃ i : Fin 12, ‖X.w-X.ζ^i.val‖ ≤ X.near := by
  obtain ⟨t,ht,hd⟩ := Directions.closest X.pri X.w
  obtain ⟨i,hi,rfl⟩ := X.pri.eq_pow_of_pow_eq_one ht
  rw [← X.near_eq h] at hd
  exact ⟨⟨i,hi⟩,le_of_mul_le_mul_right hd (norm_pos_iff.mpr (by norm_num))⟩

lemma good_contact (h : X.Active) (hu : ‖(P.loss:K)‖ = 1) :
    X.near = ‖(P.x:K)‖^2 := by
  have hD := unit_dvd hu (a:=P.D) (by unfold loss;exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  have hG := unit_dvd hu (a:=P.G) (by unfold loss;exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hB := unit_dvd hG P.dv
  have h12 : ‖(12:K)‖ = 1 := by
    simpa using unit_dvd hu (a:=12) (by unfold loss; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _)
  have h4 : ‖(4:K)‖ = 1 := by
    simpa using unit_dvd hu (a:=4) (by unfold loss; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
  have hA : ‖P.A X.s‖ = 1 := le_antisymm (X.ctrl_A (zeroJet K)).1
    (by simpa [hD] using X.den_A (zeroJet K))
  have hV : ‖P.V X.t‖ = 1 := le_antisymm (X.ctrl_V (zeroJet K)).1
    (by simpa [hD] using X.den_V (zeroJet K))
  have hd := X.near_eq h
  rw [h12,mul_one,X.diff,norm_div,hV,div_one] at hd
  have hg : X.gapCost = 1 := X.gsmall.antisymm (hu.ge.trans <|
    X.loss_gap.trans (small_mul X.bsmall X.gpos.le))
  have hh := X.gap.resolve_left (by rw [hg,← hd];exact (X.near_lt h).not_ge)
  have he : ‖P.A X.s - P.V (-X.t)‖ = 1 := by
    rw [hg] at hh
    apply le_antisymm _ hh
    rw [sub_eq_add_neg]
    exact Jet.plus hA.le (by rw [norm_neg]; exact (X.ctrl_V' (zeroJet K)).1)
  have eq := congrArg norm (product X.hs X.ht)
  simpa only [norm_mul,norm_pow,he,h4,hB,hA,mul_one,one_mul,← hd] using eq

lemma near_sq (h : X.Active) {p : ℕ} (hp : p.Prime) (hlt : ‖(p:K)‖ < 1) :
    X.near ≤ (‖(P.loss:K)‖*‖(p:K)‖)^2 := by
  by_cases hb : p ∣ P.loss
  · refine le_trans (le_of_lt h) ?_
    rw [show 4=2*2 by rfl,pow_mul,sq ‖(P.loss:K)‖]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (dvd_norm hb) (norm_nonneg _)) 2
  have hu := Directions.coprime_unit (hp.coprime_iff_not_dvd.mpr hb).symm hlt
  have he := X.good_contact h hu
  have hx : p ∣ P.x := by
    by_contra hx
    have hx' := Directions.coprime_unit (hp.coprime_iff_not_dvd.mpr hx).symm hlt
    have hlt' := X.near_lt h
    rw [he,hx',one_pow] at hlt'
    exact lt_irrefl _ hlt'
  rw [he,hu,one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (dvd_norm hx) _

end Params.Data
end
end ATG44
