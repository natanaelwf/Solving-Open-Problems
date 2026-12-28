import Variacao
import Correcao
import Inteiros14
import Mathlib.Tactic.IntervalCases

/-! A 14-dimensional family with two varying entries. The degree bound reduces interpolation to three integer computations. -/
namespace HLTV
open Triple
set_option maxHeartbeats 3000000

def family (h : ℕ) : List ℕ :=
  [1,1,1,1,1,h,1,1,1,h,1,1,1,1]

lemma family_length (h : ℕ) : (family h).length = 14 := rfl

lemma family_positive {h : ℕ} (hh : 1 ≤ h) : Positive (family h) := by
  simpa [Positive,family] using (show 0 < h from hh)

theorem family_profile (i : ℕ) :
    AffineEntry (fun m => profile (family (m+1)) i) := by
  refine ⟨13-i,if i < 5 then 2 else if i < 9 then 1 else 0,fun m => ?_⟩
  change (List.take (14-i) (family (m+1))).sum - 1 = _
  by_cases hi : 14 ≤ i
  · rw [Nat.sub_eq_zero_of_le hi]
    simp [show ¬ i < 5 by omega,show ¬ i < 9 by omega];omega
  · have hu : i ≤ 13 := by omega
    interval_cases i <;> norm_num [family,List.take_succ_cons] <;> omega

set_option maxHeartbeats 0 in
private theorem first :
    calculate (family 1) = ⟨87178291200,11899836748800,783405919296000⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem second :
    calculate (family 2) = ⟨87178291200,13873944833280,1043192970346176⟩ := by
  decide +kernel

theorem family_certificate (m : ℕ) :
    calculate (family (m+1)) =
      ⟨87178291200,11899836748800 + 1974108084480*(m:ℤ),
        783405919296000 + 260617156974720*(m:ℤ) - 830105924544*(m:ℤ)^2⟩ := by
  obtain ⟨c,d,u,e,v,w,he⟩ := Regular.scaled_regular family_profile 14
  have hh (i : ℕ) : calculate (family (i+1)) =
      ⟨c,d+u*(i:ℤ),e+v*(i:ℤ)+w*(i:ℤ)^2⟩ := by
    rw [calculate_eq,family_length]
    exact he i
  have h0 := Triple.mk.inj ((hh 0).symm.trans first)
  have h1 := Triple.mk.inj ((hh 1).symm.trans second)
  have h2 := Triple.mk.inj ((hh 320).symm.trans integers14)
  norm_num at h0 h1 h2
  obtain ⟨rfl,rfl,rfl⟩ := h0
  have hu : u = 1974108084480 := by linarith [h1.2.1]
  have hv : v = 260617156974720 := by linarith [h1.2.2,h2.2.2]
  have hw : w = -830105924544 := by linarith [h1.2.2,h2.2.2]
  rw [hh,hu,hv,hw]
  ext <;> simp; ring

end HLTV
