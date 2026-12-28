import Tabela44
import Comparacao44

/-! From r² = ua+1 and s² = ub+1 recover ut by taking a single integer square root, using t² = ab+1 and a < b. Thus r and s determine all inputs to the test. -/
namespace D44.Cert
set_option maxHeartbeats 1000000

theorem recover {u a b r s t : ℕ} (hu : 0<u) (ua : u<a) (ab : a<b)
    (er : r^2=u*a+1) (es : s^2=u*b+1) (et : t^2=a*b+1) :
    Nat.sqrt ((r*r-1)*(s*s))=u*t ∧ (u*t)*(u*t)-(r*r-1)*(s*s-1)=u^2 := by
  have ha := hu.trans ua
  have ta : a<t := by nlinarith [Nat.mul_lt_mul_of_pos_left ab ha]
  have e : (u*t)^2 = u*a*(u*b)+u^2 := by rw [mul_pow,et];ring
  rw [←sq r,←sq s,er,es,Nat.add_sub_cancel,Nat.add_sub_cancel]
  constructor
  · symm
    apply Nat.eq_sqrt'.mpr
    constructor
    · linarith only [e,mul_le_mul_of_nonneg_left ua.le hu.le]
    · linarith only [e,Nat.mul_lt_mul_of_pos_left ta hu,
        show 0≤u^2 by positivity,show 0≤u*t by positivity]
  · rw [←sq (u*t),e,Nat.add_sub_cancel_left]

theorem test_valid {u a b c r s t : ℕ} (hu : 0<u) (ua : u<a) (ab : a<b)
    (er : r^2=u*a+1) (es : s^2=u*b+1) (et : t^2=a*b+1)
    (ec : c=u+a+b+2*u*a*b+2*r*s*t) (hs : s≤264) :
    compareBoth u a c (fuel c) = true := by
  have rs : r<s := by nlinarith [Nat.mul_lt_mul_of_pos_left ab hu]
  have h := all_tests rs hs
  obtain ⟨hq,he⟩ := recover hu ua ab er es et
  have ha : r*r-1=u*a := by rw [←sq,er,Nat.add_sub_cancel]
  have hb : s*s-1=u*b := by rw [←sq,es,Nat.add_sub_cancel]
  have ht : a*b+1=t*t := by rw [←sq,et]
  unfold test at h
  dsimp only at h
  rw [hq,he,Nat.sqrt_eq',ha,hb,Nat.mul_div_cancel_left _ hu,Nat.mul_div_cancel_left _ hu,
    Nat.mul_div_cancel_left _ hu,ite_eq_left ⟨hu,ua,ab,rfl,rfl,ht⟩,←ec] at h
  exact h

theorem compare_true {u a b c r s t : ℤ} (hu : 0<u) (ua : u<a) (ab : a<b)
    (bc : b<c) (hr : 0<r) (hs : 0<s) (ht : 0<t) (er : r^2=u*a+1) (es : s^2=u*b+1)
    (et : t^2=a*b+1) (ec : c=u+a+b+2*u*a*b+2*r*s*t) (bound : s≤264) :
    compareBoth u.toNat a.toNat c.toNat (fuel c.toNat) = true := by
  have ha := hu.trans ua
  have hb := ha.trans ab
  have hc := hb.trans bc
  apply test_valid (b:=b.toNat) (r:=r.toNat) (s:=s.toNat) (t:=t.toNat) (by omega) (by omega) (by omega)
  all_goals
    zify
    simp only [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg ha.le,
      Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg hc.le,
      Int.toNat_of_nonneg hr.le, Int.toNat_of_nonneg hs.le, Int.toNat_of_nonneg ht.le]
    assumption

end D44.Cert
