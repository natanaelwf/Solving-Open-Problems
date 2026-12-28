import Indice44
import Raizes44

/-!
# Dujella's Problem 4.4
Two increasing Diophantine quadruples with the same three largest elements agree in their least element. This also excludes Diophantine quintuples of distinct positive integers.
-/
namespace D44
set_option maxHeartbeats 1200000

theorem regular_value {u a b c r s t : ℤ} (hu : 0<u) (ua : u<a) (ab : a<b)
    (g : Reg u a b c) (lc : 4*u*a*b<c) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=u*a+1) (es : s^2=u*b+1) (et : t^2=a*b+1) :
    c=u+a+b+2*u*a*b+2*r*s*t := by
  have hb := hu.trans (ua.trans ab)
  have ha : 2≤u*a := by nlinarith
  have high : 0<c-(u+a+b+2*u*a*b) := by
    linarith only [lc,ua,ab,hu,mul_le_mul_of_nonneg_right ha hb.le]
  have h : (c-(u+a+b+2*u*a*b))^2=(2*r*s*t)^2 := by
    unfold Reg at g
    rw [mul_pow (2*r*s),mul_pow (2*r),mul_pow 2,er,es,et]
    linear_combination g
  have hh : c-(u+a+b+2*u*a*b)=2*r*s*t :=
    (sq_eq_sq₀ high.le (by positivity)).mp h
  linarith only [hh]

theorem contradiction44 {u a b c d : ℤ} (h : Bad u a b c d) : False := by
  obtain ⟨⟨r,hr,er⟩,reg,_⟩ := forcePair h
  obtain ⟨z,v,w,i,j,k,U,A,T,ez,_,R,S,H,_,ji⟩ := threeRows h
  have w0 := forceZero h R S H
  subst w
  have hu := R.hp
  have ha := S.hp
  have hb := H.hp
  have ua := h.1
  have ab := h.2.2.2.1
  have bc := H.pc
  obtain ⟨s,hs,es⟩ := h.2.1.2.2.2.2.1
  obtain ⟨t,ht,et⟩ := h.2.2.2.2.2.2.1
  have lc := regular_large hu ua ab bc reg
  have ec := regular_value hu ua ab reg lc hr hs ht er es et
  have small := narrow_index R S ua ji
  have h8 : 8*(u*b)<c := by
    linarith only [lc,mul_le_mul_of_nonneg_right (show 2≤a by omega)
      (show 0≤u*b by positivity)]
  have ub8 : 8≤u*b := le_trans (sizeSmall h).1 (le_mul_of_one_le_left hb.le (by omega))
  obtain ⟨L,M⟩ := cut_index (log_index h lc R ez) (by omega)
  have ubi : u*b<(i:ℤ)^2 := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith only [lc,small]
  have lim : s≤264 := by
    by_contra! bad
    have bs : (265:ℤ)^2≤s^2 := by gcongr;omega
    have hhi := M (by norm_num at bs;omega)
    have bi : (i:ℤ)^2≤264^2 := by gcongr;omega
    linarith only [bs,es,ubi,bi]
  have hn : i+j≤Cert.fuel c.toNat := by
    unfold Cert.fuel
    split <;> omega
  have test := Cert.compare_true hu ua ab bc hr hs ht er es et ec lim
  rw [Cert.compare_false R S hn] at test
  contradiction

/-- Nonexistence of increasing positive Diophantine quintuples. -/
theorem noFive44 : NoFive :=
  fun _ _ _ _ _ h => contradiction44 (ofFive h)

/-- Uniqueness of the smaller extension in Dujella's Problem 4.4. -/
theorem solution44 : Problem44 := equivalence.mpr noFive44

theorem uniqueness44 (u a b c d : ℤ) (f : quad u b c d) (g : quad a b c d) : u = a :=
  solution44 u a b c d f g

end D44

#print axioms D44.noFive44
#print axioms D44.solution44
#print axioms D44.uniqueness44
