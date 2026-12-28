import Deep82
import Dyadic82

noncomputable section
namespace F82

abbrev p2r := piO 2
lemma p2rSq : p2r^2 = 2 := by simpa using pi_sq 2
lemma p2rNe : p2r ≠ 0 := pi_nz
lemma fe2 (i : Bool) : f2 i = -p2r*e2 i := by
  unfold f2 e2 p2r;linear_combination D2 i*p2rSq
lemma e2simple (i : Bool) : Simple (e2 i) := by
  apply simple1
  simp only [e2,D2,map_mul,map_add,map_sub,map_neg,map_ofNat,map_one,
    redN_pi,alamod (by decide : 1 ≤ 4)]
  revert i;decide +kernel

lemma dvd_odd {z : O2} (n : ℕ) (h : p2r^(2*n+1) ∣ z^2) : p2r^(n+1) ∣ z := by
  induction n generalizing z with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at h ⊢
    exact dvd_pi.mpr (eq_zero_of_pow_eq_zero (by rw [←map_pow];exact dvd_pi.mp h))
  | succ n ih =>
    have hz : p2r ∣ z^2 := (dvd_pow_self _ (by omega : 2*(n+1)+1 ≠ 0)).trans h
    obtain ⟨w,hw⟩ := dvd_pi.mpr (show red 2 z = 0 from
      eq_zero_of_pow_eq_zero (by rw [←map_pow];exact dvd_pi.mp hz))
    rw [hw,mul_pow,show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add] at h
    have ht := (mul_dvd_mul_iff_left (pow_ne_zero 2 p2rNe)).mp h
    rw [hw,pow_succ']
    exact mul_dvd_mul_left _ (ih ht)

lemma fac {a : O2} (h : ¬IsUnit a) : ∃ b, a = p2r*b :=
  dvd_pi.mpr (not_not.mp (mt unit_iff.mpr h))

lemma ucongr {a b : O2} (h : IsUnit a) : IsUnit (a^2+p2r*b) := by
  apply unit_iff.mpr
  simp [p2r,red_pi,unit_iff.mp h]

lemma byUnit {a b c : O2} (h : IsUnit b) (ha : a ∣ c) : a*b ∣ c :=
  (mul_dvd_mul_left a (h.dvd (a:=1))).trans (by rwa [mul_one])

lemma aux_div {a b z : O2} (hs : Simple b) (hz : z^2 = a*(a-b)*(a+p2r*b)) :
    a^2+p2r*b^2 ≠ 0 ∧ a^2+p2r*b^2 ∣ z := by
  by_cases hu : IsUnit a
  · exact ⟨(ucongr hu).ne_zero,(ucongr hu).dvd⟩
  obtain ⟨c,rfl⟩ := fac hu
  by_cases hv : IsUnit b
  · have hu' : IsUnit (b^2+p2r*c^2) := ucongr hv
    rw [show (p2r*c)^2+p2r*b^2=p2r*(b^2+p2r*c^2) by ring]
    refine ⟨mul_ne_zero p2rNe hu'.ne_zero,?_⟩
    apply byUnit hu'
    rw [←pow_one p2r];apply dvd_odd 0
    rw [hz];simp only [mul_zero,zero_add,pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨d,rfl⟩ := fac hv
  have hd : IsUnit d := by
    by_contra bad
    obtain ⟨q,rfl⟩ := fac bad
    exact hs ⟨q,by rw [sq,p2r,mul_assoc]⟩
  by_cases hc : IsUnit c
  · rw [show (p2r*c)^2+p2r*(p2r*d)^2=p2r^2*(c^2+p2r*d^2) by ring]
    have h : IsUnit (c^2+p2r*d^2) := ucongr hc
    refine ⟨mul_ne_zero (pow_ne_zero _ p2rNe) h.ne_zero,?_⟩
    apply byUnit h
    exact dvd_odd 1 ⟨c*(c-d)*(c+p2r*d),by rw [hz];ring⟩
  obtain ⟨q,rfl⟩ := fac hc
  rw [show (p2r*(p2r*q))^2+p2r*(p2r*d)^2=p2r^3*(d^2+p2r*q^2) by ring]
  have h : IsUnit (d^2+p2r*q^2) := ucongr hd
  refine ⟨mul_ne_zero (pow_ne_zero _ p2rNe) h.ne_zero,?_⟩
  apply byUnit h
  exact dvd_odd 2 ⟨q*(p2r*q-d)*(q+d),by rw [hz];ring⟩

lemma frac_div {a b z t : O2} (hs : Simple b) (ht : t=1 ∨ a=1)
    (hz : z^2 = a*(a-b*t)*(a+p2r*(b*t))*t) :
    a^2+p2r*(b*t)^2 ≠ 0 ∧ a^2+p2r*(b*t)^2 ∣ z := by
  rcases ht with rfl|rfl
  · simp only [mul_one] at hz ⊢
    exact aux_div hs hz
  · exact ⟨(ucongr isUnit_one).ne_zero,(ucongr isUnit_one).dvd⟩
end F82
