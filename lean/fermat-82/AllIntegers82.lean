import Reduction82
import Exclude82

/-! Classification with arbitrary signs and common factors. -/
namespace F82
set_option maxHeartbeats 500000
variable {x y z : ℤ}

lemma oriented_solution (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) (hz : z ≠ 0)
    (hd : 41∣oriented x y) : Pattern x y z := by
  obtain ⟨A,L,u,v,ha,ho,hc',hs,hp,hu,hv,he⟩ := arith h hc hd
  obtain ⟨m,n,hm,hodd,hcop,hA,hL,hsign⟩ := conic ha ho hc' he
  rw [hA,hL] at hu hv
  have hu' : u^2=4*m^2-13*m*n+8*n^2 := by linear_combination hu
  have hv' : v^2=m^2+7*m*n+2*n^2 := by linear_combination hv
  rcases hsign with he'|he'
  · have hn := exclude_n hm hodd hcop hz hu' hv' he'
    rw [hn] at he' hA hL
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,sub_zero] at he' hA hL
    rw [hL,mul_zero,sub_zero] at hs hp
    exact pattern_of hs hp (hA.trans he'.symm)
  · exact False.elim (plus_case hcop hu' hv' he')

lemma coprime_solution (h : x^4+y^4=82*z^4) (hc : IsCoprime x y) (hz : z ≠ 0) :
    Pattern x y z := by
  rcases sign41 h with a|b
  · exact oriented_solution h hc hz a
  have he : x^4+(-y)^4=82*z^4 := by linear_combination h
  simpa only [Pattern,abs_neg] using oriented_solution he hc.neg_right hz b

lemma noFourth {p : ℕ} (hp : Nat.Prime p) (hd : (p:ℤ)^4 ∣ 82) : False := by
  have hh : p^4 ∣ 82 := by exact_mod_cast hd
  have hb := Nat.le_of_dvd (by decide : 0<82) hh
  have h0 := hp.two_le
  have hu : p ≤ 3 := by
    by_contra! g
    have h4 := Nat.pow_le_pow_left (show 4 ≤ p by omega) 4
    omega
  interval_cases p <;> norm_num at hh

lemma common_factor (h : x^4+y^4=82*z^4) (hc : ¬IsCoprime x y) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z := by
  rw [Int.isCoprime_iff_nat_coprime] at hc
  have hh := mt Nat.coprime_of_dvd hc
  push Not at hh
  obtain ⟨p,hp,hx,hy⟩ := hh
  have hx' := Int.natCast_dvd.mpr hx
  have hy' := Int.natCast_dvd.mpr hy
  refine ⟨p,hp,hx',hy',?_⟩
  by_contra hn
  have hz : IsCoprime (p:ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hn)
  have hd := dvd_add (pow_dvd_pow_of_dvd hx' 4) (pow_dvd_pow_of_dvd hy' 4)
  rw [h] at hd
  exact noFourth hp (hz.pow_left.pow_right.dvd_of_dvd_mul_right hd)

lemma all_solutions (x y z : ℤ) (h : x^4+y^4=82*z^4) : Pattern x y z := by
  by_cases hz : z=0
  · subst z
    have he : (x^2)^2+(y^2)^2=0 := by linear_combination h
    have hx : x=0 := eq_zero_of_pow_eq_zero (n:=2)
      (eq_zero_of_pow_eq_zero (show (x^2)^2=0 by nlinarith [sq_nonneg (y^2)]))
    have hy : y=0 := eq_zero_of_pow_eq_zero (n:=2)
      (eq_zero_of_pow_eq_zero (show (y^2)^2=0 by nlinarith [sq_nonneg (x^2)]))
    simp [Pattern,hx,hy]
  by_cases hc : IsCoprime x y
  · exact coprime_solution h hc hz
  obtain ⟨p,hp,⟨a,ha⟩,⟨b,hb⟩,⟨c,hh⟩⟩ := common_factor h hc
  have he : a^4+b^4=82*c^4 := by
    rw [ha,hb,hh,mul_pow,mul_pow,mul_pow] at h
    apply mul_left_cancel₀ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))
    linear_combination h
  have hc' : c ≠ 0 := right_ne_zero_of_mul (show (p:ℤ)*c ≠ 0 from hh ▸ hz)
  rw [ha,hb,hh]
  exact scale (all_solutions a b c he)
termination_by z.natAbs
decreasing_by
  rw [hh,Int.natAbs_mul,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (by omega) hp.one_lt
end F82
