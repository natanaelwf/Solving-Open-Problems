import Dujella.QuadExtension

/-! Integer bounds for extensions of an upper-regular triple.
The auxiliary integer is the difference between one square root and the other two. -/
namespace D17

structure Extension (n a b c z r x y w : ℤ) : Prop where
  hn : 0 < n
  ha : 0 < a
  hab : a < b
  hc : c = a+b+2*r
  hz : 0 < z
  hr : 0 ≤ r
  hx : 0 ≤ x
  hy : 0 ≤ y
  hw : 0 ≤ w
  sr : r^2 = a*b+n
  sx : x^2 = a*z+n
  sy : y^2 = b*z+n
  sw : w^2 = c*z+n

namespace Extension
variable {n a b c z r x y w q : ℤ} (h : Extension n a b c z r x y w)
include h

theorem hb : 0 < b := h.ha.trans h.hab
theorem ar : a ≤ r := by
  apply le_of_sq_le_sq _ h.hr
  rw [h.sr,sq]
  exact le_trans (mul_le_mul_of_nonneg_left h.hab.le h.ha.le) (le_add_of_nonneg_right h.hn.le)

theorem diff :
    (r*z)^2-(x*y)^2 = n*(z^2-(a+b)*z-n) := by
  rw [mul_pow,mul_pow,h.sr,h.sx,h.sy]
  ring

theorem defect :
    (w-x-y)*(w+x+y) = 2*r*z-n-2*x*y := by
  linear_combination h.sw - h.sx - h.sy + z*h.hc

theorem smaller (hl : z < a) : a*z ≤ 64*n^2 := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hab := h.hab
  have hz := h.hz
  have hr := h.hr
  have hy := h.hy
  have hx := h.hx
  have hw := h.hw
  by_cases hm : b < n
  · have h1 : a*z ≤ n*n :=
      mul_le_mul (by omega) (by omega) hz.le hn.le
    nlinarith only [h1,sq_nonneg n]
  have hs : (x*y-r*z)*(r*z+x*y)=n*((a+b-z)*z+n) := by
    linarith only [h.diff]
  have ht : r*z < x*y := by
    by_contra! he
    have h0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
      (show 0 ≤ r*z+x*y by positivity)
    rw [hs] at h0
    have : 0 < a+b-z := by omega
    exact not_le.mpr (show 0 < n*((a+b-z)*z+n) by positivity) h0
  have hq : w-x-y ≤ -1 := by
    apply le_of_not_gt
    intro he
    have h0 := mul_nonneg (show 0 ≤ w-x-y by omega) (show 0 ≤ w+x+y by positivity)
    linarith only [h0,h.defect,hn,ht]
  have h1 : y ≤ n+2*(x*y-r*z) := by
    linarith only [h.defect,hw,hx,
      mul_le_mul_of_nonneg_right hq (show 0 ≤ w+x+y by positivity)]
  have h2 : (x*y-r*z)*(r*z) ≤ 3*n*b*z := by
    calc
      _ ≤ (x*y-r*z)*(r*z+x*y) := by gcongr <;> nlinarith
      _ = n*((a+b-z)*z+n) := hs
      _ ≤ 3*n*b*z := by
        have h3 : n ≤ b*z :=
          (le_of_not_gt hm).trans (le_mul_of_one_le_right hb.le (show 1 ≤ z from hz))
        have h4 := mul_le_mul_of_nonneg_right (show a+b-z ≤ 2*b by omega) hz.le
        linarith only [mul_le_mul_of_nonneg_left (show (a+b-z)*z+n ≤ 3*b*z by
          linarith only [h3,h4]) hn.le]
  have hr' : r ≤ 2*b := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h.sr,mul_le_mul_of_nonneg_right hab.le hb.le,le_of_not_gt hm,
      show b ≤ b*b from le_mul_of_one_le_right hb.le (show 1 ≤ b from hb),sq_nonneg b]
  have hry : r*y ≤ 8*n*b := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*z by positivity),
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ n*z by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  calc
    _ = (a*b)*(b*z) := by ring
    _ ≤ r^2*y^2 := mul_le_mul (by rw [h.sr]; omega) (by rw [h.sy]; omega)
      (by positivity) (sq_nonneg _)
    _ = (r*y)^2 := (mul_pow _ _ _).symm
    _ ≤ (8*n*b)^2 := pow_le_pow_left₀ (by positivity) hry _
    _ = _ := by ring


theorem larger (hl : c < z) (he : q = w-x-y) :
    0 < q ∧ q*w*r ≤ 2*n*z := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hz := h.hz
  have hr := ha.trans_le h.ar
  have hy := h.hy
  have hx := h.hx
  have hw := h.hw
  have ht : n < r*z := by
    have h1 := mul_lt_mul_of_pos_left (show r < z by omega) hr
    nlinarith only [h1,h.sr,mul_pos ha hb]
  have hs : (r*z-x*y)*(r*z+x*y)=n*(z^2-(a+b)*z-n) := by
    linarith only [h.diff]
  have h1 : n*(r*z) < (r*z-x*y)*(r*z+x*y) := by
    rw [hs]
    apply mul_lt_mul_of_pos_left _ hn
    linarith only [ht,mul_lt_mul_of_pos_right (show a+b+2*r < z by omega) hz]
  have h2 : 0 < r*z-x*y := by
    exact pos_of_mul_pos_left (lt_trans (by positivity) h1) (by positivity)
  have h3 : n < 2*(r*z-x*y) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ r*z+x*y by positivity)
    linarith only [h1,mul_pos hn h2]
  have hd : q*(w+x+y) = 2*r*z-n-2*x*y := he.symm ▸ h.defect
  have hq := pos_of_mul_pos_left (show 0 < q*(w+x+y) by linarith only [hd,h3])
    (by positivity)
  refine ⟨hq,le_of_mul_le_mul_right ?_ hz⟩
  calc
    q*w*r*z ≤ 2*(r*z-x*y)*(r*z+x*y) := by
      have h4 : q*w ≤ 2*(r*z-x*y) := by
        linarith only [hd,hn,mul_nonneg hq.le (add_nonneg hx hy)]
      rw [mul_assoc (q*w)]
      exact mul_le_mul h4 (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    _ ≤ 2*n*z*z := by
      linarith only [hs,mul_nonneg hn.le (show 0 ≤ (a+b)*z+n by positivity)]

theorem identity (he : q = w-x-y) :
    2*(r*x-a*y-q*(a+r))*(x+q) = (n-q^2)*(a+2*r) ∧
    2*(r*y-b*x-q*(b+r))*(y+q) = (n-q^2)*(b+2*r) := by
  have hh : 2*x*y+2*q*(x+y)+q^2 = 2*r*z-n := by
    rw [he]
    linear_combination h.sw - h.sx - h.sy + z*h.hc
  constructor
  · linear_combination 2*r*h.sx - a*hh
  · linear_combination 2*r*h.sy - b*hh

theorem principal (he : q = w-x-y) (hq : 0 < q) (hs : q^2=n) :
    n*z = 4*r*(a+r)*(b+r) := by
  obtain ⟨h1,h2⟩ := h.identity he
  rw [hs,sub_self,zero_mul] at h1 h2
  have h3 : r*x-a*y-q*(a+r) = 0 := by
    have := (mul_eq_zero.mp h1).resolve_right (add_pos_of_nonneg_of_pos h.hx hq).ne'
    exact (mul_eq_zero.mp this).resolve_left (by decide)
  have h4 : r*y-b*x-q*(b+r) = 0 := by
    have := (mul_eq_zero.mp h2).resolve_right (add_pos_of_nonneg_of_pos h.hy hq).ne'
    exact (mul_eq_zero.mp this).resolve_left (by decide)
  have h5 : n*x = q*(2*a*(b+r)+n) := by
    linear_combination r*h3 + a*h4 - (x-q)*h.sr
  have h6 := congrArg (fun u : ℤ => u^2) h5
  dsimp only at h6
  rw [mul_pow,mul_pow,hs,h.sx,main_identity h.sr] at h6
  apply mul_left_cancel₀ (mul_pos h.hn h.ha).ne'
  linarith only [h6]

theorem x_bound (he : q = w-x-y) (hq : 0 < q) (hs : q^2 ≠ n) :
    x ≤ 3*n*q^2*r := by
  have ha := h.ha
  have hr := h.hr
  have hn := h.hn
  have hx := h.hx
  let v := r*x-a*y-q*(a+r)
  have hv : 2*v*(x+q) = (n-q^2)*(a+2*r) := (h.identity he).1
  have hv' : v ≠ 0 := by
    intro h0
    rw [h0,mul_zero,zero_mul] at hv
    exact mul_ne_zero (sub_ne_zero.mpr hs.symm) (show 0 < a+2*r by positivity).ne' hv.symm
  have h1 : 2*(x+q) ≤ (n+q^2)*(a+2*r) := by
    have h2 : 1 ≤ |v| := Int.one_le_abs hv'
    calc
      _ ≤ |2*v*(x+q)| := by
        rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),abs_of_pos (by positivity : 0<x+q)]
        gcongr
        exact le_mul_of_one_le_right (by decide) h2
      _ = |n-q^2| * (a+2*r) := by rw [hv,abs_mul,abs_of_pos (by positivity : 0<a+2*r)]
      _ ≤ _ := by gcongr; exact abs_le.mpr (by constructor <;> nlinarith)
  have h2 : n+q^2 ≤ 2*n*q^2 := by
    have h3 : 1 ≤ q^2 := one_le_pow₀ (show 1 ≤ q from hq)
    have h4 : 1 ≤ n := hn
    linarith only [le_mul_of_one_le_right hn.le h3,le_mul_of_one_le_left (sq_nonneg q) h4]
  linarith only [h1,hq,mul_le_mul h2 (show a+2*r ≤ 3*r by have := h.ar; omega)
    (show 0 ≤ a+2*r by positivity) (by positivity)]


theorem exceptional (hq : 0 < q) (hl : q*w*r ≤ 2*n*z) (hxq : x ≤ 3*n*q^2*r) :
    (a*b)^2 ≤ 144*n^6*z := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hr := h.hr
  have hx := h.hx
  have hw := h.hw
  have hz := h.hz
  have hc := h.hc
  have hbc : b ≤ c := by omega
  have hc' := hb.trans_le hbc
  have h1 : x*w ≤ 6*n^2*q*z := by
    linarith only [mul_le_mul_of_nonneg_right hxq hw,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*n*q by positivity)]
  have h2 : a*c ≤ 36*n^4*q^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
    calc
      _ = (a*z)*(c*z) := by ring
      _ ≤ x^2*w^2 := mul_le_mul (by rw [h.sx]; omega) (by rw [h.sw]; omega)
        (by positivity) (sq_nonneg _)
      _ = (x*w)^2 := (mul_pow _ _ _).symm
      _ ≤ (6*n^2*q*z)^2 := pow_le_pow_left₀ (by positivity) h1 _
      _ = _ := by ring
  have h3 : q^2*(a*b)*c ≤ 4*n^2*z := by
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = q^2*((a*b)*(c*z)) := by ring
      _ ≤ q^2*(r^2*w^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul (by rw [h.sr]; omega) (by rw [h.sw]; omega)
          (by positivity) (sq_nonneg _)
      _ = (q*w*r)^2 := by ring
      _ ≤ (2*n*z)^2 := pow_le_pow_left₀ (by positivity) hl _
      _ = _ := by ring
  have h4 : b ≤ c^2 := by
    rw [sq]
    exact hbc.trans (le_mul_of_one_le_right hc'.le (show 1 ≤ c from hc'))
  linarith only [mul_le_mul_of_nonneg_left h4 (show 0 ≤ a^2*b by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ a*b*c by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ 36*n^4 by positivity)]

theorem dichotomy (hl : c < z) :
    n*z = 4*r*(a+r)*(b+r) ∨ (a*b)^2 ≤ 144*n^6*z := by
  obtain ⟨hq,h1⟩ := h.larger hl rfl
  by_cases hs : (w-x-y)^2 = n
  · exact .inl (h.principal rfl hq hs)
  · exact .inr (h.exceptional hq h1 (h.x_bound rfl hq hs))

end Extension

open Dn
variable {n : ℤ} {q : Quad}

theorem upper_last (hn : 0 < n) (h : Valid n q)
    (hl : q.d = upper n q.b q.c) : q.a*q.b ≤ 64*n^2 := by
  have h1 := initial3 h
  have h2 := final3 h
  have e : Extension n q.b q.c q.d q.a (rt (q.b*q.c+n)) (rt (q.a*q.b+n))
      (rt (q.a*q.c+n)) (rt (q.a*q.d+n)) :=
    ⟨hn,h2.pos,h2.ab,hl,h.pos,rt_nn _,rt_nn _,rt_nn _,rt_nn _,h2.sab.sq,
      by rw [mul_comm q.b q.a]; exact h1.sab.sq,
      by rw [mul_comm q.c q.a]; exact h1.sac.sq,
      by rw [mul_comm q.d q.a]; exact (show Sq _ from h.sad).sq⟩
  rw [mul_comm q.a]
  exact e.smaller h.ab

theorem upper_first (hn : 0 < n) (h : Valid n q) (he : ¬main4 n q)
    (hl : q.c = upper n q.a q.b) : (q.a*q.b)^2 ≤ 144*n^6*q.d := by
  have h1 := initial3 h
  have h2 := final3 h
  have e : Extension n q.a q.b q.c q.d (rt (q.a*q.b+n)) (rt (q.a*q.d+n))
      (rt (q.b*q.d+n)) (rt (q.c*q.d+n)) :=
    ⟨hn,h.pos,h.ab,hl,h2.cpos,rt_nn _,rt_nn _,rt_nn _,rt_nn _,h1.sab.sq,
      (show Sq _ from h.sad).sq,h2.sac.sq,h2.sbc.sq⟩
  exact (e.dichotomy h.cd).resolve_left (fun hd => he ⟨hl,hd⟩)

end D17
