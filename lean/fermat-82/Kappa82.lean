import Delta82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 400000
attribute [local irreducible] Deep LocalU d2 D B E tc wc

def den (w : K) := 1-b0*w
def qx (w : K) := xp*(1-S*w)/den w
def qy (w q z : K) := yp*q*z/(den w)^2
def mid (w q z : K) := (q*z+(den w)^2)/2
variable {a : ℕ} {i : Bool} {w q z c l : K}

lemma den_small (h : Deep i 5 w) : Deep i 5 (den w-1) := by
  rw [den,sub_right_comm,sub_self,zero_sub]
  exact (h.left (bInt i)).neg
lemma den_u (h : Deep i 5 w) : LocalU i (den w) := oneU (den_small h) (by decide)
lemma den_sq (h : Deep i 5 w) : Deep i 5 (den w ^2-1) := by
  rw [show den w ^2-1 = (den w-1)*(den w+1) by ring]
  exact (den_small h).right ((den_u h).int.add (deep_one i))

lemma mid_depth (h : Deep i 5 w) (hq : Deep i 0 q) (hc : q+1=2*c)
    (hz : Deep i 4 (z-1)) : Deep i 3 (mid w q z-c) := by
  rw [show mid w q z-c=(q*(z-1)+(den w^2-1))/2 by unfold mid;linear_combination hc/2]
  exact halfD ((hz.left hq).add ((den_sq h).weaken (by decide)))

lemma delta_equation (w q z t : K) (ht : w=4*t) (hden : den w ≠ 0)
    (hm : mid w q z ≠ 0) :
    (qy w q z+yp)*(t*den w/mid w q z) = qx w-xp := by
  have hi : qy w q z+yp=yp*(2*mid w q z)/(den w)^2 := by
    unfold qy mid;field_simp
  rw [hi,qx,yp_eq]
  field_simp
  unfold den;rw [ht];ring

lemma nearby (ha : 3≤a) (hl : LocalU i l) (hw : w = 4*(2^a*l))
    (hq : Deep i 0 q) (hc : q+1=2*c) (hu : LocalU i c)
    (hz : Deep i 4 (z-1)) (d : Z2) (hd : d2 i (l/c) = j2 (co 2 d))
    (h : E.Nonsingular (qx w) (qy w q z)) :
    Close i a (pt h + -P) d := by
  have hlt := (deep_pow i a).right hl.int
  have hh : Deep i 5 w := by
    rw [hw,show (4:K)=2^2 by norm_num]
    exact ((deep_pow i 2).mul hlt).weaken (by omega)
  have hden := den_u hh
  have hg := mid_depth hh hq hc hz
  have hm : LocalU i (mid w q z) := by
    have he := hu.add hg (by decide)
    rwa [add_sub_cancel] at he
  let κ := (2^a*l)*den w/mid w q z
  have hk : Deep i a κ := (hlt.right hden.int).divU hm
  have hn : κ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    hl.ne) hden.ne) hm.ne
  have he : (qy w q z+yp)*κ = qx w-xp := delta_equation w q z _ hw hden.ne hm.ne
  have hx : qx w ≠ xp := by
    have hn' : qy w q z+yp ≠ 0 := by
      rw [show qy w q z+yp=yp*(2*mid w q z)/(den w)^2 by
        unfold qy mid;have := hden.ne;field_simp]
      exact div_ne_zero (mul_ne_zero neP (mul_ne_zero two_ne_zero hm.ne)) (pow_ne_zero _ hden.ne)
    exact sub_ne_zero.mp (he ▸ mul_ne_zero hn' hn)
  have xint : Deep i 0 (qx w) :=
    ((xpInt i).right ((deep_one i).sub (hh.int.left (deepS i)))).divU hden
  have yint : Deep i 0 (qy w q z) := (((ypInt i).right hq).right
    (oneU hz (by decide)).int).divU (by rw [sq];exact localM hden hden)
  apply delta_close ha h xint yint hk hn he hx hd
  have hb : Deep i 3 (c*den w-mid w q z) := by
    rw [show c*den w-mid w q z=c*(den w-1)-(mid w q z-c) by ring]
    exact (((den_small hh).left hu.int).weaken (by decide)).sub hg
  rw [show κ-2^a*(l/c) = (2^a*l)*(c*den w-mid w q z)/(mid w q z*c) by
    have := hm.ne;have hc' := hu.ne;unfold κ;field_simp]
  exact (hlt.mul hb).divU (localM hm hu)
end F82
