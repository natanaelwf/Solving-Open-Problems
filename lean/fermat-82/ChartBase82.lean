import Chord82
import Curve82
import Deep82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 240000
attribute [local irreducible] Deep LocalU d2 D B E

def tt : Pt → K
  | .zero => 0
  | .some x y _ => tc x y
def ww : Pt → K
  | .zero => 0
  | .some _ y _ => wc y
def regular : Pt → Prop
  | .zero => True
  | .some _ y _ => y ≠ 0

structure Small (i : Bool) (n : ℕ) (A : Pt) : Prop where
  reg : regular A
  dep : Deep i n (tt A)
  aux : Deep i (3*n) (ww A)

variable {i : Bool} {m n : ℕ} {A C : Pt} {x y u v : K}

lemma small_zero (i : Bool) (n : ℕ) : Small i n 0 :=
  ⟨trivial,deep_zero ..,deep_zero ..⟩
lemma Small.weaken (h : Small i n A) (hm : m ≤ n) : Small i m A :=
  ⟨h.reg,h.dep.weaken hm,h.aux.weaken (by omega)⟩

lemma num_deep {t w q : K} (a : Deep i n t) (b : Deep i (3*n) w) (c : Deep i n q) :
    Deep i (2*n) (numerator D B t w q) := by
  have h : Deep i (2*n) (t^2+t*q+q^2) :=
    (((a.pow 2).weaken (by omega)).add ((a.mul c).weaken (by omega))).add
      ((c.pow 2).weaken (by omega))
  exact (h.add (((a.add c).left (deepD i) |>.mul b).weaken (by omega))).add
    (((b.pow 2).left (deepB i)).weaken (by omega))

lemma den_unit {q w z : K} (hn : 0<n) (a : Deep i n q) (b : Deep i (3*n) w)
    (c : Deep i (3*n) z) : LocalU i (denominator D B q w z) := by
  have h := (a.pow 2).left (deepD i)
  exact (h.add (((a.left (deepB i)).mul (b.add c)).weaken (by omega))).oneSub (by omega)

lemma slope_local (hn : 0<n) (h : E.Nonsingular x y) (g : E.Nonsingular u v)
    (ha : Small i n (pt h)) (hc : Small i n (pt g))
    {m l : K} (hm : y=m*x+l) (hu : v=m*u+l)
    (he : x=u → y=v → m*(2*y)=3*x^2+2*D*x+B) :
    l ≠ 0 ∧ Deep i (2*n) (-m/l) ∧ Deep i (3*n) (-1/l) := by
  have hy : y ≠ 0 := ha.reg
  have hv : v ≠ 0 := hc.reg
  have ht : Deep i n (tc x y) := ha.dep
  have hw : Deep i (3*n) (wc y) := ha.aux
  have hq : Deep i n (tc u v) := hc.dep
  have hz : Deep i (3*n) (wc v) := hc.aux
  have hd := den_unit hn hq hw hz
  have heq := den_relation hy hv (eqC h) (eqC g) hm hu he hd.ne
  have hl := line_chart hy hm
  have hl' : l ≠ 0 := by
    intro e
    rw [e,zero_mul,add_zero] at heq
    have hh := (mul_eq_zero.mp heq).resolve_right hd.ne
    simp [e,hh] at hl
  have slope : Deep i (2*n) (-m/l) := by
    have hh := (num_deep ht hw hq).divU hd
    convert hh using 1
    rw [div_eq_div_iff hl' hd.ne]
    linear_combination -heq
  refine ⟨hl',slope,?_⟩
  rw [show -1/l = wc y - (-m/l)*tc x y by field_simp;linear_combination -hl]
  exact hw.sub ((slope.mul ht).weaken (by omega))

end F82
