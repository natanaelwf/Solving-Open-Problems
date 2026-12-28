import Divisibility82
import Curve82

noncomputable section
namespace F82
open WeierstrassCurve.Affine
set_option maxHeartbeats 700000

variable {x y : K}
lemma inO {x : L2} {a : O2} (h : x^2=j2 a) :
    ∃ z : O2, x=j2 z ∧ z^2=a := by
  have hs : Simple (1:O2) := simple1 _ (by rw [map_one];decide)
  obtain ⟨u,hu⟩ := integral hs (show j2 1 * x^2 = j2 a by rw [map_one,one_mul,h])
  rw [one_mul] at hu
  rw [hu,map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
  · exact ⟨u,hh,hu.symm⟩
  · exact ⟨-u,by rw [map_neg,hh],by rw [neg_sq,hu]⟩

theorem dup_integral (i : Bool) (h : E.Nonsingular x y) :
    x^2-B ≠ 0 ∧ Deep i 0 (y/(x^2-B)) := by
  obtain ⟨a,t,hat,he⟩ := norm_rep (d2 i x)
  have ht : j2 t ≠ 0 := by
    rcases hat with hh|hh
    · rw [hh,map_one];exact one_ne_zero
    · intro hz
      rw [show jO 2 t = 0 from hz,hh,mul_zero,map_one] at he
      exact zero_ne_one he
  let b := e2 i
  let H := a^2+p2r*(b*t)^2
  have hu : (d2 i y * j2 t ^2)^2 = j2 (a*(a-b*t)*(a+p2r*(b*t))*t) := by
    rw [mul_pow,←map_pow,ns.mp h,map_mul,map_mul,map_sub,map_sub,de2,df2,fe2]
    simp only [b,p2r,map_mul,map_sub,map_neg,map_add,←he,j2]
    ring
  have hd : d2 i (x^2-B) * j2 t ^ 2 = j2 H := by
    rw [map_sub,map_pow,dB2,B2,fe2]
    simp only [H,b,p2r,map_mul,map_pow,map_neg,map_add,←he,j2]
    ring
  obtain ⟨z,hz,hz'⟩ := inO hu
  obtain ⟨hn,w,hw⟩ := frac_div (e2simple i) hat hz'
  have hg : d2 i (x^2-B) ≠ 0 :=
    left_ne_zero_of_mul (show d2 i (x^2-B)*j2 t^2 ≠ 0 by rw [hd];exact j_nz hn)
  refine ⟨fun e => hg (by rw [e,map_zero]),deep0.mpr ⟨w,?_⟩⟩
  have hwt : d2 i y * j2 t ^2 = d2 i (x^2-B)*j2 t^2 *j2 w := by
    rw [hz,hd,←map_mul,hw]
  rw [map_div₀,div_eq_iff hg]
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  rw [hwt];ring

lemma xdbl {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) :
    E.addX x x (E.slope x x y y) = (x^2-B)^2/(4*y^2) := by
  rw [x_add,m_dbl x hy]
  field_simp
  linear_combination -(16*D+32*x)*eqC h

theorem inv_dup (i : Bool) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    let X := E.addX x x (E.slope x x y y)
    X ≠ 0 ∧ Deep i 2 (1/X) := by
  intro X
  obtain ⟨hn,hd⟩ := dup_integral i h
  unfold X;rw [xdbl h hy]
  refine ⟨div_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)),?_⟩
  rw [one_div,inv_div,show 4*y^2/(x^2-B)^2 = 2^2*(y/(x^2-B))^2 by rw [div_pow];ring]
  exact (deep_pow i 2).right (hd.pow 2).int
end F82
