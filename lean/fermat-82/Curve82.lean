import Roots82
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

noncomputable section
namespace F82
open WeierstrassCurve Affine
set_option maxHeartbeats 2000000

def E : Affine K := ⟨0,-(e+f),0,e*f,0⟩
abbrev Pt := E.Point
abbrev pt {x y : K} (h : E.Nonsingular x y) : Pt := .some x y h

theorem e_ne : e ≠ 0 := ue.ne
theorem f_ne : f ≠ 0 := uf.ne
theorem ef_ne : e-f ≠ 0 := uef.ne

variable {x y u v : K}

theorem ns : E.Nonsingular x y ↔ y^2=x*(x-e)*(x-f) := by
  have hd : E.Δ = 16*(e*f*(e-f))^2 := by
    simp only [E,Δ,b₂,b₄,b₆,b₈];ring
  have hn : E.Δ ≠ 0 := by
    rw [hd];exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero e_ne f_ne) ef_ne))
  rw [←equation_iff_nonsingular_of_Δ_ne_zero hn,equation_iff]
  simp only [E,zero_mul,add_zero]
  ring_nf
theorem eqC (h : E.Nonsingular x y) : y^2 = x^3+D*x^2+B*x := by
  rw [ns.mp h,B,←neg_neg D,←ef];ring
theorem negY_eq (x y : K) : E.negY x y = -y := by simp [E,negY]
theorem nY (x : K) (hy : y ≠ 0) : y ≠ E.negY x y := by
  rw [negY_eq];intro h;exact hy (by linear_combination h/2)
theorem x_add (x u m : K) : E.addX x u m = m^2-D-x-u := by
  simp only [addX,E,ef];ring
theorem y_add (x u y m : K) : E.addY x u y m = m*(x-E.addX x u m)-y := by
  rw [addY,negY_eq,negAddY];ring
theorem m_dbl (x : K) (hy : y ≠ 0) : E.slope x x y y = (3*x^2+2*D*x+B)/(2*y) := by
  rw [slope_of_Y_ne rfl (nY x hy),negY_eq]
  simp only [E,B,ef];ring

lemma chord (h : E.Nonsingular x y) (g : E.Nonsingular u v)
    (ne : ¬(x=u ∧ y=E.negY u v)) :
    let m := E.slope x u y v
    let X := E.addX x u m
    x*u+x*X+u*X+2*m*(y-m*x)=B ∧ m*(x-u) = y-v := by
  intro m X
  have hx := eqC h
  have hu := eqC g
  by_cases he : x=u
  · subst u
    have hs : y=v := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm) with H|H
      · exact H
      · exact (ne ⟨rfl,by rw [negY_eq,H]⟩).elim
    subst v
    have hne := fun e => ne ⟨rfl,e⟩
    have hy : y ≠ 0 := fun eq => hne (by rw [negY_eq,eq,neg_zero])
    have h' : m*(2*y) = 3*x^2+2*D*x+B :=
      (eq_div_iff (mul_ne_zero two_ne_zero hy)).mp (m_dbl x hy)
    refine ⟨?_,by ring⟩
    unfold X;rw [x_add];linear_combination h'
  · have hs : m*(x-u)=y-v := (eq_div_iff (sub_ne_zero.mpr he)).mp (slope_of_X_ne he)
    refine ⟨?_,hs⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    unfold X;rw [x_add]
    linear_combination hx - hu + (2*y-m*(x-u)+v-y)*hs

theorem halve (h : E.Nonsingular x y) {a b c : K}
    (ea : x=a^2) (eb : x-e=b^2) (ec : x-f=c^2) (ey : y=a*b*c) :
    ∃ Z : Pt, Z+Z=pt h := by
  let X := x+a*b+b*c+c*a
  let Y := (a+b)*(b+c)*(c+a)
  have Y0 : Y≠0 := by
    have he {s t : K} (H : s^2 ≠ t^2) : s+t≠0 := by
      intro hh
      exact H (by rw [eq_neg_of_add_eq_zero_left hh,neg_sq])
    unfold Y
    refine mul_ne_zero (mul_ne_zero (he ?_) (he ?_)) (he ?_)
    · intro hh;apply e_ne;linear_combination ea-eb+hh
    · intro hh;apply ef_ne;linear_combination ec-eb-hh
    · intro hh;apply f_ne;linear_combination ea-ec-hh
  have ev : e=x-b^2 := by linear_combination -eb
  have ew : f=x-c^2 := by linear_combination -ec
  have ne := nY X Y0
  have H : E.Nonsingular X Y := by
    rw [ns,ev,ew];unfold X Y;rw [ea];ring
  have hs : E.slope X X Y Y=a+b+c := by
    rw [slope_of_Y_ne rfl ne,div_eq_iff (sub_ne_zero.mpr ne),negY_eq]
    simp only [E,ev,ew,X,Y,ea];ring
  refine ⟨pt H,?_⟩
  unfold pt
  rw [Point.add_self_of_Y_ne ne,Point.some.injEq,hs]
  simp only [addY,negY,negAddY,addX,E,ev,ew,X,Y,ey,ea]
  constructor <;> ring

theorem halve_of (h : E.Nonsingular x y) (hx : x ≠ 0) (he : x-e ≠ 0)
    (ha : x ≃₂ 1) (hb : x-e ≃₂ 1) : ∃ Z : Pt, Z+Z=pt h := by
  have hc : x-f ≃₂ 1 := by
    have hh : (x-f)*(x*(x-e)) ≃₂ 1 := ⟨y,by rw [ns.mp h];ring⟩
    exact (hh.cancel (mul_ne_zero hx he)).trans (by simpa only [one_mul] using ha.mul hb)
  obtain ⟨a,ea⟩ := ha.sq
  obtain ⟨b,eb⟩ := hb.sq
  obtain ⟨c,ec⟩ := hc.sq
  have hn := ns.mp h
  rw [ec,eb,ea,←mul_pow,←mul_pow] at hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with hh|hh
  · exact halve h ea eb ec hh
  · exact halve h (a:= -a) (by rw [neg_sq,ea]) eb ec (by rw [hh];ring)
end F82
