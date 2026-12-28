import Base82

/-! Rational formulas in the chart t = -x/y, w = -1/y. -/
noncomputable section
namespace F82
section
variable {x y u v X Y m n d b : K}
def tc (x y : K) := -x/y
def wc (y : K) := -1/y
def numerator (d b t w q : K) := t^2+t*q+q^2+d*(t+q)*w+b*w^2
def denominator (d b q w z : K) := 1-(d*q^2+b*q*(w+z))
def divisor (d b l : K) := 1+(d*l+b*l^2)

lemma chart_eq (hy : y ≠ 0) (h : y^2=x^3+d*x^2+b*x) :
    wc y = tc x y^3+d*tc x y^2*wc y+b*tc x y*wc y^2 := by
  unfold wc tc
  field_simp
  linear_combination -h

lemma line_chart (hy : y ≠ 0) (h : y=m*x+n) :
    m*tc x y+n*wc y = -1 := by
  unfold tc wc
  field_simp
  linear_combination h

lemma den_relation (hy : y ≠ 0) (hv : v ≠ 0) (h : y^2=x^3+d*x^2+b*x) (g : v^2=u^3+d*u^2+b*u)
    (hm : y=m*x+n) (hn : v=m*u+n)
    (he : x=u → y=v → m*(2*y)=3*x^2+2*d*x+b)
    (hd : denominator d b (tc u v) (wc y) (wc v) ≠ 0) :
    m*denominator d b (tc u v) (wc y) (wc v) + n*numerator d b (tc x y) (wc y) (tc u v) = 0 := by
  have hh : (wc y-wc v)*denominator d b (tc u v) (wc y) (wc v) =
      (tc x y-tc u v)*numerator d b (tc x y) (wc y) (tc u v) := by
    unfold denominator numerator
    linear_combination chart_eq hy h - chart_eq hv g
  by_cases ht : tc x y=tc u v
  · rw [ht,sub_self,zero_mul] at hh
    have hw := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd)
    have hy' : y=v := by
      unfold wc at hw;field_simp at hw;linear_combination hw
    rw [←hy'] at ht he ⊢
    have hx : x=u := by
      unfold tc at ht;field_simp at ht;linear_combination -ht
    subst u
    have hs := he rfl rfl
    rw [show n = y-m*x by rw [hm];ring]
    unfold denominator numerator tc wc
    field_simp
    linear_combination 3*m*h-y*hs
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  linear_combination denominator d b (tc u v) (wc y) (wc v) *
    (line_chart hy hm - line_chart hv hn) - n*hh

theorem chart_vieta (hy : y ≠ 0) (hv : v ≠ 0) (hn : n ≠ 0)
    (h1 : x+u+X=m^2-d) (h2 : x*u+x*X+u*X+2*m*n=b) (h3 : x*u*X=n^2)
    (ey : y=m*x+n) (ev : v=m*u+n) (eY : -Y=m*X+n)
    (hd : divisor d b (-m/n) ≠ 0) :
    Y ≠ 0 ∧
    tc X Y = tc x y + tc u v + (d+2*b*(-m/n))*(-1/n) / divisor d b (-m/n) ∧
    wc Y = (-m/n)*tc X Y - (-1/n) := by
  have eq1 : y*v*(-Y)=n^3*divisor d b (-m/n) := by
    rw [ey,ev,eY]
    have he : n^3*divisor d b (-m/n) = n*(n^2-d*m*n+b*m^2) := by
      unfold divisor;field_simp;ring
    rw [he];linear_combination m^3*h3 + m^2*n*h2 + m*n^2*h1
  have nY : Y ≠ 0 := by
    intro h
    apply mul_ne_zero (pow_ne_zero 3 hn) hd
    rw [←eq1,h,neg_zero,mul_zero]
  refine ⟨nY,?_,?_⟩
  · have eq2 : x*v*(-Y)+u*y*(-Y)+X*y*v=n*(2*m*b-d*n) := by
      rw [ey,ev,eY]
      linear_combination 3*m^2*h3 + 2*m*n*h2+n^2*h1
    rw [←sub_eq_iff_eq_add',eq_div_iff hd]
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    rw [mul_left_comm,←eq1]
    unfold tc;field_simp
    linear_combination eq2
  · unfold tc wc
    field_simp;linear_combination eY
end
end F82
