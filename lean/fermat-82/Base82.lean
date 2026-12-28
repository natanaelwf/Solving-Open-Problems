import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.AlgHom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Quadratic fields, square classes and the norm. -/
noncomputable section
namespace F82
open QuadraticAlgebra
abbrev Ext {A : Type} [CommRing A] (d : A) := QuadraticAlgebra A d 0
def root {A : Type} [CommRing A] (d : A) : Ext d := ⟨0,1⟩

variable {A B : Type} [Field A] [Field B] {x y z u v : A}
def Same (x y : A) : Prop := ∃ t : A, x = y*t^2
infix:50 " ≃₂ " => Same

theorem Same.refl (x : A) : x ≃₂ x := ⟨1,by ring⟩
theorem Same.of_sq (t : A) : t^2 ≃₂ 1 := ⟨t,by ring⟩
theorem Same.symm (h : x ≃₂ y) (hx : x ≠ 0) : y ≃₂ x := by
  obtain ⟨t,rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl;simp at hx
  exact ⟨1/t,by field_simp⟩
theorem Same.trans (h : x ≃₂ y) (g : y ≃₂ z) : x ≃₂ z := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨s*t,by ring⟩
theorem Same.mul (h : x ≃₂ y) (g : z ≃₂ v) : x*z ≃₂ y*v := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨s*t,by ring⟩
theorem Same.map (h : x ≃₂ y) (f : A →+* B) : f x ≃₂ f y := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨f t,by rw [map_mul,map_pow]⟩
theorem Same.div (h : x ≃₂ y) (g : z ≃₂ v) : x/z ≃₂ y/v := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := g
  exact ⟨t/s,by rw [div_pow,mul_div_mul_comm]⟩
theorem Same.sq (h : x ≃₂ 1) : ∃ t, x = t^2 := by simpa [Same] using h
theorem Same.left (h : x ≃₂ y) : x*y ≃₂ 1 := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t*y,by ring⟩
theorem Same.cancel (h : x*y ≃₂ 1) (hy : y ≠ 0) : x ≃₂ y := by
  obtain ⟨t,ht⟩ := h.sq
  exact ⟨t/y,by rw [div_pow,←ht];field_simp⟩

variable {d : A}
theorem root_sq (d : A) : root d ^2 = algebraMap A (Ext d) d := by
  ext <;> simp [root,sq]
def liftQ (f : A →+* B) (s : B) (hs : s^2 = f d) : Ext d →+* B where
  toFun x := f x.re + f x.im * s
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp;ring
  map_mul' x y := by
    simp
    linear_combination -f x.im * f y.im * hs

@[simp] theorem liftQ_apply (f : A →+* B) (s : B) (hs : s^2 = f d) (x : Ext d) :
    liftQ f s hs x = f x.re + f x.im * s := rfl

lemma qform (x : Ext d) : norm x = x.re^2 - d*x.im^2 := by
  rw [norm_def];ring

lemma descent [CharZero A] [Fact (∀ t : A, t^2 ≠ d+0*t)] (x : Ext d)
    (hx : x ≠ 0) (h : norm x ≃₂ 1) : ∃ a : A, a ≠ 0 ∧ x ≃₂ algebraMap A (Ext d) a := by
  obtain ⟨t,ht⟩ := h.sq
  rw [qform] at ht
  have hit : ∃ w : A, x.re+w ≠ 0 ∧ x.re^2-d*x.im^2=w^2 := by
    by_cases h : x.re+t = 0
    · refine ⟨-t,?_,by rw [neg_sq];exact ht⟩
      intro h'
      have h0 : t = 0 := by linear_combination h / 2 - h' / 2
      have hn : norm x = 0 := by rw [qform,ht,h0];ring
      exact hx (norm_eq_zero_iff_eq_zero.mp hn)
    · exact ⟨t,h,ht⟩
  obtain ⟨w,hw,ht'⟩ := hit
  let a := 2*(x.re+w)
  have ha : a ≠ 0 := mul_ne_zero two_ne_zero hw
  let f := algebraMap A (Ext d)
  refine ⟨a,ha,(x+f w)/f a,?_⟩
  have hf : f a ≠ 0 := fun h => ha (f.injective (h.trans (map_zero f).symm))
  have he : x*f a = (x+f w)^2 := by
    ext <;> simp [f,a,sq] <;> first | ring1 | linear_combination ht'
  change x = f a * _
  rw [div_pow,←he]
  field_simp

abbrev F := Ext (2:ℚ)
instance twoIrr : Fact (∀ x : ℚ, x^2 ≠ 2 + 0*x) := by
  constructor
  intro x hx
  have he : IsSquare ((2:ℕ):ℚ) := ⟨x,by norm_num at hx ⊢;rw [←sq,hx]⟩
  obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp he
  by_cases h : z ≤ 1 <;> nlinarith

abbrev K := Ext (41:F)
instance irr41 : Fact (∀ x : F, x^2 ≠ 41+0*x) := by
  constructor
  intro x hx
  have hi := congrArg im hx
  have hr := congrArg re hx
  simp [sq] at hi hr
  have aux (j : ℕ) (hj : j = 41 ∨ j = 82) (z : ℚ) (hz : (j:ℚ) = z^2) : False := by
    obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare (j:ℚ) from ⟨z,by rw [hz,sq]⟩)
    rcases hj with rfl|rfl
    · by_cases h : n ≤ 6 <;> nlinarith
    · by_cases h : n ≤ 9 <;> nlinarith
  rcases mul_eq_zero.mp (show x.re*x.im = 0 by linarith) with h|h
  · exact aux 82 (Or.inr rfl) (2*x.im) (by norm_num; rw [h] at hr; linarith)
  · exact aux 41 (Or.inl rfl) x.re (by norm_num;rw [h] at hr;linarith)

def s : F := root 2
def inc : F →+* K := algebraMap F K
def S : K := inc s
def r : K := root 41

theorem s_sq : s^2 = 2 := by simp [s,root_sq]
theorem S_sq : S^2 = 2 := by rw [S,←map_pow,s_sq];rw [map_ofNat]
theorem r_sq : r^2 = 41 := by rw [r,root_sq];rw [map_ofNat]

end F82
