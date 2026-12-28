import FlatInput
import JSP300.FlagLength

/-! Complete the Galois rows by symmetries of x² - rxy + y². The Gram matrix plus the identity is exactly proportional to the matrix of the dual form. -/
noncomputable section
namespace ATG44.Gram
open NumberField Erdos364 Matrix Finset
open scoped ComplexConjugate Classical

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def form (r : ℂ) : M := !![2,r;r,2]
def prodRow (z : Fin 2 → ℂ) : M := fun i j => conj (z i)*z j

variable {R : Type*} [CommRing R]

def first (r : R) : Fin 2 → Fin 2 → R := ![![2,r],![r,2]]
def four (r x y : R) : Fin 4 → Fin 2 → R :=
  ![![x,y],![x,r*x-y],![r*x-2*y,2*x-r*y],![r*x-2*y,x-r*y]]

def scale (r x y : ℂ) := ‖x‖^2 + ‖r*x-2*y‖^2

lemma first_sum {r : ℂ} (hr : r^2=3) (hc : conj r=r) :
    1 + ∑ i : Fin 2, prodRow (first r i) = (4:ℂ) • form r := by
  rw [Fin.sum_univ_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [prodRow,first,form,hc,map_ofNat] <;> grind

lemma scale_eq (r x y : ℂ) :
    (scale r x y:ℂ) = conj x*x+conj (r*x-2*y)*(r*x-2*y) := by
  rw [scale,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.conj_mul',Complex.conj_mul']

set_option maxHeartbeats 450000 in
lemma four_sum {r : ℂ} (hr : r^2=3) (hc : conj r=r) (x y : ℂ) :
    ∑ i : Fin 4, prodRow (four r x y i) = (scale r x y:ℂ) • form r := by
  rw [Fin.sum_univ_four,scale_eq]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [prodRow,four,form,hc,map_ofNat] <;> grind

lemma det_form {r : ℂ} (hr : r^2=3) (a : ℝ) :
    ((a:ℂ) • form r).det = (a:ℂ)^2 := by
  simp [Matrix.det_fin_two,form]
  linear_combination -(a:ℂ)^2 * hr

lemma inv_form {r : ℂ} (hr : r^2=3) {a : ℝ} (ha : 0 < a) :
    ((a:ℂ) • form r)⁻¹ = (a:ℂ)⁻¹ • form (-r) := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply Matrix.inv_eq_right_inv
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [form,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> grind

lemma metric {r : ℂ} (hr : r^2=3) {a : ℝ} (ha : 0 < a) (z : Fin 2 → ℂ)
    (h0 : conj (z 0) = z 0) (h1 : conj (z 1) = z 1) :
    (z ᵥ* ((a:ℂ) • form r)⁻¹) ⬝ᵥ star z =
      2 * (z 0 ^ 2 - r * z 0 * z 1 + z 1 ^ 2) / (a:ℂ) := by
  rw [inv_form hr ha]
  simp [dotProduct,vecMul,form,Fin.sum_univ_two,h0,h1]
  ring

end ATG44.Gram
