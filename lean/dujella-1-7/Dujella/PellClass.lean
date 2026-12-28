import Dujella.Counting
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Log

/-!
An elementary uniform Pell estimate, including the split case. We avoid a
class number bound. A primitive solution determines a square root of the
squarefree coefficient modulo the norm. Its gcd of differences with one fixed
root labels the class up to a factor of four.
-/
namespace D17.Pell
variable {D H r s t g h x y : ℤ}

def residue (D x y : ℤ) := Int.gcdB x y * x + Int.gcdA x y * D * y

theorem primitive_residue (e : x^2-D*y^2=H) (h : Int.gcd x y = 1) :
    H ∣ x - residue D x y * y ∧ H ∣ residue D x y ^ 2 - D := by
  have he := Int.gcd_eq_gcd_ab x y
  rw [h,Int.natCast_one] at he
  unfold residue
  constructor
  · refine ⟨Int.gcdA x y,?_⟩
    linear_combination x*he + Int.gcdA x y*e
  · refine ⟨Int.gcdB x y^2-D*Int.gcdA x y^2,?_⟩
    linear_combination (Int.gcdB x y^2-D*Int.gcdA x y^2)*e -
      D*(1+(x*Int.gcdA x y+y*Int.gcdB x y))*he

private theorem second_dvd (hH : H ≠ 0) (hr : H ∣ r^2-D) (ht : H ∣ t^2-D)
    (hg : (Int.gcd H (r-t):ℤ) = g) (he : H = g*h) :
    h ∣ r+t := by
  have hn : g ≠ 0 := fun hz => hH (by rw [he,hz,zero_mul])
  have h1 : H ∣ (r-t)*(r+t) := by
    convert dvd_sub hr ht using 1
    ring
  have h2 : H ∣ g*(r+t) := by
    rw [← hg,Int.gcd_eq_gcd_ab,add_mul]
    refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ?_
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left h1 _
  rw [he] at h2
  exact (mul_dvd_mul_iff_left hn).mp h2

theorem same_root_class (hD : Squarefree D) (hH : H ≠ 0)
    (ht : H ∣ t^2-D) (hr : H ∣ r^2-D) (hs : H ∣ s^2-D)
    (he : Int.gcd H (r-t) = Int.gcd H (s-t)) :
    H ∣ 4*(r-s) := by
  let g := (Int.gcd H (r-t):ℤ)
  have hr' : (Int.gcd H (r-t):ℤ) = g := rfl
  have hs' : (Int.gcd H (s-t):ℤ) = g := by rw [← he]
  obtain ⟨h,hh⟩ : g ∣ H := Int.gcd_dvd_left
  have h1 : g ∣ r-t := Int.gcd_dvd_right
  have h2 : g ∣ s-t := by rw [← hs']; exact Int.gcd_dvd_right
  have h3 := second_dvd hH hr ht hr' hh
  have h4 := second_dvd hH hs ht hs' hh
  let f := (Int.gcd g h:ℤ)
  have hg : f ∣ g := Int.gcd_dvd_left
  have hhh : f ∣ h := Int.gcd_dvd_right
  have hf : f ∣ 4 := by
    have h5 : f ∣ 2*r := by
      convert dvd_add (hg.trans h1) (hhh.trans h3) using 1
      ring
    have h6 : f*f ∣ H := by rw [hh]; exact mul_dvd_mul hg hhh
    apply hD.dvd_of_squarefree_of_mul_dvd_mul_right
    convert dvd_sub (mul_dvd_mul h5 h5) (dvd_mul_of_dvd_right (h6.trans hr) 4) using 1
    ring
  have hA : g ∣ r-s := by convert dvd_sub h1 h2 using 1; ring
  have hB : h ∣ r-s := by convert dvd_sub h3 h4 using 1; ring
  have hC : H ∣ f*(r-s) := by
    rw [show f = _ from Int.gcd_eq_gcd_ab g h,add_mul]
    rw [hh]
    apply dvd_add
    · rw [mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hB _)
    · rw [mul_comm g h,mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hA _)
  exact hC.trans (mul_dvd_mul_right hf _)

theorem determinant {u v : ℤ} (hr : H ∣ x-r*y) (hs : H ∣ u-s*v)
    (he : H ∣ 4*(r-s)) : H ∣ 4*(x*v-u*y) := by
  convert dvd_add (dvd_mul_of_dvd_left he (y*v))
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hr v)
      (dvd_mul_of_dvd_left hs y)) 4) using 1
  ring

end D17.Pell
