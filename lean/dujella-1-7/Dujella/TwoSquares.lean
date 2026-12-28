import Dujella.PellCount

noncomputable section
namespace D17
open Set
def Sq (z : ℤ) := ∃ r : ℤ, r^2 = z

open Classical in
def rt (z : ℤ) : ℤ := if h : Sq z then |Classical.choose h| else 0

theorem rt_nn (z : ℤ) : 0 ≤ rt z := by
  unfold rt
  split
  · exact abs_nonneg _
  · exact le_rfl
theorem Sq.sq {z : ℤ} (h : Sq z) : (rt z)^2 = z := by
  rw [rt,dif_pos h,sq_abs]; exact Classical.choose_spec h

theorem rt_eq {x z : ℤ} (hx : 0 ≤ x) (he : x^2 = z) : rt z = x := by
  nlinarith [rt_nn z,Sq.sq (show Sq z from ⟨x,he⟩)]

namespace Large
variable {U A B F G : ℤ} {S : Set ℤ} (hu : Large U)
include hu

omit hu in
theorem mul_cap {a b : ℤ} {i j : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ U^i) (hb' : b ≤ U^j) : a*b ≤ U^(i+j) := by
  rw [pow_add]
  exact mul_le_mul ha' hb' hb (ha.trans ha')

theorem rt_cap {a x z : ℤ} (ha : |a| ≤ U^500) (hx : |x| ≤ U^500)
    (hz : |z| ≤ U^500) (he : Sq (a*x+z)) : rt (a*x+z) ≤ U^501 := by
  apply le_of_sq_le_sq _ (pow_nonneg hu.pos.le 501)
  rw [he.sq,← pow_mul]
  exact (hu.plus ((le_abs_self _).trans (hu.times ha hx))
      ((le_abs_self _).trans (hz.trans (hu.grow (by decide : 500 ≤ 500+500))))).trans
    (hu.grow (by decide))

theorem two_squares (ha : 0 < A) (hb : 0 < B)
    (haa : |A| ≤ U^500) (hbb : |B| ≤ U^500) (hf : |F| ≤ U^500) (hg : |G| ≤ U^500)
    (hn : B*F ≠ A*G) (hs : S.Finite)
    (hv : ∀ t ∈ S, |t| ≤ U^500 ∧ Sq (A*t+F) ∧ Sq (B*t+G)) :
    size S ≤ (U:ℝ)^3 := by
  let H := B*(B*F-A*G)
  have hH : H ≠ 0 := mul_ne_zero hb.ne' (sub_ne_zero.mpr hn)
  have hT : |H| ≤ U^5000 := by
    have h1 := (abs_sub (B*F) (A*G)).trans (hu.plus (hu.times hbb hf) (hu.times haa hg))
    exact (hu.times hbb h1).trans (hu.grow (by decide))
  obtain ⟨d,b,hd,hb',he,hsf⟩ := Nat.sq_mul_squarefree_of_pos
    (Int.natAbs_pos.mpr (mul_pos ha hb).ne')
  have he' : (b:ℤ)^2*d = A*B := by
    have he'' := congrArg (Nat.cast (R:=ℤ)) he
    rw [Nat.cast_mul,Nat.cast_pow,Int.natAbs_of_nonneg (mul_pos ha hb).le] at he''
    exact he''
  have hb1 : (b:ℤ) ≤ U^500 := by
    apply le_of_sq_le_sq _ (pow_nonneg hu.pos.le _)
    calc
      _ ≤ (b:ℤ)^2*d := le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast
        (show 1 ≤ d from hd))
      _ = _ := he'
      _ ≤ _ := by
        rw [← pow_mul]
        exact (le_abs_self _).trans (hu.times haa hbb)
  let X (t : ℤ) := B*rt (A*t+F)
  let Y (t : ℤ) := (b:ℤ)*rt (B*t+G)
  apply Pell.count_bound hu (show 0 < (d:ℤ) by exact_mod_cast hd)
    (Int.squarefree_natCast.mpr hsf) hH hT hs X Y
  · intro i hi j hj heq
    have hh := mul_left_cancel₀ hb.ne' heq
    have hii := (hv i hi).2.1.sq
    have hjj := (hv j hj).2.1.sq
    rw [hh,hjj] at hii
    exact (mul_left_cancel₀ ha.ne' (add_right_cancel hii)).symm
  · intro t ht
    obtain ⟨ht',ha',hb''⟩ := hv t ht
    have h1 := rt_nn (A*t+F)
    have h2 := rt_nn (B*t+G)
    refine ⟨mul_nonneg hb.le h1,mul_nonneg (Int.natCast_nonneg _) h2,?_,?_⟩
    · have hx := mul_cap hb.le h1 ((le_abs_self _).trans hbb) (hu.rt_cap haa ht' hf ha')
      have hy := mul_cap (Int.natCast_nonneg b) h2 hb1 (hu.rt_cap hbb ht' hg hb'')
      exact (hu.plus hx hy).trans (hu.grow (by decide))
    · unfold X Y H
      rw [mul_pow,mul_pow,ha'.sq,hb''.sq]
      linear_combination -(B*t+G)*he'
end Large
end D17
