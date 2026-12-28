import Dujella.Invariant
noncomputable section
namespace D17
open Set

theorem project_pow {α β : Type} {S : Set α} (hs : S.Finite) (f : α → β)
    {U : ℤ} (hu : Large U) {i j : ℕ} (him : size (f '' S) ≤ (U:ℝ)^i)
    (hf : ∀ b ∈ f '' S, size {x ∈ S | f x = b} ≤ (U:ℝ)^j) :
    size S ≤ (U:ℝ)^(i+j) := by
  rw [pow_add]
  refine (fiber_le hs f (hs.image _) (fun x hx => ⟨x,hx,rfl⟩) hf).trans ?_
  exact mul_le_mul_of_nonneg_right him (pow_nonneg hu.rpos.le _)

namespace Large
variable {U n a b c : ℤ} (hu : Large U)
include hu
theorem cast_up {i : ℕ} (hi : 1 ≤ i) : U ≤ U^i :=
  (pow_one U).symm.le.trans (hu.grow hi)
theorem cast_rup {i : ℕ} (hi : 1 ≤ i) : (U:ℝ) ≤ (U:ℝ)^i :=
  (pow_one (U:ℝ)).symm.le.trans (hu.rgrow hi)

theorem rplus {a b : ℝ} {i : ℕ} (ha : a ≤ (U:ℝ)^i) (hb : b ≤ (U:ℝ)^i) :
    a+b ≤ (U:ℝ)^(i+1) := by
  rw [pow_succ]
  have h2 : (2:ℝ) ≤ U := by exact_mod_cast (show (2:ℤ) ≤ U by have := hu.bot; omega)
  linarith only [ha,hb,mul_le_mul_of_nonneg_right h2 (pow_nonneg hu.rpos.le i)]

theorem abs_bound {x : ℤ} (hx : 0 ≤ x) (hl : x ≤ U^240) : |x| ≤ U^500 := by
  rw [abs_of_nonneg hx]
  exact hl.trans (hu.grow (by decide))

theorem extensions (hn : n ≠ 0) (hm : |n| ≤ U) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ U^240) {S : Set ℤ} (hs : S.Finite)
    (hv : ∀ c ∈ S, 0 < c ∧ c ≤ U^240 ∧ Sq (a*c+n) ∧ Sq (b*c+n)) :
    size S ≤ (U:ℝ)^3 := by
  have hm' := hm.trans (hu.cast_up (by decide : 1 ≤ 500))
  refine hu.two_squares ha (ha.trans hab) (hu.abs_bound ha.le (hab.le.trans hb))
    (hu.abs_bound (ha.trans hab).le hb) hm' hm' ?_ hs ?_
  · exact fun he => hab.ne (mul_right_cancel₀ hn he.symm)
  · rintro c hc
    obtain ⟨hc',hl,hs,ht⟩ := hv c hc
    exact ⟨hu.abs_bound hc'.le hl,hs,ht⟩

theorem root_range {R : Set ℤ} {i : ℕ}
    (hv : ∀ a ∈ R, 0 ≤ a ∧ a ≤ U^i) : size R ≤ (U:ℝ)^(i+1) := by
  let m := (U^(i+1)).toNat
  have he : (m:ℝ) = (U:ℝ)^(i+1) := by
    unfold m
    exact_mod_cast (Int.toNat_of_nonneg (pow_nonneg hu.pos.le (i+1)))
  rw [← he,← size_Icc m]
  refine size_inj (finite_Icc _ _) (fun a => a.toNat+1) ?_ ?_
  · intro a ha
    obtain ⟨h0,h1⟩ := hv a ha
    have h2 := hu.plus h1 (one_le_pow₀ (n:=i) hu.one)
    change 1 ≤ a.toNat+1 ∧ a.toNat+1 ≤ (U^(i+1)).toNat
    omega
  · intro a ha b hb he'
    have := (hv a ha).1
    have := (hv b hb).1
    dsimp only at he'
    omega

theorem pairs {S : Set (ℤ × ℤ)} (hs : S.Finite) (n : ℤ) {i : ℕ}
    (hv : ∀ z ∈ S, 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 ≤ U^5000 ∧
      Sq (z.1*z.2+n) ∧ rt (z.1*z.2+n) ≤ U^i) :
    size S ≤ (U:ℝ)^(i+1+1) := by
  let f (z : ℤ × ℤ) := rt (z.1*z.2+n)
  refine project_pow hs f hu (i:=i+1) (j:=1) (hu.root_range ?_) ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨rt_nn _,(hv _ hz).2.2.2.2⟩
  · intro r hr
    let H := r^2-n
    have he {z} (hz : z ∈ S) (hf : f z = r) : H = z.1*z.2 := by
      unfold H
      rw [← hf,(show f z^2=z.1*z.2+n from
        (hv z hz).2.2.2.1.sq)]
      ring
    obtain ⟨z,hz,hf⟩ := hr
    have h1 := hv z hz
    have hp : 0 < H := (he hz hf).symm ▸ mul_pos h1.1 h1.2.1
    have hh : |H| ≤ U^5000 := by rw [abs_of_pos hp,he hz hf]; exact h1.2.2.1
    rw [pow_one]
    refine le_trans (size_inj (Finset.finite_toSet H.natAbs.divisors)
      (fun p => p.1.natAbs) ?_ ?_) (hu.divisors hp.ne' hh)
    · rintro p ⟨h,hf⟩
      apply Pell.dvd_nat hp.ne'
      rw [Int.natAbs_of_nonneg (hv p h).1.le,he h hf]
      exact dvd_mul_right _ _
    · rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ heq
      have ha := (hv p hp).1
      have hb := (hv q hq).1
      dsimp only at heq
      have hn : p.1=q.1 := by omega
      have hh' := (he hp hp').symm.trans (he hq hq')
      rw [← hn] at hh'
      exact Prod.ext hn (mul_left_cancel₀ ha.ne' hh')
end Large
end D17
