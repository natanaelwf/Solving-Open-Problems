import AllIntegers82

/-!
# Fermat 82
Classification of all integer solutions to x⁴ + y⁴ = 82z⁴, including the primitive positive case and the normalized rational form. Auxiliary definitions are in F82.
-/
namespace F82

/-- Integer classification in both directions. -/
theorem fermat82 (x y z : ℤ) :
    x^4 + y^4 = 82*z^4 ↔
    (|x|=|z| ∧ |y|=3*|z|) ∨ (|x|=3*|z| ∧ |y|=|z|) := by
  refine ⟨all_solutions x y z,?_⟩
  intro h
  have fourth (n : ℤ) : |n|^4=n^4 := by
    rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
  rw [←fourth x,←fourth y,←fourth z]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> ring

/-- The three coordinates have greatest common divisor one. -/
def Primitive (x y z : ℤ) : Prop := Nat.gcd (Int.gcd x y) z.natAbs = 1

/-- A positive primitive solution is precisely one of the two listed triples. -/
theorem primitive_positive {x y z : ℤ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (x^4 + y^4 = 82*z^4 ∧ Primitive x y z) ↔
    ((x,y,z)=(1,3,1) ∨ (x,y,z)=(3,1,1)) := by
  constructor
  · rintro ⟨he,hp⟩
    rw [fermat82,abs_of_pos hx,abs_of_pos hy,abs_of_pos hz] at he
    have ha : z ∣ x ∧ z ∣ y := by
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> simp
    have hd : z.natAbs ∣ Nat.gcd (Int.gcd x y) z.natAbs := by
      rw [Int.gcd_eq_natAbs]
      exact Nat.dvd_gcd (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha.1)
        (Int.natAbs_dvd_natAbs.mpr ha.2)) (dvd_refl _)
    rw [show Nat.gcd (Int.gcd x y) z.natAbs = 1 from hp] at hd
    have ha' := Nat.eq_one_of_dvd_one hd
    simp only [Prod.mk.injEq];omega
  intro h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold Primitive <;> decide

/-- The two positive rational pairs with all choices of signs. -/
theorem rational82 (x y : ℚ) :
    x^4 + y^4 = 82 ↔ (|x|=1 ∧ |y|=3) ∨ (|x|=3 ∧ |y|=1) := by
  constructor
  · intro h
    let a : ℤ := x.num*y.den
    let b : ℤ := y.num*x.den
    let c : ℤ := (x.den:ℤ)*y.den
    have hc : 0 < (c:ℚ) := by
      have h1 := x.den_pos
      have h2 := y.den_pos
      unfold c;positivity
    have ha : (a:ℚ)=x*c := by
      have hx := (div_eq_iff (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
      unfold a c;push_cast;rw [hx];ring
    have hb : (b:ℚ)=y*c := by
      have hy := (div_eq_iff (show (y.den:ℚ) ≠ 0 by exact_mod_cast y.den_ne_zero)).mp y.num_div_den
      unfold b c;push_cast;rw [hy];ring
    have he : (a:ℚ)^4+(b:ℚ)^4=82*(c:ℚ)^4 := by rw [ha,hb,mul_pow,mul_pow,←add_mul,h]
    have hl := (fermat82 a b c).mp (by exact_mod_cast he)
    have hq : (|(a:ℚ)|=|(c:ℚ)| ∧ |(b:ℚ)|=3*|(c:ℚ)|) ∨
        (|(a:ℚ)|=3*|(c:ℚ)| ∧ |(b:ℚ)|=|(c:ℚ)|) := by exact_mod_cast hl
    rw [ha,hb,abs_mul,abs_mul,abs_of_pos hc] at hq
    simpa only [mul_left_inj' hc.ne',mul_eq_right₀ hc.ne'] using hq
  intro h
  have fourth (n : ℚ) : |n|^4=n^4 := by
    rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
  rw [←fourth x,←fourth y]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> norm_num
end F82
