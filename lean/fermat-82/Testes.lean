import Fermat82

/-! Tests of the public statements in a separate module. -/

example : (0:ℤ)^4 + 0^4 = 82 * 0^4 := (F82.fermat82 _ _ _).mpr (by decide)

example : (-21:ℤ)^4 + 7^4 = 82 * (-7)^4 :=
  (F82.fermat82 _ _ _).mpr (by decide)

example : ((1:ℤ)^4 + 3^4 = 82*1^4 ∧ F82.Primitive 1 3 1) :=
  (F82.primitive_positive (by decide) (by decide) (by decide)).mpr (Or.inl rfl)

example : ((3:ℤ)^4 + 1^4 = 82*1^4 ∧ F82.Primitive 3 1 1) :=
  (F82.primitive_positive (by decide) (by decide) (by decide)).mpr (Or.inr rfl)

example : ¬ ((6:ℤ)^4 + 2^4 = 82*2^4 ∧ F82.Primitive 6 2 2) := by
  rw [F82.primitive_positive (by decide) (by decide) (by decide)]
  decide

example {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x^4 + y^4 = 82*z^4) (hp : Nat.gcd (Int.gcd x y) z.natAbs = 1) :
    z = 1 := by
  have ht := (F82.primitive_positive hx hy hz).mp ⟨h,hp⟩
  simp only [Prod.mk.injEq] at ht
  omega

example {x y : ℚ} (h : x^4+y^4=82) : |x| * |y|=3 := by
  rcases (F82.rational82 _ _).mp h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] <;> norm_num

