/-
Dujella's Problem 3.10. The curve convention is equation (1) of
A. Dujella and G. Soydan, Proc. Japan Acad. Ser. A 98 (2022), 1–6.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace Dujella310

open WeierstrassCurve

/-- The six pair conditions are imposed on four distinct nonzero rationals. -/
@[expose] def DiophantineQuadruple (a b c d : ℚ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (a * d + 1) ∧
  IsSquare (b * c + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1)

/-- The model with cubic x(x+A)(x+B). -/
@[expose] def splitCurve (A B : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, A + B, 0, A * B, 0⟩

/-- Weierstrass model induced by the quadruple, in the order a,b,c,d. -/
@[expose] def induced (a b c d : ℚ) : WeierstrassCurve ℚ :=
  splitCurve ((b - a) * (d - c)) ((c - a) * (d - b))

theorem induced_equation (a b c d x y : ℚ) :
    (induced a b c d).toAffine.Equation x y ↔
    y ^ 2 = x * (x + (b - a) * (d - c)) * (x + (c - a) * (d - b)) := by
  rw [Affine.equation_iff]
  simp only [induced, splitCurve, zero_mul, add_zero]
  ring_nf

theorem split_discriminant (A B : ℚ) :
    (splitCurve A B).Δ = 16 * A ^ 2 * B ^ 2 * (A - B) ^ 2 := by
  simp only [Δ, b₂, b₄, b₆, b₈, splitCurve]
  ring

theorem induced_elliptic {a b c d : ℚ} (h : DiophantineQuadruple a b c d) :
    (induced a b c d).IsElliptic := by
  obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ := h
  rw [isElliptic_iff, isUnit_iff_ne_zero, induced, split_discriminant,
    show (b - a) * (d - c) - (c - a) * (d - b) = (b - c) * (d - a) by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.symm))))
    (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbd.symm))))
    (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr had.symm)))

/- The parameters in the two-parameter family of Dujella and Soydan, §2.2,
are t = 169/646 and v = 34/19. For the proof only the resulting numbers matter. -/
@[expose] def a : ℚ := 795 / 1292
@[expose] def b : ℚ := 353133835 / 36900812
@[expose] def c : ℚ := 142384964 / 9225203
@[expose] def d : ℚ := 1822641387 / 36900812

theorem increasing : 0 < a ∧ a < b ∧ b < c ∧ c < d := by
  norm_num [a, b, c, d]

theorem witness : DiophantineQuadruple a b c d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨573077 / 218348, ?_⟩, ⟨176858 / 54587, ?_⟩, ⟨1223387 / 218348, ?_⟩,
    ⟨112495962 / 9225203, ?_⟩, ⟨803117683 / 36900812, ?_⟩,
    ⟨254880926 / 9225203, ?_⟩⟩ <;>
    norm_num [a, b, c, d]

/-- The two integral coefficients after multiplying the abscissa by 9225203². -/
@[expose] def A : ℚ := 25878727011813940
@[expose] def B : ℚ := 50223530526801142
@[expose] def scale : ℚ := 1 / 9225203

theorem induced_eq :
    induced a b c d = splitCurve (scale ^ 2 * A) (scale ^ 2 * B) := by
  unfold induced
  norm_num [a, b, c, d, scale, A, B]

end Dujella310
