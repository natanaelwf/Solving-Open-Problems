module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# An explicit witness for Dujella's Problem 3.10

This proof uses the rational point group in Mathlib. It proves ℤ-linear
independence by descent, using thirteen valuation parities and an explicit
left inverse over ZMod 2. All numerical data are included below.

The model follows equation (1) of A. Dujella and G. Soydan, On elliptic
curves induced by rational Diophantine quadruples, Proc. Japan Acad. Ser. A
98 (2022), 1–6. The witness comes from the two-parameter family in §2.2.
The proof uses neither the Mordell-Weil theorem nor an analytic rank formula.
-/

public section
namespace Dujella310.Direct
open WeierstrassCurve Affine Polynomial
noncomputable section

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

/-! ## The quartic and cubic equations

The change of coordinates of Dujella and Soydan is invertible off the
two specified denominators. This also checks the choice of signs. -/
namespace Quartic

variable (a b c d : ℚ)

def U := (d - b) * (d - c)
def K := (d - a) * U b c d
def L (z : ℚ) := d * z + 1
def M (x : ℚ) := d * x - a * U b c d

def fx (z : ℚ) := (a * z + 1) * U b c d / L d z
def fy (z w : ℚ) := w * K a b c d / (L d z) ^ 2
def gz (x : ℚ) := (U b c d - x) / M a b c d x
def gw (x y : ℚ) := K a b c d * y / M a b c d x ^ 2

theorem K_ne (h : DiophantineQuadruple a b c d) : K a b c d ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, had, _, hbd, hcd, _⟩ := h
  exact mul_ne_zero (sub_ne_zero.mpr had.symm)
    (mul_ne_zero (sub_ne_zero.mpr hbd.symm) (sub_ne_zero.mpr hcd.symm))

theorem equation (h : DiophantineQuadruple a b c d) (z w : ℚ) (hl : L d z ≠ 0) :
    (induced a b c d).toAffine.Equation (fx a b c d z) (fy a b c d z w) ↔
    w ^ 2 = (a * z + 1) * (b * z + 1) * (c * z + 1) * (d * z + 1) := by
  have hb : fx a b c d z + (b - a) * (d - c) =
      (b * z + 1) * (d - a) * (d - c) / L d z := by
    unfold fx
    field_simp
    unfold L U
    ring
  have hc : fx a b c d z + (c - a) * (d - b) =
      (c * z + 1) * (d - a) * (d - b) / L d z := by
    unfold fx
    field_simp
    unfold L U
    ring
  rw [induced_equation, hb, hc]
  have hk := K_ne a b c d h
  have hprod : (fx a b c d z) * ((b * z + 1) * (d - a) * (d - c) / L d z) *
      ((c * z + 1) * (d - a) * (d - b) / L d z) =
      (a * z + 1) * (b * z + 1) * (c * z + 1) * (K a b c d) ^ 2 / (L d z) ^ 3 := by
    unfold fx K U
    ring
  rw [hprod]
  change (w * K a b c d / L d z ^ 2) ^ 2 = _ ↔ w ^ 2 = _ * L d z
  field_simp

theorem inverse_left (h : DiophantineQuadruple a b c d) (z w : ℚ) (hl : L d z ≠ 0) :
    let x := fx a b c d z
    let y := fy a b c d z w
    M a b c d x ≠ 0 ∧ gz a b c d x = z ∧ gw a b c d x y = w := by
  have hk := K_ne a b c d h
  have hm : M a b c d (fx a b c d z) = K a b c d / L d z := by
    unfold M fx
    field_simp
    unfold K L
    ring
  dsimp only [gz, gw]
  rw [hm]
  refine ⟨div_ne_zero hk hl, ?_, ?_⟩
  · unfold fx
    field_simp
    unfold K L
    ring
  · unfold fy
    field_simp

theorem inverse_right (h : DiophantineQuadruple a b c d) (x y : ℚ) (hm : M a b c d x ≠ 0) :
    let z := gz a b c d x
    let w := gw a b c d x y
    L d z ≠ 0 ∧ fx a b c d z = x ∧ fy a b c d z w = y := by
  have hk := K_ne a b c d h
  have hl : L d (gz a b c d x) = K a b c d / M a b c d x := by
    unfold L gz
    field_simp
    unfold K M
    ring
  dsimp only [fx, fy]
  rw [hl]
  refine ⟨div_ne_zero hk hm, ?_, ?_⟩
  · unfold gz
    field_simp
    unfold K M
    ring
  · unfold gw
    field_simp

/-- The two affine models on their respective domains of definition. -/
def changeOfCoordinates (h : DiophantineQuadruple a b c d) :
    {q : ℚ × ℚ // L d q.1 ≠ 0 ∧ q.2 ^ 2 =
      (a * q.1 + 1) * (b * q.1 + 1) * (c * q.1 + 1) * (d * q.1 + 1)} ≃
    {p : ℚ × ℚ // M a b c d p.1 ≠ 0 ∧ (induced a b c d).toAffine.Equation p.1 p.2} where
  toFun q := ⟨(fx a b c d q.val.1, fy a b c d q.val.1 q.val.2),
    (inverse_left a b c d h q.val.1 q.val.2 q.property.1).1,
    (equation a b c d h _ _ q.property.1).mpr q.property.2⟩
  invFun p :=
    have hi := inverse_right a b c d h p.val.1 p.val.2 p.property.1
    ⟨(gz a b c d p.val.1, gw a b c d p.val.1 p.val.2), hi.1,
      (equation a b c d h _ (gw a b c d p.val.1 p.val.2) hi.1).mp (by
        rw [hi.2.1, hi.2.2]
        exact p.property.2)⟩
  left_inv q :=
    have hi := inverse_left a b c d h q.val.1 q.val.2 q.property.1
    Subtype.ext (Prod.ext hi.2.1 hi.2.2)
  right_inv p :=
    have hi := inverse_right a b c d h p.val.1 p.val.2 p.property.1
    Subtype.ext (Prod.ext hi.2.1 hi.2.2)

end Quartic

/-! ## Characters of the elliptic curve group -/

/-- Derivative of X(X+u)(X+v) at a root e. -/
def derivAt (u v e : ℚ) : ℚ := 3 * e ^ 2 + 2 * (u + v) * e + u * v

/-- At a root use the nonzero derivative in place of the zero factor. -/
def adjusted (k r : ℚ) := if r = 0 then k else r

/-- The adjusted product for a chord or tangent is a nonzero square.
If the line passes through (e,0), differentiate the cubic identity at e. -/
private lemma adjusted_square {x y z k l : ℚ}
    (hk : k ≠ 0) (h : x * y * z = l ^ 2)
    (hd : l = 0 → x * y + x * z + y * z = k) :
    ∃ s : ℚ, s ≠ 0 ∧ adjusted k x * adjusted k y * adjusted k z = s ^ 2 := by
  by_cases hl : l = 0
  · have h' := hd hl
    rw [hl, zero_pow (by decide : 2 ≠ 0), mul_eq_zero, mul_eq_zero] at h
    refine ⟨k, hk, ?_⟩
    rcases h with (rfl | rfl) | rfl
    · simp only [zero_mul, zero_add] at h'
      have hn := mul_ne_zero_iff.mp (h'.symm ▸ hk : y * z ≠ 0)
      simp only [adjusted, ite_true, ite_eq_right hn.1, ite_eq_right hn.2, mul_assoc, h', sq]
    · simp only [zero_mul, mul_zero, zero_add, add_zero] at h'
      have hn := mul_ne_zero_iff.mp (h'.symm ▸ hk : x * z ≠ 0)
      simp only [adjusted, ite_true, ite_eq_right hn.1, ite_eq_right hn.2]
      rw [mul_comm x, mul_assoc, h', sq]
    · simp only [mul_zero, add_zero] at h'
      have hn := mul_ne_zero_iff.mp (h'.symm ▸ hk : x * y ≠ 0)
      simp only [adjusted, ite_true, ite_eq_right hn.1, ite_eq_right hn.2, h', sq]
  · have hne : x * y * z ≠ 0 := h.symm ▸ pow_ne_zero 2 hl
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at hne
    exact ⟨l, hl, by simpa [adjusted, hne.1.1, hne.1.2, hne.2]⟩

variable {u v e : ℚ}

/-- Evaluate the chord identity at a root of the split cubic. The second
identity is its derivative when the line also vanishes there. -/
private lemma chord (he : e * (e + u) * (e + v) = 0)
    {x y X' Y' : ℚ} (h₁ : (splitCurve u v).toAffine.Equation x y)
    (h₂ : (splitCurve u v).toAffine.Equation X' Y')
    (hne : ¬(x = X' ∧ y = (splitCurve u v).toAffine.negY X' Y')) :
    let m := (splitCurve u v).toAffine.slope x X' y Y'
    let z := (splitCurve u v).toAffine.addX x X' m
    (x - e) * (X' - e) * (z - e) = (y + m * (e - x)) ^ 2 ∧
    (y + m * (e - x) = 0 →
      (x - e) * (X' - e) + (x - e) * (z - e) + (X' - e) * (z - e) = derivAt u v e) := by
  let m := (splitCurve u v).toAffine.slope x X' y Y'
  let z := (splitCurve u v).toAffine.addX x X' m
  have h := addPolynomial_slope h₁ h₂ hne
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at h
  change Cubic.mk _ _ _ _ =
    Cubic.mk 1 (-(x + X' + z)) (x * X' + x * z + X' * z) (-(x * X' * z)) at h
  obtain ⟨_, hb, hc, hd⟩ := Cubic.mk.inj h
  simp only [splitCurve, zero_mul, sub_zero, add_zero, zero_sub] at hb hc hd
  constructor
  · linear_combination (norm := ring1!) hd + e * hc + e ^ 2 * hb - he
  · intro hl
    unfold derivAt
    linear_combination (norm := ring1!) -hc - 2 * e * hb - 2 * m * hl

private lemma adj_ne {k : ℚ} (hk : k ≠ 0) (r : ℚ) : adjusted k r ≠ 0 := by
  unfold adjusted
  split <;> assumption

private lemma parity {p : ℕ} [Fact p.Prime] {r s t l : ℚ}
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (h : r * s * t = l ^ 2) :
    (padicValRat p t : ZMod 2) = (padicValRat p r : ZMod 2) + (padicValRat p s : ZMod 2) := by
  have hv := congrArg (fun q => (padicValRat p q : ZMod 2)) h
  simp only [padicValRat.mul (mul_ne_zero hr hs) ht, padicValRat.mul hr hs,
    padicValRat.pow, Int.cast_add, Int.cast_mul, Nat.cast_ofNat, Int.cast_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_mul] at hv
  simpa only [ZMod.neg_eq_self_mod_two] using neg_eq_of_add_eq_zero_left hv

/-- The valuation character of the split cubic at a simple root. -/
def character (p : ℕ) [Fact p.Prime] (he : e * (e + u) * (e + v) = 0)
    (hk : derivAt u v e ≠ 0) : (splitCurve u v).toAffine.Point →+ ZMod 2 :=
  AddMonoidHom.mk' (fun P => match P with
    | .zero => 0
    | .some x _ _ => (padicValRat p (adjusted (derivAt u v e) (x - e)) : ZMod 2)) (by
      rintro (_ | ⟨x, y, h₁⟩) (_ | ⟨X', Y', h₂⟩)
      any_goals solve | simp only [← Point.zero_def, zero_add, add_zero]
      by_cases hxy : x = X' ∧ y = (splitCurve u v).toAffine.negY X' Y'
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [hxy.1]
        exact (CharTwo.add_self_eq_zero _).symm
      · rw [Point.add_some hxy]
        obtain ⟨h, hd⟩ := chord he h₁.left h₂.left hxy
        obtain ⟨s, _, hs⟩ := adjusted_square hk h hd
        exact parity (p := p) (adj_ne hk _) (adj_ne hk _) (adj_ne hk _) hs)

/-- If a relation vanishes modulo two and the only possible 2-torsion
in the span is zero, divide its coefficients by two and repeat. -/
private theorem indep_two {G : Type} [AddCommGroup G]
    (P : Fin 11 → G) (φ : Fin 13 → G →+ ZMod 2)
    (hv : ∀ (k : Fin 13) (j : Fin 11), φ k (P j) = if k.val = j.val then 1 else 0)
    (ht : ∀ R : G, R + R = 0 → φ 11 R = 0 → φ 12 R = 0 → R = 0) :
    LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  suffices ∀ (n : ℕ) (g : Fin 11 → ℤ), (g i).natAbs = n → ∑ j, g j • P j = 0 → g i = 0 from
    this _ f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hgi hg
    by_cases hi : g i = 0
    · exact hi
    have heven (j : Fin 11) : 2 ∣ g j := by
      have aux := congrArg (φ (Fin.castAdd 2 j)) hg
      rw [map_sum, map_zero] at aux
      simp only [map_zsmul, zsmul_eq_mul, hv, Fin.val_castAdd, Fin.val_inj,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at aux
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (g j) 2).mp aux
    let b (j : Fin 11) := g j / 2
    have hb (j : Fin 11) : 2 * b j = g j := Int.mul_ediv_cancel' (heven j)
    have h0 : ∑ j, b j • P j = 0 := by
      apply ht
      · rw [← two_zsmul, Finset.smul_sum]
        simpa only [← mul_smul, hb] using hg
      · have hn (j : Fin 11) : (11 : Fin 13).val ≠ j.val := by change 11 ≠ _; omega
        simp only [map_sum, map_zsmul, hv, ite_eq_right (hn _), smul_zero, Finset.sum_const_zero]
      · have hn (j : Fin 11) : (12 : Fin 13).val ≠ j.val := by change 12 ≠ _; omega
        simp only [map_sum, map_zsmul, hv, ite_eq_right (hn _), smul_zero, Finset.sum_const_zero]
    have hl : (b i).natAbs < n := by
      have h' := congrArg Int.natAbs (hb i)
      rw [Int.natAbs_mul, hgi] at h'
      change 2 * _ = _ at h'
      omega
    have hr := ih _ hl b rfl h0
    rw [← hb i, hr, mul_zero]

/-- In the table all relevant valuations are zero or one. -/
private theorem val_bit (p : ℕ) (z : ℚ) (hd : z.den % p ≠ 0)
    (hn : z.num.natAbs % (p ^ 2) ≠ 0) :
    (padicValRat p z : ZMod 2) = if z.num.natAbs % p = 0 then 1 else 0 := by
  simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at hd hn
  rw [padicValRat_def, padicValInt, Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hd))]
  split
  · next h =>
      have h1 : p ^ 1 ∣ z.num.natAbs := by simpa using Nat.dvd_of_mod_eq_zero h
      rw [multiplicity_eq_of_dvd_of_not_dvd h1 hn]
      norm_num
  · next h =>
      rw [Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr (mt Nat.mod_eq_zero_of_dvd h)))]
      norm_num

/-!
## Arithmetic data on the induced model itself

We write the eleven points as (X/D²,Y/D³) where D = 9225203.
Before this division the cubic is X(X+25878727011813940)(X+50223530526801142).
-/

@[expose] def D : ℚ := 9225203
@[expose] def α : ℚ := 25878727011813940 / D ^ 2
@[expose] def β : ℚ := 50223530526801142 / D ^ 2

abbrev W := splitCurve α β
abbrev G := W.toAffine.Point

@[expose] def coords : Fin 11 → ℚ × ℚ :=
  ![(-135295350727729432439498366584 / 3168175723969,
     13107479364556785892398633918282953731429368 / 5639153193594209953),
    (-54607983218107952275252 / 1229881,
     2984650070917653724247102746846320 / 1363938029),
    (295874126706095201 / 100,
     2130176072236812939547691901 / 1000),
    (48210646461868512820 / 841,
     552386267423743145360142895720 / 24389),
    (52867491958896275530 / 1089,
     678885561576033915536384919760 / 35937),
    (135847234701729927585 / 10816,
     6192955967884122535626105658575 / 1124864),
    (2335013026952438797184 / 5041,
     122065343054872102673476514146464 / 357911),
    (14365949155676116006932 / 3066001,
     15054584639009421822835561563456936 / 5368567751),
    (71006046948480172160896 / 2582449,
     44321021284422969106535279452811552 / 4149995543),
    (461860528106676067427993 / 23697424,
     905717258164446289416552264451807923 / 115359060032),
    (1766933196763440107635750 / 185761,
     2358108167994867606526863819758636900 / 80062991)]

@[expose] def px (j : Fin 11) : ℚ := (coords j).1 / D ^ 2
@[expose] def py (j : Fin 11) : ℚ := (coords j).2 / D ^ 3

/-- The first eight characters use x and the last five use x+α. -/
@[expose] def primes : Fin 13 → ℕ :=
  ![59, 191, 313, 919, 3299, 409, 457, 3637, 31, 349, 373, 1733, 3433]

def root (i : Fin 13) : ℚ := if i.val < 8 then 0 else -α

/-- Row supports of the inverse over ZMod 2. Columns of the original matrix
are the eleven affine points followed by (0,0) and (−α,0). -/
@[expose] def rows : Fin 13 → List (Fin 13) :=
  ![[3, 4, 6, 7, 8, 11],
    [0, 2, 6, 7, 10, 12],
    [1, 3, 4, 6, 8, 9, 10, 11, 12],
    [1, 3, 4, 5, 8, 10, 11],
    [1, 4],
    [0, 2, 5, 6, 9, 10, 11, 12],
    [0, 1, 4, 6, 12],
    [8, 10, 11, 12],
    [2, 3, 5, 7, 8, 9, 10, 11],
    [2, 4, 5, 6, 8, 9, 10, 11],
    [0, 2, 3, 4, 5, 6, 11, 12],
    [0, 1, 2, 3, 4, 5, 6, 8, 11, 12],
    [0, 1, 2, 5, 9, 12]]

def param (i : Fin 13) (x : ℚ) : ℚ := adjusted (derivAt α β (root i)) (x - root i)

def bit (i : Fin 13) (x : ℚ) : ZMod 2 :=
  if (param i x).num.natAbs % primes i = 0 then 1 else 0

def result (k : Fin 13) (x : ℚ) : ZMod 2 := ((rows k).map (fun i => bit i x)).sum

/-- These two finite tests justify using ordinary divisibility for each bit. -/
@[expose] def Valid (x : ℚ) : Prop := ∀ i : Fin 13, (param i x).den % primes i ≠ 0 ∧
  (param i x).num.natAbs % (primes i) ^ 2 ≠ 0

instance (x : ℚ) : Decidable (Valid x) := by unfold Valid; infer_instance

theorem coordinates_on_curve : ∀ j, (py j) ^ 2 = px j * (px j + α) * (px j + β) := by
  decide +kernel

theorem valid_coordinates : ∀ j, Valid (px j) := by
  decide +kernel

theorem dual_table : ∀ (k : Fin 13) (j : Fin 11),
    result k (px j) = if k.val = j.val then 1 else 0 := by
  decide +kernel

theorem torsion_table : (Valid 0 ∧ result 11 0 ≠ 0) ∧ (Valid (-α) ∧ result 12 (-α) ≠ 0) ∧
    (Valid (-β) ∧ result 11 (-β) ≠ 0) := by
  decide +kernel

lemma isPrime (i : Fin 13) : (primes i).Prime := by
  fin_cases i <;> norm_num [primes]

lemma simpleRoot : ∀ i, root i * (root i + α) * (root i + β) = 0 ∧
    derivAt α β (root i) ≠ 0 := by decide +kernel

def chi (i : Fin 13) : G →+ ZMod 2 :=
  have : Fact (primes i).Prime := ⟨isPrime i⟩
  character (primes i) (simpleRoot i).1 (simpleRoot i).2

/-- The first eleven homomorphisms read off the coefficients modulo two.
The last two vanish on the eleven points and jointly detect nonzero 2-torsion. -/
def dual (k : Fin 13) : G →+ ZMod 2 :=
  AddMonoidHom.mk' (fun P => ((rows k).map (fun i => chi i P)).sum) (by
    intro P Q
    simp only [map_add, List.sum_map_add])

theorem dual_at (k : Fin 13) {x y : ℚ} (h : W.toAffine.Nonsingular x y)
    (hx : Valid x) : dual k (.some x y h) = result k x := by
  have hh (i : Fin 13) : chi i (.some x y h) = bit i x :=
    val_bit (primes i) (param i x) (hx i).1 (hx i).2
  change ((rows k).map (fun i => chi i (.some x y h))).sum = _
  simp only [hh, result]

theorem split_equation (u v x y : ℚ) :
    (splitCurve u v).toAffine.Equation x y ↔ y ^ 2 = x * (x + u) * (x + v) := by
  rw [Affine.equation_iff]
  simp only [splitCurve, zero_mul, add_zero]
  ring_nf

theorem nonsingular_curve : W.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [W, Δ, b₂, b₄, b₆, b₈, splitCurve, α, β, D]

theorem on_curve (j : Fin 11) : W.toAffine.Nonsingular (px j) (py j) := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero nonsingular_curve.isUnit.ne_zero).mp
  exact (split_equation _ _ _ _).mpr (coordinates_on_curve j)

@[expose] def points (j : Fin 11) : G := .some (px j) (py j) (on_curve j)

/-- Exhaust all possible points killed by two, including infinity. -/
lemma detect_torsion (P : G) (hp : P + P = 0) (h₁ : dual 11 P = 0) (h₂ : dual 12 P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  have hy : y = W.toAffine.negY x y := by
    by_contra hne
    rw [Point.add_self_of_Y_ne hne] at hp
    exact Point.some_ne_zero _ hp
  have hy0 : y = 0 := by
    simp [W, splitCurve, negY] at hy
    linarith
  have hx := (split_equation α β x y).mp h.left
  rw [hy0, zero_pow (by decide : 2 ≠ 0), eq_comm, mul_eq_zero, mul_eq_zero,
    add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg] at hx
  obtain ⟨⟨h0, e0⟩, ⟨ha, ea⟩, ⟨hb, eb⟩⟩ := torsion_table
  rcases hx with (rfl | rfl) | rfl
  · exact (e0 ((dual_at 11 h h0).symm.trans h₁)).elim
  · exact (ea ((dual_at 12 h ha).symm.trans h₂)).elim
  · exact (eb ((dual_at 11 h hb).symm.trans h₁)).elim

/-- Eleven independent rational points on the induced elliptic curve. -/
theorem independent : LinearIndependent ℤ points :=
  indep_two points dual (fun k j =>
    (dual_at k (on_curve j) (valid_coordinates j)).trans (dual_table k j)) detect_torsion

theorem rank_bound : 11 ≤ Module.rank ℤ G := by
  simpa only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat] using
    independent.cardinal_le_rank

/-! ## The quadruple and the conclusion -/

/- The parameters in the two-parameter family of Dujella and Soydan, §2.2,
are t = 169/646 and v = 34/19. For the proof only the resulting numbers matter. -/
@[expose] def a : ℚ := 795 / 1292
@[expose] def b : ℚ := 353133835 / 36900812
@[expose] def c : ℚ := 142384964 / 9225203
@[expose] def d : ℚ := 1822641387 / 36900812

/-- Specialized parameters of the Dujella and Soydan family. -/
theorem parameters :
    let t : ℚ := 169 / 646
    let v : ℚ := 34 / 19
    let u := (t ^ 2 + 3) / (2 * t)
    a = (v ^ 2 - 1) / (2 * v) ∧
    b = ((u - a) ^ 2 - 4) / (4 * a) ∧
    c = ((u + a) ^ 2 - 4) / (4 * a) ∧
    d = (u ^ 2 - 4) / a := by
  norm_num [a, b, c, d]

theorem increasing : 0 < a ∧ a < b ∧ b < c ∧ c < d := by
  norm_num [a, b, c, d]

theorem witness : DiophantineQuadruple a b c d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨573077 / 218348, ?_⟩, ⟨176858 / 54587, ?_⟩, ⟨1223387 / 218348, ?_⟩,
    ⟨112495962 / 9225203, ?_⟩, ⟨803117683 / 36900812, ?_⟩,
    ⟨254880926 / 9225203, ?_⟩⟩ <;>
    norm_num [a, b, c, d]

theorem induced_eq : induced a b c d = W := by
  unfold induced W
  norm_num [a, b, c, d, α, β, D]

theorem witness_rank : 11 ≤ Module.rank ℤ (induced a b c d).toAffine.Point := by
  rw [induced_eq]
  exact rank_bound

theorem witness_elliptic : (induced a b c d).IsElliptic := by
  rw [induced_eq]
  exact nonsingular_curve

/-- Dujella 3.10. Some rational Diophantine quadruple induces an elliptic
curve over ℚ whose Mordell-Weil group has rank strictly greater than ten. -/
theorem dujella_3_10 :
    ∃ a b c d : ℚ, DiophantineQuadruple a b c d ∧
      (induced a b c d).IsElliptic ∧
      10 < Module.rank ℤ (induced a b c d).toAffine.Point := by
  refine ⟨a, b, c, d, witness, witness_elliptic, ?_⟩
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show 10 < 11 by decide)) witness_rank

end
end Dujella310.Direct

#print axioms Dujella310.Direct.independent
#print axioms Dujella310.Direct.dujella_3_10
