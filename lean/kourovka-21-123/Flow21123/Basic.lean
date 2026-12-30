import Flow21123.GroupToLie
import Mathlib.GroupTheory.OrderOfElement

/-!
# Pre-Lie rings, left braces and the two length conditions

The same pair of conditions, `Bounds p m L`, is imposed on the left multiplications of a pre-Lie
ring and on the maps `x ↦ a ∘ x - a - x` of a left brace. For `m = ⌊(p-1)/4⌋` it is Property 3
of Smoktunowicz's paper for pre-Lie rings and Property 1 for braces.
-/

namespace Flow
noncomputable section
open Finset

variable {A : Type*} [AddCommGroup A]

/-- A left pre-Lie product, bundled by its left multiplications. -/
structure Product (A : Type*) [AddCommGroup A] where
  L : A →+ Module.End ℤ A
  lie : ∀ a b : A, L (L a b - L b a) = L a * L b - L b * L a

/-- The usual left pre-Lie identity on a binary operation. -/
def LeftSymmetric (μ : A → A → A) : Prop :=
  ∀ a b x, μ (μ a b) x - μ a (μ b x) = μ (μ b a) x - μ b (μ a x)

theorem Product.leftSymmetric (P : Product A) : LeftSymmetric fun a b => P.L a b := by
  intro a b x
  have h := LinearMap.congr_fun (P.lie a b) x
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply] at h
  dsimp
  linear_combination (norm:=abel) h

/-- Every biadditive operation satisfying the pre-Lie identity gives a `Product`. -/
def ofProduct (μ : A → A → A) (h₁ : ∀ a b x, μ (a+b) x = μ a x + μ b x)
    (h₂ : ∀ a b x, μ a (b+x) = μ a b + μ a x) (hs : LeftSymmetric μ) : Product A where
  L := AddMonoidHom.mk' (fun a => (AddMonoidHom.mk' (μ a) (h₂ a)).toIntLinearMap)
    (by intro a b; apply LinearMap.ext; exact fun x => h₁ a b x)
  lie := by
    intro a b
    rw [map_sub]
    apply LinearMap.ext
    intro x
    change μ (μ a b) x - μ (μ b a) x = μ a (μ b x) - μ b (μ a x)
    linear_combination (norm:=abel) hs a b x

lemma Product.ext' {P Q : Product A} (h : ∀ a b, P.L a b = Q.L a b) : P = Q := by
  cases P; cases Q
  congr
  ext a b; exact h a b

/-- `L a₁ (L a₂ (⋯ (L a_k x)))`. -/
def word (L : A → Module.End ℤ A) (w : List A) : Module.End ℤ A := (w.map L).prod
@[simp] lemma word_nil (L : A → Module.End ℤ A) : word L [] = 1 := rfl
@[simp] lemma word_cons (L : A → Module.End ℤ A) (a : A) (w : List A) :
    word L (a :: w) = L a * word L w := List.prod_cons

/-- `range`: every right-nested product of `m` elements lies in `pA`.
`torsion`: `m` left multiplications send `A[p^i]` into `p A[p^i]`, for all `i ≥ 1`. -/
structure Bounds (p m : ℕ) (L : A → Module.End ℤ A) : Prop where
  range : ∀ (w : List A) (x : A), w.length + 1 = m → ∃ y : A, p • y = word L w x
  torsion : ∀ (w : List A) (i : ℕ) (x : A), w.length = m → 1 ≤ i → p^i • x = 0 →
    ∃ y : A, p^i • y = 0 ∧ p • y = word L w x

/-- Property 3 in the source: `m` is the integer part of `(p-1)/4`. -/
def Property3 (P : Product A) (p : ℕ) : Prop := Bounds p ((p-1)/4) P.L

/-- Given the first condition, the second one only has to be checked on `A[p]`. -/
theorem bounds_iff {p m : ℕ} {L : A → Module.End ℤ A} (hm : 1 ≤ m) : Bounds p m L ↔
    (∀ (w : List A) (x : A), w.length + 1 = m → ∃ y, p • y = word L w x) ∧
    ∀ (w : List A) (x : A), w.length = m → p • x = 0 → word L w x = 0 := by
  constructor
  · intro h
    refine ⟨h.range,fun w x hw hx => ?_⟩
    obtain ⟨y,hy,he⟩ := h.torsion w 1 x hw le_rfl (by rwa [pow_one])
    rw [pow_one] at hy
    exact he.symm.trans hy
  · rintro ⟨hr,ht⟩
    refine ⟨hr,fun w i x hw hi hx => ?_⟩
    cases w with
    | nil => simp at hw; omega
    | cons a w =>
      obtain ⟨y,hy⟩ := hr w x hw
      refine ⟨L a y,?_,by rw [← map_nsmul,hy,word_cons,Module.End.mul_apply]⟩
      have he := ht (a::w) (p^(i-1) • x) hw (by
        rw [← mul_smul,← pow_succ',Nat.sub_add_cancel hi,hx])
      rw [map_nsmul,word_cons,Module.End.mul_apply,← hy,map_nsmul,← mul_smul,
        ← pow_succ,Nat.sub_add_cancel hi] at he
      exact he

lemma word_append (L : A → Module.End ℤ A) (u v : List A) : word L (u++v) = word L u * word L v := by
  simp [word]

/-- The conditions become weaker when `m` grows. -/
theorem Bounds.mono {p m k : ℕ} {L : A → Module.End ℤ A} (hm : 1 ≤ m) (h : Bounds p m L)
    (hk : m ≤ k) : Bounds p k L := by
  rw [bounds_iff (hm.trans hk)]
  rw [bounds_iff hm] at h
  constructor
  · intro w x hw
    have e : w = w.take (k-m) ++ w.drop (k-m) := (List.take_append_drop _ _).symm
    obtain ⟨y,hy⟩ := h.1 (w.drop (k-m)) x (by rw [List.length_drop]; omega)
    exact ⟨word L (w.take (k-m)) y,by
      rw [← map_nsmul,hy,← Module.End.mul_apply,← word_append,← e]⟩
  · intro w x hw hx
    have e : w = w.take (k-m) ++ w.drop (k-m) := (List.take_append_drop _ _).symm
    rw [e,word_append,Module.End.mul_apply,h.2 _ x (by rw [List.length_drop]; omega) hx,map_zero]

/-! ## Left braces -/

/-- `(A,+,op)` is a left brace. The neutral element of `op` is `0`. -/
structure IsBrace (op : A → A → A) : Prop where
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  idL : ∀ x, op 0 x = x
  idR : ∀ x, op x 0 = x
  inverse : ∀ x, ∃ y, op x y = 0 ∧ op y x = 0
  brace : ∀ x y z, op x (y + z) = op x y - x + op x z

/-- The operation attached to the two series and an inverse of the first one. -/
def law (Ω : A → A) (V : A → A → A) (a b : A) := a + b + V (Ω a) b

/-- `a * x = a ∘ x - a - x`, as an additive map in `x`. -/
def IsBrace.star {op : A → A → A} (B : IsBrace op) (a : A) : Module.End ℤ A :=
  (AddMonoidHom.mk' (fun x => op a x - a - x) (fun x y => by
    dsimp only; rw [B.brace]; abel)).toIntLinearMap
@[simp] lemma IsBrace.star_apply {op : A → A → A} (B : IsBrace op) (a x : A) :
    B.star a x = op a x - a - x := rfl
lemma IsBrace.op_eq {op : A → A → A} (B : IsBrace op) (a x : A) : op a x = a + x + B.star a x := by
  rw [B.star_apply]; abel

/-- The multiplicative group of a left brace, on a copy of its underlying set. -/
def Circ {op : A → A → A} (_ : IsBrace op) := A
instance {op : A → A → A} (B : IsBrace op) : Group (Circ B) where
  mul x y := op x y
  mul_assoc := B.assoc
  one := (0 : A)
  one_mul := B.idL
  mul_one := B.idR
  inv x := (B.inverse x).choose
  inv_mul_cancel x := (B.inverse x).choose_spec.2

theorem exponent {p n : ℕ} (h : Nat.card A = p^n) (hp : 0 < p) (x : A) : p^n • x = 0 := by
  have hfin : Finite A := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  letI := Fintype.ofFinite A
  rw [← h, Nat.card_eq_fintype_card, card_nsmul_eq_zero]

end
end Flow
