import Flow21123.Structure
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotients

For `K = p^i A` and `K = A[p^i]` the quotient pre-Lie ring satisfies the length conditions, and its
group of flows is the quotient of the group of flows of `A`.
-/

namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {P : Product A} {p m n i : ℕ} {K : AddSubgroup A}

/-- The subgroup `p^i A`. -/
def multiples (A : Type*) [AddCommGroup A] (p i : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α:=A) (p^i)).range
/-- The subgroup `A[p^i]`. -/
def torsion (A : Type*) [AddCommGroup A] (p i : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α:=A) (p^i)).ker

/-- A two-sided ideal of a pre-Lie ring. -/
def Ideal (P : Product A) (K : AddSubgroup A) : Prop := ∀ a x, x ∈ K → P.L x a ∈ K ∧ P.L a x ∈ K

lemma multiples_ideal (P : Product A) (p i : ℕ) : Ideal P (multiples A p i) := by
  rintro a _ ⟨y,rfl⟩
  exact ⟨⟨P.L y a,by
    change p^i • P.L y a = P.L (p^i • y) a
    rw [map_nsmul,LinearMap.smul_apply]⟩,⟨P.L a y,(map_nsmul _ _ _).symm⟩⟩
lemma torsion_ideal (P : Product A) (p i : ℕ) : Ideal P (torsion A p i) := by
  intro a x hx
  change p^i • x = 0 at hx
  change p^i • P.L x a = 0 ∧ p^i • P.L a x = 0
  rw [← LinearMap.smul_apply,← map_nsmul,← map_nsmul,hx,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

/-- The quotient pre-Lie ring. -/
def Ideal.quotient (hK : Ideal P K) : Product (A ⧸ K) :=
  let μ : A ⧸ K → A ⧸ K → A ⧸ K := Quotient.map₂ (fun a b => P.L a b) (by
    intro a a' ha b b' hb
    rw [← Quotient.eq_iff_equiv] at ha hb ⊢
    have h1 : -a + a' ∈ K := QuotientAddGroup.eq.mp ha
    have h2 : -b + b' ∈ K := QuotientAddGroup.eq.mp hb
    refine QuotientAddGroup.eq.mpr ?_
    have := add_mem (hK b _ h1).1 (hK a' _ h2).2
    convert this using 1
    simp only [map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply]; abel)
  ofProduct μ
    (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact congrArg (QuotientAddGroup.mk' K) (LinearMap.congr_fun (map_add P.L a b) c))
    (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (QuotientAddGroup.mk' K) (map_add (P.L a) b c))
    (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (QuotientAddGroup.mk' K) (P.leftSymmetric a b c))
lemma Ideal.quotient_mk (hK : Ideal P K) (a b : A) :
    QuotientAddGroup.mk' K (P.L a b) = hK.quotient.L (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) := rfl

lemma word_map (hK : Ideal P K) (w : List A) (a : A) : QuotientAddGroup.mk' K (word P.L w a) =
    word hK.quotient.L (w.map (QuotientAddGroup.mk' K)) (QuotientAddGroup.mk' K a) := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons,word_cons,word_cons,Module.End.mul_apply,Module.End.mul_apply,
      hK.quotient_mk,ih]

/-- The quotient satisfies the bounds if words of length `m` send `{x : p x ∈ K}` into `K`. -/
lemma quotient_bounds (hm : 1 ≤ m) (h : Bounds p m P.L) (hK : Ideal P K)
    (ht : ∀ (w : List A) (x : A), w.length = m → p • x ∈ K → word P.L w x ∈ K) :
    Bounds p m hK.quotient.L := by
  have hf := QuotientAddGroup.mk'_surjective K
  have lift (w : List (A ⧸ K)) : ∃ v : List A, v.map (QuotientAddGroup.mk' K) = w :=
    ⟨w.map (Function.surjInv hf),by
      rw [List.map_map,(Function.rightInverse_surjInv hf).comp_eq_id,List.map_id]⟩
  rw [bounds_iff hm]
  constructor
  · intro w x hw
    obtain ⟨v,rfl⟩ := lift w
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,hb⟩ := h.range v a (by simpa using hw)
    exact ⟨QuotientAddGroup.mk' K b,by rw [← map_nsmul,hb,word_map]⟩
  · intro w x hw hx
    obtain ⟨v,rfl⟩ := lift w
    obtain ⟨a,rfl⟩ := hf x
    rw [← map_nsmul] at hx
    rw [← word_map]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (ht v a (by simpa using hw) ((QuotientAddGroup.eq_zero_iff _).mp hx))

/-- **The standard quotients satisfy the bounds.** -/
theorem standard_bounds (hm : 1 ≤ m) (h : Bounds p m P.L) (i : ℕ) :
    Bounds p m (multiples_ideal P p i).quotient.L ∧ Bounds p m (torsion_ideal P p i).quotient.L := by
  constructor
  · refine quotient_bounds hm h _ fun w x hw hx => ?_
    cases i with
    | zero => exact ⟨word P.L w x,by simp⟩
    | succ i =>
      obtain ⟨y,hy⟩ := hx
      change p^(i+1) • y = p • x at hy
      have hz : p • (x - p^i • y) = 0 := by rw [smul_sub,← mul_smul,← pow_succ',hy,sub_self]
      have he := ((bounds_iff hm).mp h).2 w _ hw hz
      rw [map_sub,map_nsmul,sub_eq_zero] at he
      obtain ⟨z,hz'⟩ : ∃ z, p • z = word P.L w y := by
        cases w with
        | nil => simp at hw; omega
        | cons a v =>
          obtain ⟨z,hz⟩ := h.range v y hw
          exact ⟨P.L a z,by rw [← map_nsmul,hz,word_cons,Module.End.mul_apply]⟩
      exact ⟨z,by change p^(i+1) • z = _; rw [pow_succ,mul_smul,hz',he]⟩
  · refine quotient_bounds hm h _ fun w x hw hx => ?_
    change p^i • (p • x) = 0 at hx
    rw [← mul_smul,← pow_succ] at hx
    obtain ⟨y,hy,he⟩ := h.torsion w (i+1) x hw (by omega) hx
    change p^i • word P.L w x = 0
    rwa [← he,← mul_smul,← pow_succ]

lemma Setup.quotient (D : Setup P p m n) (hr : 3*m ≤ p+1) (hK : Ideal P K) (h : Bounds p m hK.quotient.L) :
    Setup hK.quotient p m n where
  prime := D.prime
  pos := D.pos
  two := D.two
  exponent x := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective K x
    rw [← map_nsmul,D.exponent,map_zero]
  bounds := h
  room := .inl hr

/-- A homomorphism of braces preserves the solutions of the Yang–Baxter equation. -/
lemma IsBrace.map_solution {B : Type*} [AddCommGroup B] {op : A → A → A} {op' : B → B → B}
    (C : IsBrace op) (E : IsBrace op') (f : A →+ B)
    (hf : ∀ a b, f (op a b) = op' (f a) (f b)) (w : A × A) :
    Prod.map f f (C.braidMap w) = E.braidMap (Prod.map f f w) := by
  have hi (x : A) : f (C.inv x) = E.inv (f x) := by
    apply E.cancel (f x)
    rw [← hf,C.invR,map_zero,E.invR]
  have hl (x y : A) : f (IsBrace.lam op x y) = IsBrace.lam op' (f x) (f y) := by
    rw [IsBrace.lam,IsBrace.lam,map_sub,hf]
  rcases w with ⟨x,y⟩
  exact Prod.ext (hl x y) (show f (C.rightMap x y) = E.rightMap (f x) (f y) by
    rw [IsBrace.rightMap,IsBrace.rightMap,hl,hi,hl])

/-- **Descent.** If an ideal `K` satisfies the condition of `quotient_bounds`, the projection
`A → A/K` preserves `W`, `V`, `Ω`, the multiplication of the group of flows and the solution of the
Yang–Baxter equation. In particular `K` is an ideal of the brace. -/
theorem descent (D : Setup P p m n) (hr : 3*m ≤ p+1) (hK : Ideal P K) (h : Bounds p m hK.quotient.L) :
    let E := D.quotient hr hK h
    let f := QuotientAddGroup.mk' K
    (∀ x, f (D.W x) = E.W (f x)) ∧ (∀ x y, f (D.V x y) = E.V (f x) (f y)) ∧
    (∀ x, f (D.Ω x) = E.Ω (f x)) ∧ (∀ x y, f (D.op x y) = E.op (f x) (f y)) ∧
    ∀ w, Prod.map f f (D.brace.braidMap w) = E.brace.braidMap (Prod.map f f w) := by
  intro E f
  have hf : ∀ a b, f (P.L a b) = hK.quotient.L (f a) (f b) := fun _ _ => rfl
  exact ⟨fun x => (D.natural E hf x).1,fun x y => (D.natural E hf x).2 y,D.natural_Ω E hf,
    D.map_op E hf,D.brace.map_solution E.brace f (D.map_op E hf)⟩

end
end Flow
