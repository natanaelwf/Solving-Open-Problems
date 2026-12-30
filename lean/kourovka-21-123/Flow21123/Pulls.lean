import Flow21123.Factors

/-! # Pulling back the individual summands of the weighted average -/
namespace Flow.BraceSetup
noncomputable section
open Samples
variable {A : Type*} [AddCommGroup A] {p m n k ξ : ℕ}
    {op : A → A → A} {B : IsBrace op} (E : BraceSetup B p m n)
    (hr : 3*m ≤ p+1)
include E hr

/-- The orbit inverse carries multiples of any integer u ≥ 0 to multiples of u. -/
theorem omega_multiple (u : ℕ) (a : A) : ∃ c, E.setup.Ω (u • a) = u • c := by
  let D : Setup (E.product.scaled u) p m n :=
    ⟨⟨E.toBase,scaled_bounds E.product_bounds u⟩,.inl hr⟩
  let f : A →+ A := nsmulAddMonoidHom u
  have hf (x y : A) : f ((E.product.scaled u).L x y) = E.product.L (f x) (f y) :=
    (map_nsmul (E.product.L (u • x)) u y).symm
  exact ⟨D.Ω a,(D.natural_Ω E.setup hf a).symm⟩

/-- The additional torsion condition used for the quotient construction. -/
theorem star_torsion (i j : ℕ) (hij : i ≤ j) (a b : A) (hb : p^j • b = 0) :
    p^(j-i) • B.star (p^i • a) b = 0 := by
  have eq (x y : A) : B.star x y = E.setup.brace.star x y := by
    rw [IsBrace.star_apply,IsBrace.star_apply,E.recover]
  obtain ⟨c,hc⟩ := E.omega_multiple hr (p^i) a
  rw [← map_nsmul,eq,E.setup.star_eq,hc,E.setup.V_zero,map_nsmul E.product.L,LinearMap.smul_apply,
    ← map_nsmul,← mul_smul,← pow_add,Nat.add_sub_of_le hij,hb,map_zero]

/-- Every summand admits a pullback before the sum is formed. -/
theorem star_multiple (i : ℕ) (a b : A) : ∃ w, p^i • w = B.star (p^i • a) b := by
  let K := multiples A p i
  let f := QuotientAddGroup.mk' K
  let D := E.setup.quotient hr (multiples_ideal E.product p i)
    (standard_bounds E.pos E.product_bounds i).1
  have eq (x y : A) : f (op x y) = D.op (f x) (f y) := by
    rw [← congrFun (congrFun E.recover x) y]
    exact E.setup.map_op D (fun _ _ => rfl) x y
  have hz : f (p^i • a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  change B.star (p^i • a) b ∈ K
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change f (B.star (p^i • a) b) = 0
  rw [IsBrace.star_apply,map_sub,map_sub,eq,hz,D.brace.idL,sub_zero,sub_self]

theorem summand_roots (k ξ : ℕ) (a b : A) :
    ∃ w : Idx p → A, ∀ i, p^k • w i = B.star (points p (p^k) ξ i • a) b := by
  refine Classical.axiomOfChoice (r := fun i y => p^k • y = B.star (points p (p^k) ξ i • a) b) ?_
  intro i
  change ∃ w, p^k • w = B.star ((p^k * ξ^i.val) • a) b
  rw [mul_smul]
  exact E.star_multiple hr k _ b

omit hr in
/-- Every family of roots gives the same product modulo A[p^d], d ≥ k. -/
theorem pulled_average (hx : Root p n ξ) (hk : ∀ x : A, p^(k*(p-1)) • x = 0)
    (d : ℕ) (hd : k ≤ d) (a b : A) (w : Idx p → A)
    (hw : ∀ i, p^k • w i = B.star (points p (p^k) ξ i • a) b) :
    let f := factorMap A p d
    (E.factor d 1).L (f a) (f b) = f (norm p n • weight A p ξ w) := by
  apply (E.factor_average hx hk d hd a b).2.2
  rw [smul_comm,← map_nsmul,show p^k • w = _ from funext hw]
  rfl

end
end Flow.BraceSetup
