import Flow21123.FactorRigidity
import Mathlib.FieldTheory.Finite.Basic

/-! # Existence of the weights and the sum without the scalar prefactor -/
namespace Flow
noncomputable section
open Samples
variable {A : Type*} [AddCommGroup A] {p m n ξ k : ℕ}

theorem Samples.root_exists (hp : p.Prime) (hn : 1 ≤ n) : ∃ ξ, Root p n ξ := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨_,teich hp hn (ZMod.val_coe_unit_coprime x) ?_⟩
  rw [ZMod.natCast_zmod_val,orderOf_units,hx,Nat.card_eq_fintype_card,ZMod.card_units]

theorem Samples.undo_norm (hp : p.Prime) (he : ∀ x : A, p^n • x = 0) (x : A) :
    (p-1) • (norm p n • x) = x := by
  letI := AddCommGroup.zmodModule he
  have hn : (norm p n : ZMod (p^n)) * ((↑(p-1 : ℕ)) : ZMod (p^n)) = 1 := by
    rw [norm,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
    push_cast
    rw [neg_mul,geom_sum_mul,pow_succ,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
    ring
  rw [smul_comm,← Int.cast_smul_eq_zsmul (ZMod (p^n)),
      ← Nat.cast_smul_eq_nsmul (ZMod (p^n)) (p-1),← mul_smul,hn,one_smul]

/-- The product obtained by summing individual pullbacks without the
scalar prefactor is (p-1) times the recovered product on the factor. -/
theorem BraceSetup.raw_pulls {op : A → A → A} {B : IsBrace op} (E : BraceSetup B p m n)
    (hx : Root p n ξ) (hk : ∀ x : A, p^(k*(p-1)) • x = 0)
    (d : ℕ) (hd : k ≤ d) (a b : A) (w : Idx p → A)
    (hw : ∀ i, p^k • w i = B.star (points p (p^k) ξ i • a) b) :
    let f := factorMap A p d
    (E.factor d (p-1)).L (f a) (f b) = f (weight A p ξ w) := by
  have h := E.pulled_average hx hk d hd a b w hw
  dsimp only at h
  rw [E.factor_apply,one_smul] at h
  dsimp only
  rw [E.factor_apply,map_nsmul,h,← map_nsmul,undo_norm E.prime E.exponent]

end
end Flow
