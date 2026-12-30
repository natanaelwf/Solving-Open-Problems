import Flow21123.Pulls
import Flow21123.Readings

/-! # The index defect on a normalized factor of an actual brace -/
namespace Flow
noncomputable section
open Samples
variable {p N d : ℕ}
namespace Test
def reduceHom (p N d : ℕ) : R p (N+d) →+* R p N :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_add_right N d)) _

def reducePair (p N d : ℕ) : A p (N+d) →+ A p N where
  toFun x := (reduceHom p N d x.1,reduceHom p N d x.2)
  map_zero' := by simp
  map_add' := by intros; simp

lemma reduce_zero (hp : p.Prime) (x : R p (N+d)) :
    reduceHom p N d x = 0 ↔ p^d • x = 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast,nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
      ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [Nat.add_comm N d,pow_add]
  exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos d)).symm

lemma reduce_kernel (hp : p.Prime) (x : A p (N+d)) :
    reducePair p N d x = 0 ↔ p^d • x = 0 := by
  change (reduceHom p N d x.1,reduceHom p N d x.2) = (0,0) ↔
    (p^d • x.1,p^d • x.2) = (0,0)
  simp only [Prod.mk.injEq,reduce_zero hp]

lemma reduce_onto (p N d : ℕ) : Function.Surjective (reducePair p N d) := by
  rintro ⟨x,y⟩
  have h : Function.Surjective (reduceHom p N d) :=
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_add_right N d))
  obtain ⟨a,rfl⟩ := h x
  obtain ⟨b,rfl⟩ := h y
  exact ⟨(a,b),rfl⟩

lemma reduce_prod (p N d h : ℕ) (b : Bool) (x y : A p (N+d)) :
    reducePair p N d ((prod p (N+d) h b).L x y) =
      (prod p N h b).L (reducePair p N d x) (reducePair p N d y) := by
  rw [L,L]
  cases b <;> simp [act,reducePair]

end Test

/-- At d = 2k or 4k with k = 2 the index defect is realized even when the
input pre-Lie product itself comes from a brace by summand pullbacks. -/
theorem normalized_index (hp : p.Prime) (h11 : 11 ≤ p) (hd : d = 4 ∨ d = 8) :
    let N := p+1+d
    let m := (p-1)/4
    let P := Test.prod p (p+1) 1 false
    let f := Test.reducePair p (p+1) d
    ∃ (op : Test.A p N → Test.A p N → Test.A p N) (B : IsBrace op)
      (_ : BraceSetup B p m (2*N)),
      Nat.card (Test.A p N) = p^(2*N) ∧ (∀ a : Test.A p N, p^(2*(p-1)) • a = 0) ∧
      Function.Surjective f ∧ (∀ x, f x = 0 ↔ p^d • x = 0) ∧
      (∀ ξ, Root p (2*N) ξ → ∀ a b,
        (∃ w : Idx p → Test.A p N, ∀ i, p^2 • w i = B.star (points p (p^2) ξ i • a) b) ∧
        ∀ w : Idx p → Test.A p N, (∀ i, p^2 • w i = B.star (points p (p^2) ξ i • a) b) →
          f (norm p (2*N) • weight (Test.A p N) p ξ w) = P.L (f a) (f b)) ∧
      Property3 P p ∧
      (∃ W V, Flexible P p m (Test.idx p) (Test.idx p) W V ∧ Function.Bijective W) ∧
      ∀ r W V Ω, Flexible P p m r (Test.idx p) W V → Function.RightInverse Ω W →
        law Ω V (law Ω V (1,0) (1,0)) (0,1) ≠ law Ω V (1,0) (law Ω V (1,0) (0,1)) := by
  intro N m P f
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hm : 2 ≤ m := by unfold m; omega
  obtain ⟨h1,h2,h3⟩ := quarter (by omega) hp
  have ha : Nat.card (Test.A p N) = p^(2*N) := by
    simp [Test.A,Test.R,Nat.card_eq_fintype_card,ZMod.card,two_mul,pow_add]
  have he (a : Test.A p N) : p^(2*(p-1)) • a = 0 := by
    obtain ⟨q,hq⟩ := pow_dvd_pow p (by unfold N; omega : N ≤ 2*(p-1))
    rw [hq,mul_comm,mul_smul,Test.exponent,smul_zero]
  let D : Setup (Test.prod p N 1 false) p m (2*N) :=
    ⟨⟨⟨hp,h1,h2,exponent ha hp.pos⟩,Test.bounds le_rfl hm⟩,.inl h3⟩
  refine ⟨D.op,D.brace,D.braceSetup,ha,he,Test.reduce_onto _ _ _,Test.reduce_kernel hp,?_,
    Test.bounds le_rfl hm,Test.index_exists hp (by omega) hm h2,
    fun _ _ _ _ hf hi => (Test.index_defect hp (by omega) hm hf hi).2⟩
  intro ξ hξ a b
  refine ⟨D.braceSetup.summand_roots h3 2 ξ a b,fun w hw => ?_⟩
  have H := D.braceSetup.pulled_average hξ he d (by omega) a b w hw
  dsimp only at H
  rw [D.braceSetup.factor_apply,one_smul,D.recover] at H
  rw [← Test.reduce_prod,← sub_eq_zero,← map_sub]
  apply (Test.reduce_kernel hp _).mpr
  have h0 := sub_eq_zero.mpr H.symm
  rw [← map_sub] at h0
  exact (QuotientAddGroup.eq_zero_iff _).mp h0

end
end Flow
