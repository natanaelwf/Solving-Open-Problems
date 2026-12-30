import Flow21123.RankDomain

/-! # Additive rank with an order constraint

When n+r+1 ≤ p and 2r+3 ≤ p, a right factor of p−r letters
kills the whole affine module. One can then take zero as the root.
The resulting sharp rank threshold includes every group with n ≤ r+2.
-/

namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {p n r : ℕ}

lemma size_capacity (hp : p.Prime) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (hd : 2*r+3 ≤ p)
    (hn : n+r+1 ≤ p) : Capacity A p (r+1) (n+1) := by
  by_cases h : 3*(r+1) ≤ p+1
  · exact .inl h
  refine .inr ⟨by omega,by omega,exponent hA hp.pos,fun L hb w hw => ?_,
    .inr (fun L hb w hw x => ?_)⟩
  · exact (bounds_and_kill hp hA hr (Bounds.nil (Nat.succ_pos r) (exponent hA hp.pos) hb)).2
      w (by omega)
  · have hnil := Bounds.nil (Nat.succ_pos r) (exponent hA hp.pos) hb
    conv_lhs => rw [← List.take_append_drop n w,word_append,Module.End.mul_apply]
    exact hnil.length hp hA _ _ (by rw [List.length_take]; omega)

/-- The equivalence on the specified additive group, its value on every product,
and preservation of homomorphisms. -/
def RealizesRank (A : Type*) [AddCommGroup A] (p r : ℕ) : Prop :=
  ∃ e : {P : Product A // LeftNil P.L} ≃ {op : A → A → A // IsBrace op},
    (∀ P, Bounds p (r+1) P.1.L ∧
      (∃ W V Ω, Flexible P.1 p (r+1) (val p) (val p) W V ∧ Function.Bijective W ∧
        Function.LeftInverse Ω W ∧ Function.RightInverse Ω W ∧ (e P).1 = law Ω V) ∧
      ∀ W V Ω, Flexible P.1 p (r+1) (val p) (val p) W V →
      Function.RightInverse Ω W → (e P).1 = law Ω V) ∧
    ∀ P Q (f : A →+ A), (∀ a b, f (P.1.L a b) = Q.1.L (f a) (f b)) ↔
      ∀ a b, f ((e P).1 a b) = (e Q).1 (f a) (f b)

theorem rank_size (hp : p.Prime) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (hd : 2*r+3 ≤ p)
    (hn : 3*r+1 ≤ p ∨ n+r+1 ≤ p) : RealizesRank A p r := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  let N : Base A p (r+1) (n+1) :=
    ⟨hp,Nat.succ_pos r,by omega,fun x => by rw [pow_succ',mul_smul,exponent hA hp.pos,smul_zero]⟩
  have cap := hn.elim (rank_capacity hp hA hr) (size_capacity hp hA hr hd)
  let D (R : {P : Product A // LeftNil P.L}) : Setup R.1 p (r+1) (n+1) :=
    ⟨⟨N,bounds_of_nil hp hA hr R.2⟩,cap⟩
  let e : {P : Product A // LeftNil P.L} ≃ {op : A → A → A // IsBrace op} :=
    (Equiv.subtypeEquivRight fun P => ⟨bounds_of_nil hp hA hr,Bounds.nil (Nat.succ_pos r) N.exponent⟩).trans
      ((correspondenceOf N cap).trans (Equiv.subtypeEquivRight fun op =>
        ⟨fun ⟨B,_⟩ => B,fun B => ⟨B,bounds_of_nil hp hA hr (brace_nil B hp hA)⟩⟩))
  refine ⟨e,fun P => ⟨(D P).bounds,?_⟩,fun P Q f => hom_iff (D P) (D Q) f⟩
  let E := D P
  refine ⟨⟨E.W,E.V,E.Ω,E.canonical.mpr ⟨rfl,rfl⟩,⟨E.W_inj,fun a => ⟨_,E.Ω_right a⟩⟩,
    E.Ω_left,E.Ω_right,rfl⟩,fun W V Ω hf hΩ => ?_⟩
  obtain ⟨rfl,rfl⟩ := E.canonical.mp hf
  obtain rfl : Ω = E.Ω := funext fun a => E.W_inj ((hΩ a).trans (E.Ω_right a).symm)
  rfl

/-- Exact rank threshold, at every rank and every odd prime, for all groups
whose order is at most two powers of p above the elementary abelian one. -/
theorem rank_two_extra (hp : p.Prime) (h2 : 2 < p) :
    (∀ (A : Type) [AddCommGroup A] (n : ℕ), Nat.card A = p^n →
      Nat.card {x : A // p • x = 0} = p^r → n ≤ r+2 → RealizesRank A p r) ↔
      2*r+3 ≤ p := by
  constructor
  · intro h
    by_contra! hf
    obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
    obtain ⟨e,he,_⟩ := h _ _ (Shift.card hp k) (Shift.torsion hp k) (by omega)
    obtain ⟨_,⟨W,V,Ω,⟨B,C,hB,_⟩,_⟩,_⟩ := he ⟨_,Shift.nil p k⟩
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h2.ne'
    exact Shift.no_term hp (by omega) _ (hB _ p hp.pos)
  · intro hd A _ n hA hr hn
    exact rank_size hp hA hr hd (.inr (by omega))

end
end Flow
