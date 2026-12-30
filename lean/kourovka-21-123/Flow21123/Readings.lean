import Flow21123.Factors
import Flow21123.RankDomain

/-! # Specializations and comparisons of the formulas -/
namespace Flow
noncomputable section
variable {p m n γ : ℕ} {A : Type*} [AddCommGroup A]

/-- Only primitivity modulo p is needed for the lift of the root. -/
theorem Samples.teich (hp : p.Prime) (hn : 0 < n) (hc : γ.Coprime p)
    (hγ : orderOf (γ : ZMod p) = p-1) : Samples.Root p n (γ^(p^(n-1))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : 0 < γ := by
    by_contra! h
    rw [show γ = 0 by omega,Nat.coprime_zero_left] at hc
    exact hp.ne_one hc
  refine ⟨pow_pos h0 _,?_,fun j hj hj' he => ?_⟩
  · have h := Nat.ModEq.pow_totient (hc.pow_right n)
    rw [Nat.totient_prime_pow hp hn,pow_mul] at h
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at e ⊢
    exact e
  · rw [Nat.cast_pow,ZMod.pow_card_pow] at he
    have h := orderOf_dvd_of_pow_eq_one he
    rw [hγ] at h
    exact hj'.not_ge (Nat.le_of_dvd hj h)

/-- The index branch for the action fails even with the factorial orbit. -/
theorem mixed_index (hp : p.Prime) (h11 : 11 ≤ p) :
    let P := Test.prod p (p+1) 1 false
    Property3 P p ∧ ∃ W V Ω, Flexible P p ((p-1)/4) (val p) (Test.idx p) W V ∧
      Function.LeftInverse Ω W ∧ Function.RightInverse Ω W ∧
      law Ω V (law Ω V (1,0) (1,0)) (0,1) ≠ law Ω V (1,0) (law Ω V (1,0) (0,1)) := by
  intro P
  have hm : 2 ≤ (p-1)/4 := by omega
  obtain ⟨h1,h2,h3⟩ := quarter (by omega) hp
  have hP : Property3 P p := Test.bounds le_rfl hm
  let D : Setup P p ((p-1)/4) (p+1) :=
    ⟨⟨⟨hp,h1,h2,Test.exponent⟩,hP⟩,.inl h3⟩
  obtain ⟨_,V,⟨_,C,_,hc,N,hN⟩,_⟩ := Test.index_exists hp (by omega) hm h2
  obtain ⟨B,_,hb,_,M,hM⟩ := D.canonical.mpr ⟨rfl,rfl⟩
  have hf : Flexible P p ((p-1)/4) (val p) (Test.idx p) D.W V :=
    ⟨B,C,hb,hc,N+M,fun l hl a b => ⟨(hM l (by omega) a b).1,(hN l (by omega) a b).2⟩⟩
  refine ⟨hP,D.W,V,D.Ω,hf,D.Ω_left,D.Ω_right,fun e => ?_⟩
  have h := (Test.index_defect hp (by omega) hm hf D.Ω_right).1
  rw [e,sub_self] at h
  exact Test.two_ne hp (by omega) (congrArg Prod.snd h.symm)

/-- In degree p the nested subscript would direct the first pullback
to the unit, which is outside its domain. -/
theorem nested_cut (hp : p.Prime) (m : ℕ) (hn : 0 < n) :
    val p p = 1 ∧ m * val p (val p p) = 0 ∧
      ¬ ∃ x : Space A p n, p • x = pt A p n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hv : val p p = 1 := by
    rw [val,← Nat.mul_factorial_pred hp.ne_zero,padicValNat.mul hp.ne_zero (Nat.factorial_ne_zero _),
      padicValNat_self,padicValNat.eq_zero_of_not_dvd]
    rw [hp.dvd_factorial]; have := hp.pos; omega
  refine ⟨hv,by rw [hv]; simp [val],?_⟩
  rintro ⟨x,hx⟩
  let f := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  have h : p • f x.1 = 1 := by rw [← map_nsmul,show p • x.1 = 1 from congrArg Prod.fst hx,map_one]
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul] at h
  exact zero_ne_one h

/-- Moving a specified number of divisions past one multiplication.
The hypothesis counts the actual divisions. -/
theorem move_root {T : EndZ A} (ht : ∀ x, p • x = 0 → (T^m) x = 0)
    {s i : ℕ} (hi : m*s ≤ i) {b x y : A}
    (hx : p^s • x = b) (hy : p^s • y = T b) : (T^i) y = T ((T^i) x) := by
  have kill (l : ℕ) (a : A) (ha : p^l • a = 0) : (T^(m*l)) a = 0 := by
    induction l generalizing a with
    | zero => simp at ha; simp [ha]
    | succ l ih =>
      rw [Nat.mul_succ,add_comm,pow_add,Module.End.mul_apply]
      exact ht _ (by rw [← map_nsmul]; exact ih (p • a) (by rwa [← mul_smul,← pow_succ]))
  have h0 := kill s (y-T x) (by rw [smul_sub,hy,← map_nsmul,hx,sub_self])
  have h : (T^i) (y-T x) = 0 := by
    rw [← Nat.sub_add_cancel hi,pow_add,Module.End.mul_apply,h0,map_zero]
  rw [map_sub,sub_eq_zero,← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply] at h
  exact h


/-- Recovery of the input operation and existence of a group law
are distinct even on the factor at 4k. Here k = 2. -/
theorem factor_difference (hp : p.Prime) (h11 : 11 ≤ p) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (op : A → A → A)
      (B : IsBrace op) (E : BraceSetup B p ((p-1)/4) (2*(p+1)))
      (hr : 3*((p-1)/4) ≤ p+1), Nat.card A = p^(2*(p+1)) ∧
        (∀ a : A, p^(2*(p-1)) • a = 0) ∧
        ¬ ∀ a b, factorMap A p 8 (op a b) =
          (E.factor_setup hr 8 (p^2)).op (factorMap A p 8 a) (factorMap A p 8 b) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨h1,h2,h3⟩ := quarter (by omega) hp
  have ha : Nat.card (Test.A p (p+1)) = p^(2*(p+1)) := by
    simp [Test.A,Test.R,Nat.card_eq_fintype_card,ZMod.card,two_mul,pow_add]
  let D : Setup (Test.prod p (p+1) 1 false) p ((p-1)/4) (2*(p+1)) :=
    ⟨⟨⟨hp,h1,h2,exponent ha hp.pos⟩,Test.bounds le_rfl (by omega)⟩,.inl h3⟩
  refine ⟨_,_,inferInstance,_,D.brace,D.braceSetup,h3,ha,fun a => ?_,?_⟩
  · obtain ⟨q,hq⟩ := pow_dvd_pow p (by omega : p+1 ≤ 2*(p-1))
    rw [hq,mul_comm,mul_smul,Test.exponent,smul_zero]
  · rw [D.braceSetup.scaled_recovery_iff h3 8 (by decide : 0 < 2),D.recover]
    intro h
    have e := congrArg Prod.snd (h (1,0) (0,1))
    change p^8 • ((p:Test.R p (p+1))^1 * 1 * 1) = 0 at e
    rw [nsmul_eq_mul,Nat.cast_pow,mul_one,mul_one,← pow_add] at e
    exact Test.nonzero_pow hp (by omega : 8+1 < p+1) e

end
end Flow
