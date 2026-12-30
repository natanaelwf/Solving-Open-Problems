import Flow21123.FactorRigidity

/-!
# Adding a nilpotency condition on the source brace

The additive exponent condition and the vanishing of a left series
are different conditions. The rigidity test survives their conjunction.
-/
namespace Flow
noncomputable section
variable {p m c k N h : ℕ} {b : Bool} {r t : ℕ → ℕ}

lemma Test.word_deep (hh : 1 ≤ h) (w : List (Test.A p N)) (x : Test.A p N) :
    ∃ y, p^w.length • y = word (Test.prod p N h b).L w x := by
  induction w with
  | nil => exact ⟨x,by simp⟩
  | cons a w ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := (Test.bounds (p:=p) (N:=N) (b:=b) hh (le_refl 2)).range [a] y rfl
    rw [word_cons,word_nil,mul_one] at hz
    exact ⟨z,by rw [List.length_cons,pow_succ,mul_smul,hz,word_cons,Module.End.mul_apply,
      ← hy,map_nsmul]⟩

theorem Test.left_series (hh : 1 ≤ h) {n : ℕ} (D : Setup (Test.prod p N h b) p m n)
    (hk : N < k*(p-1)) (w : List (Test.A p N)) (hw : w.length+1 = k*(p-1))
    (x : Test.A p N) : word D.brace.star w x = 0 := by
  apply (D.same_layers w.length x).mp _ w rfl
  intro v hv
  obtain ⟨y,hy⟩ := Test.word_deep (b:=b) hh v x
  obtain ⟨z,hz⟩ := pow_dvd_pow p (by omega : N ≤ v.length)
  rw [← hy,hz,mul_comm,mul_smul,Test.exponent,smul_zero]

def PowerFactor {A : Type} [AddCommGroup A] (P : Product A) (p m c k : ℕ) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (op : C → C → C) (B : IsBrace op)
      (n : ℕ) (E : BraceSetup B p m n) (f : C →+ A),
    1 ≤ k ∧ 1 ≤ n ∧ Nat.card C = p^n ∧ (∀ x : C, p^(k*(p-1)) • x = 0) ∧
    Function.Surjective f ∧ (∀ x, f x = 0 ↔ p^(c*k) • x = 0) ∧
    (∀ a b, f (E.product.L a b) = P.L (f a) (f b)) ∧
    ∀ w : List C, w.length+1 = k*(p-1) → ∀ x, word B.star w x = 0

lemma PowerFactor.normalized {A : Type} [AddCommGroup A] {P : Product A}
    (h : PowerFactor P p m c k) : NormalizedFactor P p m c := by
  obtain ⟨C,_,op,B,n,E,f,hk,hn,ha,he,hf,hker,hL,_⟩ := h
  exact ⟨C,_,op,B,n,k,E,f,hk,hn,ha,he,hf,hker,hL⟩

theorem power_presentation (hp : p.Prime) (h11 : 11 ≤ p)
    (hk : 1 ≤ k) (hn : 1 ≤ N) (hl : N+c*k < k*(p-1)) (hh : 1 ≤ h) (b : Bool) :
    PowerFactor (Test.prod p N h b) p ((p-1)/4) c k := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let M := N+c*k
  obtain ⟨h1,h2,h3⟩ := quarter (by omega) hp
  have ha : Nat.card (Test.A p M) = p^(2*M) := by
    simp [Test.A,Test.R,Nat.card_eq_fintype_card,ZMod.card,two_mul,pow_add]
  let D : Setup (Test.prod p M h b) p ((p-1)/4) (2*M) :=
    ⟨⟨⟨hp,h1,h2,exponent ha hp.pos⟩,Test.bounds hh (by omega)⟩,.inl h3⟩
  refine ⟨_,_,D.op,D.brace,2*M,D.braceSetup,Test.reducePair p N (c*k),hk,
    by unfold M; omega,ha,fun x => ?_,Test.reduce_onto _ _ _,Test.reduce_kernel hp,?_,
    Test.left_series hh D hl⟩
  · obtain ⟨q,hq⟩ := pow_dvd_pow p hl.le
    rw [hq,mul_comm,mul_smul,Test.exponent,smul_zero]
  · rw [D.recover]
    exact Test.reduce_prod _ _ _ _ _

theorem power_index (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4) :
    let P := Test.prod p (p+1) 1 false
    PowerFactor P p ((p-1)/4) c 3 ∧
      ∃ W V Ω, Flexible P p ((p-1)/4) (val p) (Test.idx p) W V ∧
      Function.LeftInverse Ω W ∧ Function.RightInverse Ω W ∧
      law Ω V (law Ω V (1,0) (1,0)) (0,1) ≠ law Ω V (1,0) (law Ω V (1,0) (0,1)) :=
  ⟨power_presentation hp h11 (by decide) (by omega) (by omega) le_rfl false,
    (mixed_index hp h11).2⟩

theorem power_rigidity (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4) :
    (∀ (A : Type) [AddCommGroup A] [Finite A] (P : Product A) (k : ℕ),
      PowerFactor P p ((p-1)/4) c k →
      ∃ W V Ω, Flexible P p ((p-1)/4) r t W V ∧ Function.RightInverse Ω W ∧
        ∀ a b z, law Ω V (law Ω V a b) z = law Ω V a (law Ω V b z)) ↔
      ∀ j, 0 < j → r j = val p j ∧ t j = val p j := by
  have hm : 2 ≤ (p-1)/4 := by omega
  haveI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    apply prime_rigidity hp (by omega) hm
    apply prime_of_assoc hp hm
    intro l N hl hN b
    have hM : N+c*N < N*(p-1) := by
      rw [mul_comm N,show N+c*N = (1+c)*N by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hN
    exact h _ _ N (power_presentation hp h11 hN hN hM (by omega : 1 ≤ l) b)
  · intro h A _ _ P k hP
    exact (factor_rigidity hp h11 hc).mpr h A P hP.normalized

end
end Flow
