import Flow21123.QuotientTest

/-!
# Rigidity even when the inputs must be normalized brace quotients

Here c is either 2 or 4. We allow an arbitrary presentation of the quotient
by an additive surjection with kernel C[p^(ck)]. Theorem pulled_average
identifies the recovered product on this quotient with the summand formula.
-/
namespace Flow
noncomputable section
variable {p m c : ℕ} {r t : ℕ → ℕ} {A : Type} [AddCommGroup A]

def NormalizedFactor (P : Product A) (p m c : ℕ) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (op : C → C → C) (B : IsBrace op)
      (n k : ℕ) (E : BraceSetup B p m n) (f : C →+ A),
    1 ≤ k ∧ 1 ≤ n ∧ Nat.card C = p^n ∧ (∀ x : C, p^(k*(p-1)) • x = 0) ∧
    Function.Surjective f ∧ (∀ x, f x = 0 ↔ p^(c*k) • x = 0) ∧
    ∀ a b, f (E.product.L a b) = P.L (f a) (f b)

theorem NormalizedFactor.bounds {P : Product A} (h : NormalizedFactor P p m c) :
    (∃ n, ∀ a : A, p^n • a = 0) ∧ Bounds p m P.L := by
  obtain ⟨C,_,op,B,n,k,E,f,_,_,_,_,hf,hker,hL⟩ := h
  have lift (w : List A) : ∃ v : List C, v.map f = w :=
    ⟨w.map (Function.surjInv hf),by
      rw [List.map_map,(Function.rightInverse_surjInv hf).comp_eq_id,List.map_id]⟩
  have eq (w : List C) (a : C) : f (word E.product.L w a) = word P.L (w.map f) (f a) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.map_cons,word_cons,word_cons,Module.End.mul_apply,Module.End.mul_apply,hL,ih]
  have tor (i : ℕ) (a : C) : p^i • f a = 0 ↔ p^(c*k+i) • a = 0 := by
    rw [← map_nsmul,hker,pow_add,mul_smul]
  refine ⟨⟨n,fun a => ?_⟩,?_,?_⟩
  · obtain ⟨x,rfl⟩ := hf a
    rw [← map_nsmul,E.exponent,map_zero]
  · intro w x hw
    obtain ⟨v,rfl⟩ := lift w
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,hb⟩ := E.product_bounds.range v a (by simpa using hw)
    exact ⟨f b,by rw [← map_nsmul,hb,eq]⟩
  · intro w i x hw hi hx
    obtain ⟨v,rfl⟩ := lift w
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,ht,hb⟩ := E.product_bounds.torsion v (c*k+i) a
      (by simpa using hw) (by omega) ((tor i a).mp hx)
    exact ⟨f b,(tor i b).mpr ht,by rw [← map_nsmul,hb,eq]⟩

theorem test_as_factor (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4)
    {N h : ℕ} (hN : 1 ≤ N) (hh : 1 ≤ h) (b : Bool) :
    NormalizedFactor (Test.prod p N h b) p ((p-1)/4) c := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let M := N+c*N
  obtain ⟨h1,h2,h3⟩ := quarter (by omega) hp
  have ha : Nat.card (Test.A p M) = p^(2*M) := by
    simp [Test.A,Test.R,Nat.card_eq_fintype_card,ZMod.card,two_mul,pow_add]
  let D : Setup (Test.prod p M h b) p ((p-1)/4) (2*M) :=
    ⟨⟨⟨hp,h1,h2,exponent ha hp.pos⟩,Test.bounds hh (by omega)⟩,.inl h3⟩
  refine ⟨_,_,D.op,D.brace,2*M,N,D.braceSetup,Test.reducePair p N (c*N),hN,
    by unfold M; omega,ha,fun x => ?_,Test.reduce_onto _ _ _,Test.reduce_kernel hp,?_⟩
  · have hM : M ≤ N*(p-1) := by
      rw [mul_comm N,show M = (1+c)*N by unfold M; ring]
      exact Nat.mul_le_mul_right N (by omega)
    obtain ⟨q,hq⟩ := pow_dvd_pow p hM
    rw [hq,mul_comm,mul_smul,Test.exponent,smul_zero]
  · rw [D.recover]
    exact Test.reduce_prod _ _ _ _ _

def FactorUniversal (p m c : ℕ) (r t : ℕ → ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] (P : Product A), NormalizedFactor P p m c →
    ∃ W V Ω, Flexible P p m r t W V ∧ Function.RightInverse Ω W ∧
      ∀ a b z, law Ω V (law Ω V a b) z = law Ω V a (law Ω V b z)

theorem factor_rigidity (hp : p.Prime) (h11 : 11 ≤ p) (hc : c = 2 ∨ c = 4) :
    FactorUniversal p ((p-1)/4) c r t ↔
      ∀ j, 0 < j → r j = val p j ∧ t j = val p j := by
  have hm : 2 ≤ (p-1)/4 := by omega
  haveI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    apply prime_rigidity hp (by omega) hm
    apply prime_of_assoc hp hm
    intro l N hl hN b
    exact h _ _ (test_as_factor hp h11 hc hN (by omega : 1 ≤ l) b)
  · intro h A _ _ P hP
    exact (classification hp (by omega) hm).mpr ⟨h,by omega⟩ A P hP.bounds.1 hP.bounds.2

end
end Flow
