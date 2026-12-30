import Flow21123.BCH

/-!
# From saturated Lie rings of operators to groups

`LieFamily p m H`: `H` is an additive group of endomorphisms, closed under commutators, products
of `m` elements of `H` send `M` into `pM` and kill `M[p]`, and an element of `H` with values in
`p^s M` is `p^s` times an element of `H`. For such a family the exponentials form a group.
-/

namespace Flow
noncomputable section
open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {p m n : ℕ}

/-- The two estimates for a set of letters. -/
structure SmallSet (p m : ℕ) (T : Set (EndZ M)) : Prop where
  image : ∀ l : List (EndZ M), (∀ U ∈ l, U ∈ T) → l.length = m → ∀ x, ∃ y, p • y = l.prod x
  kill : ∀ l : List (EndZ M), (∀ U ∈ l, U ∈ T) → l.length = m → ∀ x, p • x = 0 → l.prod x = 0

structure LieFamily (p m : ℕ) (H : AddSubgroup (EndZ M)) : Prop where
  small : SmallSet p m (H : Set (EndZ M))
  bracket : ∀ U ∈ H, ∀ V ∈ H, br U V ∈ H
  root : ∀ U ∈ H, ∀ s : ℕ, (∀ x, ∃ y, p^s • y = U x) → ∃ Q ∈ H, p^s • Q = U

namespace Base
variable (B : Base M p m n)

/-- The system attached to a family of letters lying in a small set. -/
def sys {T : Set (EndZ M)} (h : SmallSet p m T) {ι : Type*} (e : ι → EndZ M)
    (he : ∀ i, e i ∈ T) : System ι M p m n where
  E := FreeMonoid.lift e
  prime := B.prime
  pos := B.pos
  exponent := B.exponent
  image w hw x := by
    obtain ⟨u,v,rfl,hu⟩ := cut w m hw
    rw [map_mul,FreeMonoid.lift_apply e u,Module.End.mul_apply]
    exact h.image (u.toList.map e) (by simp only [List.mem_map]; rintro _ ⟨i,_,rfl⟩; exact he i)
      (by rw [List.length_map]; exact hu) _
  kill w hw x hx := by
    obtain ⟨u,v,rfl,hu⟩ := cut w m hw
    rw [map_mul,FreeMonoid.lift_apply e u,Module.End.mul_apply]
    exact h.kill (u.toList.map e) (by simp only [List.mem_map]; rintro _ ⟨i,_,rfl⟩; exact he i)
      (by rw [List.length_map]; exact hu) _ (by rw [← map_nsmul,hx,map_zero])

@[simp] lemma sys_letter {T : Set (EndZ M)} (h : SmallSet p m T) {ι : Type*} (e : ι → EndZ M)
    (he : ∀ i, e i ∈ T) (i : ι) : (B.sys h e he).E (FreeMonoid.of i) = e i :=
  FreeMonoid.lift_eval_of _ _

lemma eval_letter {T : Set (EndZ M)} (h : SmallSet p m T) {ι : Type*} (e : ι → EndZ M)
    (he : ∀ i, e i ∈ T) (i : ι) : (B.sys h e he).Eval 1 (X i) (e i) := by
  simpa using (B.sys h e he).letter i

variable {ι : Type*} {S : System ι M p m n} {f g : Poly ι} {U V : EndZ M}

lemma eval_prod (hf : S.Eval 1 f U) (hg : S.Eval 1 g V) :
    S.Eval 1 (prodP (top m n) f g) (B.Exp U * B.Exp V - 1) := by
  have hU := B.eval_plus hf
  have hV := B.eval_plus hg
  have := (hU.add hV).add ((hU.mul hV).weaken (by decide : 1 ≤ 1+1))
  convert this using 1
  rw [Exp,Exp]; noncomm_ring

/-- Values of the product formula in an arbitrary system. -/
theorem bch : ∃ r ∈ (LieAdm p 1 2 : AddSubgroup (Poly Bool)),
    ∀ {ι : Type*} {S : System ι M p m n} {f g : Poly ι} {U V : EndZ M},
      S.Eval 1 f U → S.Eval 1 g V → ∃ R,
        S.Eval 0 (subst (fun b => if b then g else f) r) R ∧
        B.logV (B.Exp U * B.Exp V - 1) = U + V + R := by
  obtain ⟨r,hr,he⟩ := bch_formal B.prime (2*(m*n)+1)
  refine ⟨r,hr,fun {ι S f g U V} hf hg => ?_⟩
  let σ : Bool → Poly ι := fun b => if b then g else f
  let E' : Bool → EndZ M := fun b => if b then V else U
  have h : ∀ b, S.Eval 1 (σ b) (E' b) := by intro b; cases b <;> simpa [σ,E']
  obtain ⟨R,hR⟩ := (S.derive σ E' h).exists_eval B.two (LieAdm.adm hr)
  have hR' := (hR.subst h).weaken (Nat.zero_le _)
  refine ⟨R,hR',?_⟩
  refine System.transfer ((B.eval_log (B.eval_prod hf hg)).weaken (Nat.zero_le _))
    (((hf.add hg).weaken (Nat.zero_le _)).add hR') ?_
  have := he.subst (σ:=σ) fun b => (h b).high
  rw [map_add,map_add,map_logP,subst_X,subst_X] at this
  simp only [prodP,map_add,map_mul,map_plusP,subst_X] at this
  exact this.mono (by omega)

/-- Values of the commutator formula in an arbitrary system. -/
theorem commutator : ∃ r ∈ (LieAdm p 2 3 : AddSubgroup (Poly Bool)),
    ∀ {ι : Type*} {S : System ι M p m n} {f g : Poly ι} {U V : EndZ M},
      S.Eval 1 f U → S.Eval 1 g V → S.Eval 0 (br f g + subst (fun b => if b then g else f) r)
        (B.logV (B.Exp U * B.Exp V * (B.Exp (-U) * B.Exp (-V)) - 1)) := by
  obtain ⟨r,hr,he⟩ := com_formal B.prime (2*(m*n))
  refine ⟨r,hr,fun {ι S f g U V} hf hg => ?_⟩
  let σ : Bool → Poly ι := fun b => if b then g else f
  let E' : Bool → EndZ M := fun b => if b then V else U
  have h : ∀ b, S.Eval 1 (σ b) (E' b) := by intro b; cases b <;> simpa [σ,E']
  obtain ⟨R,hR⟩ := (S.derive σ E' h).exists_eval B.two (LieAdm.adm hr)
  have hR' := (hR.subst h).weaken (Nat.zero_le _)
  have h1 : S.Eval 0 (br f g + subst σ r) (br U V + R) :=
    (((hf.mul hg).sub (hg.mul hf)).weaken (Nat.zero_le _)).add hR'
  -- the group commutator is the value of `comP`
  have hc : S.Eval 1 (comP (top m n) f g) (B.Exp U * B.Exp V * (B.Exp (-U) * B.Exp (-V)) - 1) := by
    have hU := B.eval_plus hf
    have hV := B.eval_plus hg
    have h2 := (((hU.mul hV).sub (hV.mul hU)).weaken (by decide : 1 ≤ 1+1)).mul
      ((B.eval_exp hf.neg).mul (B.eval_exp hg.neg))
    refine System.transfer (h2.weaken (Nat.zero_le _)) ((((B.eval_exp hf).mul (B.eval_exp hg)).mul
      ((B.eval_exp hf.neg).mul (B.eval_exp hg.neg))).sub S.unit) ?_ ▸ h2
    have h3 := (comP_eq hf.high hg.high (top m n)).sub (EqLow.refl 1)
    rw [add_sub_cancel_left] at h3
    exact h3.mono (by unfold top; omega)
  have h4 : B.logV (B.Exp U * B.Exp V * (B.Exp (-U) * B.Exp (-V)) - 1) = br U V + R := by
    refine System.transfer ((B.eval_log hc).weaken (Nat.zero_le _)) h1 ?_
    have := he.subst (σ:=σ) fun b => (h b).high
    rw [map_add,map_logP] at this
    simp only [comP,br,map_sub,map_mul,map_neg,map_plusP,map_expP,subst_X] at this
    exact this.mono (by omega)
  rw [h4]; exact h1

include B in
/-- An admissible Lie polynomial in letters of a Lie family has its value in the family. -/
theorem lie_value (hr : S.Fits) {H : AddSubgroup (EndZ M)} (h : LieFamily p m H) (hS : ∀ i, S.L i ∈ H)
    (hf : f ∈ LieAdm p 1 1) : ∃ U ∈ H, S.Eval 0 f U := by
  have nest_mem (w : List ι) : nest S.L w ∈ H := by
    induction w with
    | nil => exact H.zero_mem
    | cons a w ih =>
      by_cases h' : w = []
      · subst h'; exact hS a
      · rw [nest_cons _ _ h']; exact h.bracket _ (hS a) _ ih
  have adw_mem (w : List ι) {Q : EndZ M} (hQ : Q ∈ H) : adw S.L w Q ∈ H := by
    induction w with
    | nil => exact hQ
    | cons a w ih => exact h.bracket _ (hS a) _ ih
  have key (w : FreeMonoid ι) (s : ℕ) (hw : (p-1)*s+1 ≤ len w) :
      ∃ U ∈ H, S.Eval 0 (((p:ℚ)^s)⁻¹ • comb w) U := by
    rcases Nat.eq_zero_or_pos s with rfl|hs
    · exact ⟨_,nest_mem w.toList,by
        simpa [comb] using (S.eval_nest w.toList).weaken (Nat.zero_le _)⟩
    by_cases hE : S.Ends
    · exact ⟨0,H.zero_mem,hE.divided B.two hs hw⟩
    have hr := hr.resolve_right hE
    have hm := Nat.mul_le_mul_right s B.two
    rw [mul_assoc] at hm
    have hpos := Nat.mul_pos S.pos hs
    obtain ⟨u,v,rfl,hu⟩ := cut w (len w-m*s) (by omega)
    rw [len_mul] at hw hu
    have hv : m*s ≤ len v := by omega
    have hv0 : v.toList ≠ [] := by
      intro h0; have : len v = 0 := by rw [len,h0]; rfl
      omega
    have e := (S.eval_nest v.toList).weaken hv
    obtain ⟨Q,hQ,hQ'⟩ := h.root _ (nest_mem v.toList) s e.deep
    rw [← hQ'] at e
    have := hr.sandwich B.two hs e u.toList (by
      have hl : u.toList.length = len u := rfl
      rw [hl]; omega)
    rw [← nest_append X _ hv0] at this
    exact ⟨_,adw_mem u.toList hQ,this⟩
  induction hf using AddSubgroup.closure_induction with
  | zero => exact ⟨0,H.zero_mem,.zero⟩
  | add _ _ _ _ a b =>
    obtain ⟨U,hU,hU'⟩ := a
    obtain ⟨V,hV,hV'⟩ := b
    exact ⟨_,H.add_mem hU hV,hU'.add hV'⟩
  | neg _ _ a =>
    obtain ⟨U,hU,hU'⟩ := a
    exact ⟨_,H.neg_mem hU,hU'.neg⟩
  | mem f hf =>
    obtain ⟨w,q,s,h1,h2,h3,rfl⟩ := hf
    obtain ⟨U,hU,hU'⟩ := key w s h1
    obtain ⟨V,hV,hV'⟩ := hU'.smul_mem hU h3
    refine ⟨V,hV,?_⟩
    have hp : (p:ℚ)^s ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.prime.ne_zero)
    rwa [← mul_smul,show (p:ℚ)^s*q*((p:ℚ)^s)⁻¹ = q by field_simp] at hV'

/-- Sufficient alternatives for closure of affine families. -/
def Allows (p m : ℕ) (H : Set (EndZ M)) : Prop :=
  3*m ≤ p+1 ∨ (2 ≤ m ∧
    (∀ l : List (EndZ M), (∀ T ∈ l, T ∈ H) → l.length+1 = m → ∀ x, p • x = 0 → l.prod x = 0) ∧
    (3*m ≤ p+2 ∨ ∀ l : List (EndZ M), (∀ T ∈ l, T ∈ H) → p+1 ≤ l.length+m → ∀ x, l.prod x = 0))

/-- **Closure.** The exponentials of a Lie family are closed under multiplication. -/
theorem exp_closed {H : AddSubgroup (EndZ M)}
    (hr : Allows p m (H : Set (EndZ M)))
    (h : LieFamily p m H) {U V : EndZ M}
    (hU : U ∈ H) (hV : V ∈ H) : ∃ W ∈ H, B.Exp U * B.Exp V = B.Exp W := by
  let S := B.sys h.small (fun i : H => i.1) fun i => i.2
  have eU : S.Eval 1 (X ⟨U,hU⟩) U := B.eval_letter h.small _ _ (⟨U,hU⟩ : H)
  have eV : S.Eval 1 (X ⟨V,hV⟩) V := B.eval_letter h.small _ _ (⟨V,hV⟩ : H)
  obtain ⟨r,hr₀,hb⟩ := B.bch
  obtain ⟨R,hR,e⟩ := hb eU eV
  have hr' := LieAdm.rename (fun b : Bool => if b then (⟨V,hV⟩ : H) else ⟨U,hU⟩)
    (LieAdm.mono le_rfl (by decide) hr₀ : r ∈ LieAdm p 1 1)
  have room : S.Fits := by
    rcases hr with h1|⟨h2,h3,h4⟩
    · exact .inl (.inl h1)
    have hE : S.Early := by
      intro w hw x hx
      change FreeMonoid.lift (fun i : H => i.1) w x = _
      rw [FreeMonoid.lift_apply]
      exact h3 _ (by simp only [List.mem_map]; rintro _ ⟨i,_,rfl⟩; exact i.2)
        (by rw [List.length_map]; exact hw) x hx
    rcases h4 with h1|h1
    · exact .inl (.inr ⟨h1,h2,hE⟩)
    refine .inr ⟨hE,fun w hw x => ?_⟩
    change FreeMonoid.lift (fun i : H => i.1) w x = _
    rw [FreeMonoid.lift_apply]
    exact h1 _ (by simp only [List.mem_map]; rintro _ ⟨i,_,rfl⟩; exact i.2)
      (by rw [List.length_map]; exact hw) x
  obtain ⟨R',hR',hR''⟩ := B.lie_value (S:=S) room h (fun i => by
    rw [System.L,show S.E (FreeMonoid.of i) = i.1 from B.sys_letter h.small _ _ i]; exact i.2) hr'
  have : R = R' := by
    refine hR.unique (i:=0) (j:=0) ?_
    convert hR'' using 3
    ext b; cases b <;> rfl
  refine ⟨U+V+R,H.add_mem (H.add_mem hU hV) (this ▸ hR'),?_⟩
  rw [← e,B.Exp_log (Base.small_of_eval (B.eval_prod eU eV))]
  abel

end Base
end
end Flow
