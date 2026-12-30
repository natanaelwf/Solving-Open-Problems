import Flow21123.Correspondence
import Mathlib.GroupTheory.PGroup

/-!
# Additive groups of small rank

If `A[p]` has order `p^r`, then nilpotency of the left multiplications alone implies the two
bounds with `m = r+1`. Every left brace of prime power order has this nilpotency. Hence for
`3r ≤ p - 1` the group of flows is a bijection between *all* left nilpotent pre-Lie ring
structures and *all* left brace structures on `A`, whatever the order of `A`.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p n r : ℕ}

/-- A finite abelian group killed by `p^n` has order a power of `p`. -/
lemma exists_card [Finite A] [Fact p.Prime] (h : ∀ x : A, p^n • x = 0) : ∃ k, Nat.card A = p^k := by
  have : IsPGroup p (Multiplicative A) := fun x => ⟨n,h x.toAdd⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp this
  exact ⟨k,hk⟩

/-- All products of `k` left multiplications vanish, for some `k`. -/
def LeftNil (L : A → Module.End ℤ A) : Prop := ∃ k, ∀ (w : List A) (x : A), w.length = k → word L w x = 0

/-- Elements of `N` sent into `C` by all words of length `i`. -/
def chain (L : A → Module.End ℤ A) (N C : AddSubgroup A) (i : ℕ) : AddSubgroup A where
  carrier := {x | x ∈ N ∧ ∀ w : List A, w.length = i → word L w x ∈ C}
  zero_mem' := ⟨N.zero_mem,fun w _ => by rw [map_zero]; exact C.zero_mem⟩
  add_mem' hx hy := ⟨N.add_mem hx.1 hy.1,fun w hw => by
    rw [map_add]; exact C.add_mem (hx.2 w hw) (hy.2 w hw)⟩
  neg_mem' hx := ⟨N.neg_mem hx.1,fun w hw => by rw [map_neg]; exact C.neg_mem (hx.2 w hw)⟩

variable {L : A → Module.End ℤ A} {N C : AddSubgroup A}

lemma chain_le (i : ℕ) : chain L N C i ≤ N := fun _ hx => hx.1
lemma chain_zero (h : C ≤ N) : chain L N C 0 = C := by
  ext x
  refine ⟨fun hx => hx.2 [] rfl,fun hx => ⟨h hx,fun w hw => ?_⟩⟩
  rw [List.length_eq_zero_iff.mp hw]; exact hx
lemma chain_succ (hN : ∀ a x, x ∈ N → L a x ∈ N) {i : ℕ} {x : A} (hx : x ∈ N) :
    x ∈ chain L N C (i+1) ↔ ∀ a, L a x ∈ chain L N C i := by
  constructor
  · intro h a
    refine ⟨hN a x hx,fun w hw => ?_⟩
    have := h.2 (w++[a]) (by simpa using hw)
    rwa [word_append,Module.End.mul_apply,word_cons,word_nil,mul_one] at this
  · intro h
    refine ⟨hx,fun w hw => ?_⟩
    obtain ⟨v,a,rfl⟩ : ∃ v a, w = v ++ [a] := ⟨w.dropLast,w.getLast (by rintro rfl; simp at hw),
      (List.dropLast_append_getLast _).symm⟩
    rw [word_append,Module.End.mul_apply,word_cons,word_nil,mul_one]
    exact (h a).2 v (by simpa using hw)
lemma chain_mono (hC : ∀ a x, x ∈ C → L a x ∈ C) (i : ℕ) : chain L N C i ≤ chain L N C (i+1) := by
  rintro x ⟨h,h'⟩
  refine ⟨h,fun w hw => ?_⟩
  obtain ⟨a,v,rfl⟩ : ∃ a v, w = a :: v := List.exists_cons_of_length_eq_add_one hw
  rw [word_cons,Module.End.mul_apply]
  exact hC a _ (h' v (by simpa using hw))

/-- A chain which grows strictly until it reaches `N` reaches it after `r` steps, if `N/C` has
order `p^r`. -/
lemma chain_full (hp : p.Prime) (hA : Nat.card A = p^n) (hCN : C ≤ N)
    (hC : ∀ a x, x ∈ C → L a x ∈ C)
    (hs : ∀ i, chain L N C i = chain L N C (i+1) → chain L N C i = N)
    (hr : Nat.card N = p^r * Nat.card C) : chain L N C r = N := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  have pw (K : AddSubgroup A) : ∃ k, Nat.card K = p^k := by
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (hA ▸ K.card_addSubgroup_dvd_card)
    exact ⟨k,hk⟩
  have grow (i : ℕ) : chain L N C i = N ∨ p^i * Nat.card C ≤ Nat.card (chain L N C i) := by
    induction i with
    | zero => right; rw [chain_zero hCN]; simp
    | succ i ih =>
      rcases ih with h|h
      · exact Or.inl (le_antisymm (chain_le _) (h.symm.le.trans (chain_mono hC i)))
      by_cases he : chain L N C i = chain L N C (i+1)
      · have h2 := hs i he
        exact Or.inl (he ▸ h2)
      right
      obtain ⟨a,ha⟩ := pw (chain L N C i)
      obtain ⟨b,hb⟩ := pw (chain L N C (i+1))
      have hle := chain_mono (N:=N) hC i
      have h1 : Nat.card (chain L N C i) ≤ Nat.card (chain L N C (i+1)) :=
        Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le hle)
      have h2 : Nat.card (chain L N C i) ≠ Nat.card (chain L N C (i+1)) := fun h =>
        he (AddSubgroup.eq_of_le_of_card_ge hle h.symm.le)
      have h3 : a < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rw [← ha,← hb]; omega)
      calc p^(i+1) * Nat.card C = p * (p^i * Nat.card C) := by ring
        _ ≤ p * p^a := Nat.mul_le_mul_left _ (ha ▸ h)
        _ = p^(a+1) := by ring
        _ ≤ Nat.card (chain L N C (i+1)) := by rw [hb]; exact Nat.pow_le_pow_right hp.pos h3
  rcases grow r with h|h
  · exact h
  · exact AddSubgroup.eq_of_le_of_card_ge (chain_le _) (hr ▸ h)

/-- Nilpotency forces strict growth. -/
lemma nil_strict (h : LeftNil L) (hN : ∀ a x, x ∈ N → L a x ∈ N) (i : ℕ)
    (he : chain L N C i = chain L N C (i+1)) : chain L N C i = N := by
  obtain ⟨k,hk⟩ := h
  have step (j : ℕ) : chain L N C (i+j) = chain L N C i := by
    induction j with
    | zero => rfl
    | succ j ih =>
      apply le_antisymm
      · intro x hx
        rw [he,chain_succ hN hx.1]
        intro a
        rw [← ih]
        exact (chain_succ hN hx.1).mp hx a
      · intro x hx
        have hx' := hx
        rw [he] at hx'
        rw [← add_assoc,chain_succ hN hx.1]
        intro a
        rw [ih]
        exact (chain_succ hN hx.1).mp hx' a
  rw [← step k]
  refine le_antisymm (chain_le _) fun x hx => ⟨hx,fun w hw => ?_⟩
  have e : w = w.take i ++ w.drop i := (List.take_append_drop _ _).symm
  rw [e,word_append,Module.End.mul_apply,hk (w.drop i) x (by rw [List.length_drop]; omega),map_zero]
  exact C.zero_mem

/-- If `A` has order `p^n` and the maps `L a` are nilpotent, all words of length `n` vanish. -/
theorem LeftNil.length (h : LeftNil L) (hp : p.Prime) (hA : Nat.card A = p^n) (w : List A) (x : A)
    (hw : w.length = n) : word L w x = 0 := by
  have hfull := chain_full (L:=L) (N:=⊤) (C:=⊥) (r:=n) hp hA bot_le
    (fun a x hx => by rw [AddSubgroup.mem_bot] at *; rw [hx,map_zero])
    (nil_strict h fun _ _ _ => trivial) (by simp [hA])
  have : x ∈ chain L ⊤ ⊥ n := by rw [hfull]; trivial
  simpa using this.2 w hw

/-- The subgroups `pA` and `A[p]`. -/
def mulP (A : Type*) [AddCommGroup A] (p : ℕ) : A →+ A := nsmulAddMonoidHom p

theorem bounds_and_kill (hp : p.Prime) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (h : LeftNil L) : Bounds p (r+1) L ∧
      ∀ w : List A, w.length = r → ∀ x, p • x = 0 → word L w x = 0 := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  let φ := mulP A p
  have hker : Nat.card φ.ker = p^r := hr
  have hindex : Nat.card φ.range * Nat.card φ.ker = Nat.card A := by
    rw [← AddSubgroup.index_ker,mul_comm]; exact φ.ker.card_mul_index
  have hstab (a : A) (x : A) (hx : x ∈ φ.range) : L a x ∈ φ.range := by
    obtain ⟨y,rfl⟩ := hx; exact ⟨L a y,(map_nsmul (L a) p y).symm⟩
  have hstab' (a : A) (x : A) (hx : x ∈ φ.ker) : L a x ∈ φ.ker := by
    change p • L a x = 0
    rw [← map_nsmul,show p • x = 0 from hx,map_zero]
  have h1 := chain_full (L:=L) (N:=⊤) (C:=φ.range) (r:=r) hp hA le_top hstab
    (nil_strict h fun _ _ _ => trivial) (by
      rw [← hker,mul_comm,hindex]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv)
  have h2 := chain_full (L:=L) (N:=φ.ker) (C:=⊥) (r:=r) hp hA bot_le
    (fun a x hx => by rw [AddSubgroup.mem_bot] at *; rw [hx,map_zero])
    (nil_strict h hstab') (by rw [hker]; simp)
  refine And.intro ?_ (fun w hw x hx => ?_)
  case refine_2 =>
    have : x ∈ chain L φ.ker ⊥ r := by rw [h2]; exact hx
    exact this.2 w hw
  rw [bounds_iff (Nat.succ_pos r)]
  constructor
  · intro w x hw
    have : x ∈ chain L ⊤ φ.range r := by rw [h1]; trivial
    exact this.2 w (by omega)
  · intro w x hw hx
    obtain ⟨a,v,rfl⟩ : ∃ a v, w = a :: v := List.exists_cons_of_length_eq_add_one hw
    have : x ∈ chain L φ.ker ⊥ r := by rw [h2]; exact hx
    have := this.2 v (by simpa using hw)
    rw [AddSubgroup.mem_bot] at this
    rw [word_cons,Module.End.mul_apply,this,map_zero]

theorem bounds_of_nil (hp : p.Prime) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (h : LeftNil L) : Bounds p (r+1) L :=
  (bounds_and_kill hp hA hr h).1

/-- Conversely the bounds imply nilpotency. -/
theorem Bounds.nil {m : ℕ} (hm : 1 ≤ m) (hA : ∀ x : A, p^n • x = 0) (h : Bounds p m L) : LeftNil L := by
  rw [bounds_iff hm] at h
  refine ⟨m*n,?_⟩
  have key (k : ℕ) : ∀ (w : List A) (x : A), w.length = m*k → p^k • x = 0 → word L w x = 0 := by
    induction k with
    | zero => intro w x _ hx; simp at hx; rw [hx,map_zero]
    | succ k ih =>
      intro w x hw hx
      rw [Nat.mul_succ] at hw
      have e : w = w.take m ++ w.drop m := (List.take_append_drop _ _).symm
      rw [e,word_append,Module.End.mul_apply]
      refine h.2 _ _ (by rw [List.length_take]; omega) ?_
      rw [← map_nsmul]
      exact ih _ _ (by rw [List.length_drop]; omega) (by rw [← mul_smul,← pow_succ]; exact hx)
  exact fun w x hw => key n w x hw (hA x)

/-! ## Left braces of prime power order -/

section brace
variable {op : A → A → A} (B : IsBrace op)

/-- The additive map `λ_a : x ↦ x + a * x`. -/
def lamHom (a : A) : A →+ A := AddMonoidHom.id A + (B.star a).toAddMonoidHom
lemma lamHom_apply (a x : A) : lamHom B a x = op a x - a := by
  change x + (op a x - a - x) = _; abel
lemma lamHom_zero (x : A) : lamHom B 0 x = x := by rw [lamHom_apply,B.idL,sub_zero]
lemma lamHom_mul (a b x : A) : lamHom B (op a b) x = lamHom B a (lamHom B b x) := by
  have h := B.brace a (op b x - b) b
  rw [sub_add_cancel] at h
  rw [lamHom_apply,lamHom_apply,lamHom_apply,B.assoc,h]; abel

/-- The action on the quotient by an invariant subgroup. -/
def quotAct (K : AddSubgroup A) (hK : ∀ a x, x ∈ K → B.star a x ∈ K) : MulAction (Circ B) (A ⧸ K) where
  smul a := QuotientAddGroup.map K K (lamHom B a) fun x hx => K.add_mem hx (hK a x hx)
  one_smul q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => exact congrArg (fun y : A => (y : A ⧸ K)) (lamHom_zero B x)
  mul_smul a b q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => exact congrArg (fun y : A => (y : A ⧸ K)) (lamHom_mul B a b x)

/-- A left brace of prime power order is left nilpotent. -/
theorem brace_nil (hp : p.Prime) (hA : Nat.card A = p^n) : LeftNil B.star := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  haveI : Fact p.Prime := ⟨hp⟩
  have hG : IsPGroup p (Circ B) := IsPGroup.of_card (n:=n) hA
  have hfull := chain_full (L:=B.star) (N:=⊤) (C:=⊥) (r:=n) hp hA bot_le
    (fun a x hx => by rw [AddSubgroup.mem_bot] at *; rw [hx,map_zero]) ?_ (by simp [hA])
  · refine ⟨n,fun w x hw => ?_⟩
    have : x ∈ chain B.star ⊤ ⊥ n := by rw [hfull]; trivial
    simpa using this.2 w hw
  intro i he
  by_contra hne
  let K := chain B.star ⊤ ⊥ i
  have hK (a x : A) (hx : x ∈ K) : B.star a x ∈ K := by
    have hx' : x ∈ chain B.star ⊤ ⊥ (i+1) := by rw [← he]; exact hx
    exact (chain_succ (N:=⊤) (fun _ _ _ => AddSubgroup.mem_top _) hx.1).mp hx' a
  letI := quotAct B K hK
  have hcard : p ∣ Nat.card (A ⧸ K) := by
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (hA ▸ K.card_quotient_dvd_card)
    rcases Nat.eq_zero_or_pos k with rfl|hk0
    · exact absurd (AddSubgroup.index_eq_one.mp (by rw [AddSubgroup.index,hk,pow_zero])) hne
    · rw [hk]; exact dvd_pow_self _ hk0.ne'
  have h0 : (0 : A ⧸ K) ∈ MulAction.fixedPoints (Circ B) (A ⧸ K) := fun a =>
    map_zero (QuotientAddGroup.map K K (lamHom B a) _)
  obtain ⟨q,hq,hq0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point (A ⧸ K) hcard h0
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  apply hq0.symm
  rw [QuotientAddGroup.eq_zero_iff]
  have : x ∈ chain B.star ⊤ ⊥ (i+1) := by
    rw [chain_succ (N:=⊤) (fun _ _ _ => AddSubgroup.mem_top _) (AddSubgroup.mem_top _)]
    intro a
    have h1 : ((x + B.star a x : A) : A ⧸ K) = (x : A ⧸ K) := hq a
    rw [QuotientAddGroup.mk_add,add_eq_left,QuotientAddGroup.eq_zero_iff] at h1
    exact h1
  rw [← he] at this; exact this
end brace

lemma rank_capacity (hp : p.Prime) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (hrp : 3*r+1 ≤ p) :
    Capacity A p (r+1) (n+1) := by
  by_cases h : 3*(r+1) ≤ p+1
  · exact .inl h
  have := hp.two_le
  refine .inr ⟨by omega,by omega,exponent hA hp.pos,fun L hb w hw => ?_,.inl (by omega)⟩
  exact (bounds_and_kill hp hA hr (Bounds.nil (Nat.succ_pos r) (exponent hA hp.pos) hb)).2 w (by omega)

lemma rank_base (hp : p.Prime) (h2 : 2 < p) (hA : Nat.card A = p^n)
    (hrp : 3*r+1 ≤ p) : Base A p (r+1) (n+1) := by
  have h4 : p ≠ 4 := fun h => absurd (h ▸ hp : Nat.Prime 4) (by decide)
  exact ⟨hp,Nat.succ_pos r,by omega,fun x => by rw [pow_succ',mul_smul,exponent hA hp.pos,smul_zero]⟩

/-- **Small rank.** Let `p` be an odd prime, let `A` be a finite abelian `p`-group with `|A[p]| = p^r` and
`3r ≤ p-1`. The group of flows is a bijection from the left nilpotent pre-Lie ring structures on
`A` onto the left brace structures on `A`. -/
def rankCorrespondence (hp : p.Prime) (h2 : 2 < p) (hA : Nat.card A = p^n)
    (hr : Nat.card {x : A // p • x = 0} = p^r) (hrp : 3*r+1 ≤ p) :
    {P : Product A // LeftNil P.L} ≃ {op : A → A → A // IsBrace op} :=
  haveI : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  let N := rank_base hp h2 hA hrp
  (Equiv.subtypeEquivRight fun P => ⟨bounds_of_nil hp hA hr,Bounds.nil (Nat.succ_pos r) N.exponent⟩).trans
    ((correspondenceOf N (rank_capacity hp hA hr hrp)).trans (Equiv.subtypeEquivRight fun op =>
      ⟨fun ⟨B,_⟩ => B,fun B => ⟨B,bounds_of_nil hp hA hr (brace_nil B hp hA)⟩⟩))

end
end Flow
