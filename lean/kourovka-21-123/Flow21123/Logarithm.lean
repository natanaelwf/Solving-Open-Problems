import Flow21123.Group

/-!
# The pre-Lie ring of a left brace

Let `(A,+,∘)` be a finite left brace of exponent `p^n` whose maps `x ↦ a * x` satisfy
`Bounds p m`. The logarithms of the affine operators of `∘` are again affine operators, their
translation parts run through `A` once, and their linear parts are the left multiplications of a
pre-Lie ring.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ} {op : A → A → A}

structure LogInput (B : IsBrace op) (p m n : ℕ) : Prop extends Base A p m n where
  finite : Finite A
  bounds : Bounds p m B.star

namespace LogInput
variable {B : IsBrace op} (D : LogInput B p m n)

lemma base (D : LogInput B p m n) : Base (Space A p n) p m n := D.toBase.space
lemma ne (D : LogInput B p m n) : NeZero (p^n) := ⟨pow_ne_zero _ D.prime.ne_zero⟩

/-- `(c,x) ↦ (c, c a + λ_a x)`. -/
def ρ (D : LogInput B p m n) : Circ B →* EndZ (Space A p n) where
  toFun a := 1 + aff D.exponent a (B.star a)
  map_one' := by
    haveI := D.ne
    refine space_ext ?_ fun x => ?_
    · rw [LinearMap.add_apply,aff_pt]
      exact add_zero (pt A p n)
    · rw [LinearMap.add_apply,aff_vec,B.star_apply]
      change (0,x) + ((0,op 0 x - 0 - x) : Space A p n) = (0,x)
      rw [B.idL]; ext <;> simp
  map_mul' a b := by
    haveI := D.ne
    have e (x : A) : B.star (op a b) x = B.star a x + B.star b x + B.star a (B.star b x) := by
      have h1 := B.op_eq (op a b) x
      have h2 := B.op_eq a (op b x)
      rw [B.op_eq b x,map_add,map_add] at h2
      have h3 := B.op_eq a b
      rw [B.assoc,B.op_eq b x,h2] at h1
      linear_combination (norm:=abel) -h1 - h3
    change 1 + aff D.exponent (op a b) (B.star (op a b)) = _
    refine space_ext ?_ fun x => ?_
    · simp only [LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,aff_pt,map_add,aff_vec]
      rw [B.op_eq a b]
      exact Prod.ext (by simp [pt]) (by simp [pt,add_assoc])
    · simp only [LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,aff_vec,map_add,e]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add,add_assoc]

/-- The affine operator with translation part `a` and linear part `x ↦ a * x`. -/
def T (D : LogInput B p m n) (a : A) : EndZ (Space A p n) := aff D.exponent a (B.star a)
lemma ρ_sub (a : A) : D.ρ a - 1 = D.T a := add_sub_cancel_left _ _
lemma ρ_eq (a : A) : D.ρ a = 1 + D.T a := rfl
@[simp] lemma T_pt (a : A) : D.T a (pt A p n) = (0,a) := aff_pt _ _ _
@[simp] lemma T_vec (a x : A) : D.T a (0,x) = (0,B.star a x) := aff_vec _ _ _ _
lemma smallSet (D : LogInput B p m n) : SmallSet p m (Set.range fun g => D.ρ g - 1) := by
  have h := affine_small D.exponent D.prime.pos D.pos D.bounds
  have e : (fun g : Circ B => D.ρ g - 1) = fun a : A => aff D.exponent a (B.star a) :=
    funext fun a => add_sub_cancel_left _ _
  rw [e]; exact h
lemma small (a : A) : Small p m (D.T a) :=
  D.ρ_sub a ▸ Base.small_of_eval (D.base.eval_letter D.smallSet (fun g => D.ρ g - 1) (fun g => ⟨g,rfl⟩) a)

/-- The logarithm of the operator of `a`. -/
def ℓ (D : LogInput B p m n) (a : A) : EndZ (Space A p n) := D.base.logV (D.T a)
lemma ℓ_eq (a : A) : GroupFamily.lg D.base D.ρ a = D.ℓ a := by rw [GroupFamily.lg,ρ_sub]; rfl
lemma Exp_ℓ (a : A) : D.base.Exp (D.ℓ a) = D.ρ a := D.base.Exp_log (D.small a)
lemma small_ℓ (a : A) : Small p m (D.ℓ a) := D.base.small_log (D.small a)
lemma ℓ_fst (a : A) (x : Space A p n) : (D.ℓ a x).1 = 0 := by
  obtain ⟨Z,-,h⟩ := D.base.log_factor (D.small a)
  rw [ℓ,h]; rfl

/-! ### Roots in the multiplicative group -/

/-- If `a ∈ p^s A`, then `a` is a `p^s`-th power. The proof counts: the map
`p^s y ↦ y^{∘p^s}` of `p^s A` to itself is injective. -/
lemma power (D : LogInput B p m n) (g : Circ B) (s : ℕ)
    (h : ∃ y : A, p^s • y = g) : ∃ k : Circ B, D.ρ g = D.ρ k ^ p^s := by
  haveI := D.ne
  haveI := D.finite
  have hB := D.base
  let K := p^s
  let pw : A → A := fun y => (((D.ρ y)^K) (pt A p n)).2
  have hpow (y : A) : D.ρ y ^ K = hB.Exp (K • D.ℓ y) := by
    rw [hB.Exp_nsmul (D.small_ℓ y),Exp_ℓ]
  have hpt (y : A) : (D.ρ y ^ K) (pt A p n) = (1,pw y) := by
    refine Prod.ext ?_ rfl
    rw [← map_pow]; exact add_zero _
  have hmem (y : A) : ∃ z, p^s • z = pw y := by
    obtain ⟨Z,hZ,-⟩ := hB.plus_factor (hB.small_nsmul (D.small_ℓ y) K)
    refine ⟨(Z (D.ℓ y (pt A p n))).2,?_⟩
    have : (D.ρ y ^ K) (pt A p n) = pt A p n + K • Z (D.ℓ y (pt A p n)) := by
      rw [hpow,Base.Exp,LinearMap.add_apply,hZ,Module.End.mul_apply,LinearMap.smul_apply,map_nsmul]; rfl
    have h2 := congrArg Prod.snd this
    rw [Prod.snd_add] at h2
    exact (h2.trans (zero_add _)).symm
  have hinj (y z : A) (e : pw y = pw z) : p^s • y = p^s • z := by
    have h1 : D.ρ ((show Circ B from y)^K) (pt A p n) = D.ρ ((show Circ B from z)^K) (pt A p n) := by
      rw [map_pow,map_pow]; exact (hpt y).trans (e ▸ (hpt z).symm)
    have h2 : ((show Circ B from y)^K) = ((show Circ B from z)^K) := by
      rw [ρ_eq,ρ_eq,LinearMap.add_apply,LinearMap.add_apply,T_pt,T_pt] at h1
      exact congrArg Prod.snd (add_left_cancel h1)
    have h3 : hB.Exp (K • D.ℓ y) = hB.Exp (K • D.ℓ z) := by
      rw [← hpow,← hpow]
      have := congrArg D.ρ h2
      rwa [map_pow,map_pow] at this
    have h4 : K • D.ℓ y = K • D.ℓ z := by
      rw [← hB.log_Exp (hB.small_nsmul (D.small_ℓ y) K),← hB.log_Exp (hB.small_nsmul (D.small_ℓ z) K),h3]
    -- multiplication by `K` intertwines the two one-letter systems
    have h5 := hB.plus_intertwine hB (F:=(nsmulAddMonoidHom K : Space A p n →+ _)) (D.small_ℓ y)
      (D.small_ℓ z) (fun x => by
        change K • D.ℓ y x = D.ℓ z (K • x)
        rw [map_nsmul]; exact LinearMap.congr_fun h4 x) (pt A p n)
    change K • hB.plusV (D.ℓ y) (pt A p n) = hB.plusV (D.ℓ z) (K • pt A p n) at h5
    rw [map_nsmul,ℓ,ℓ,hB.plus_log (D.small y),hB.plus_log (D.small z),T_pt,T_pt] at h5
    exact congrArg Prod.snd h5
  -- a self-map of the finite set `p^s A`
  let R := {t : A // ∃ y, p^s • y = t}
  let c : R → A := fun t => t.2.choose
  have hc (t : R) : p^s • c t = t.1 := t.2.choose_spec
  let ψ : R → R := fun t => ⟨pw (c t),hmem _⟩
  have hψ : Function.Injective ψ := fun t t' e => Subtype.ext (by
    rw [← hc t,← hc t']; exact hinj _ _ (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := h
  obtain ⟨t,ht⟩ := Finite.injective_iff_surjective.mp hψ ⟨g,y,hy⟩
  refine ⟨c t,?_⟩
  have e : ((show Circ B from c t)^K) = g := by
    have h1 := (hpt (c t)).symm
    rw [← map_pow,ρ_eq,LinearMap.add_apply,T_pt] at h1
    have h2 := congrArg Prod.snd h1
    rw [Prod.snd_add] at h2
    exact ((h2.trans (zero_add _)).symm.trans (congrArg Subtype.val ht))
  rw [← map_pow,e]

lemma root (g : Circ B) (s : ℕ) (h : ∀ x, ∃ y, p^s • y = (D.ρ g - 1) x) :
    ∃ k : Circ B, D.ρ g = D.ρ k ^ p^s := by
  obtain ⟨y,hy⟩ := h (pt A p n)
  rw [ρ_sub,T_pt] at hy
  exact D.power g s ⟨y.2,congrArg Prod.snd hy⟩

theorem family (D : LogInput B p m n) : GroupFamily p m D.ρ := ⟨D.smallSet,D.root⟩

def Log (D : LogInput B p m n) (a : A) : A := (D.ℓ a (pt A p n)).2
lemma ℓ_pt (a : A) : D.ℓ a (pt A p n) = (0,D.Log a) := Prod.ext (D.ℓ_fst _ _) rfl

end LogInput

structure BraceSetup (B : IsBrace op) (p m n : ℕ) : Prop extends Base A p m n where
  room : Capacity A p m n
  finite : Finite A
  bounds : Bounds p m B.star

namespace BraceSetup
variable {B : IsBrace op} (D : BraceSetup B p m n)

def input (D : BraceSetup B p m n) : LogInput B p m n := ⟨D.toBase,D.finite,D.bounds⟩

lemma base (D : BraceSetup B p m n) : Base (Space A p n) p m n := D.toBase.space
lemma ne (D : BraceSetup B p m n) : NeZero (p^n) := ⟨pow_ne_zero _ D.prime.ne_zero⟩

/-- `(c,x) ↦ (c, c a + λ_a x)`. -/
def ρ (D : BraceSetup B p m n) : Circ B →* EndZ (Space A p n) := D.input.ρ

/-- The affine operator with translation part `a` and linear part `x ↦ a * x`. -/
def T (D : BraceSetup B p m n) (a : A) : EndZ (Space A p n) := aff D.exponent a (B.star a)
lemma ρ_sub (a : A) : D.ρ a - 1 = D.T a := add_sub_cancel_left _ _
lemma ρ_eq (a : A) : D.ρ a = 1 + D.T a := rfl
@[simp] lemma T_pt (a : A) : D.T a (pt A p n) = (0,a) := aff_pt _ _ _
@[simp] lemma T_vec (a x : A) : D.T a (0,x) = (0,B.star a x) := aff_vec _ _ _ _
lemma smallSet (D : BraceSetup B p m n) : SmallSet p m (Set.range fun g => D.ρ g - 1) := by
  have h := affine_small D.exponent D.prime.pos D.pos D.bounds
  have e : (fun g : Circ B => D.ρ g - 1) = fun a : A => aff D.exponent a (B.star a) :=
    funext fun a => add_sub_cancel_left _ _
  rw [e]; exact h
lemma small (a : A) : Small p m (D.T a) :=
  D.ρ_sub a ▸ Base.small_of_eval (D.base.eval_letter D.smallSet (fun g => D.ρ g - 1) (fun g => ⟨g,rfl⟩) a)

/-- The logarithm of the operator of `a`. -/
def ℓ (D : BraceSetup B p m n) (a : A) : EndZ (Space A p n) := D.base.logV (D.T a)
lemma ℓ_eq (a : A) : GroupFamily.lg D.base D.ρ a = D.ℓ a := by rw [GroupFamily.lg,ρ_sub]; rfl
lemma Exp_ℓ (a : A) : D.base.Exp (D.ℓ a) = D.ρ a := D.base.Exp_log (D.small a)
lemma small_ℓ (a : A) : Small p m (D.ℓ a) := D.base.small_log (D.small a)
lemma ℓ_fst (a : A) (x : Space A p n) : (D.ℓ a x).1 = 0 := by
  obtain ⟨Z,-,h⟩ := D.base.log_factor (D.small a)
  rw [ℓ,h]; rfl

/-! ### Roots in the multiplicative group -/

/-- If `ρ a - 1` has values in `p^s M`, then `a` is a `p^s`-th power. The proof counts: the map
`p^s y ↦ y^{∘p^s}` of `p^s A` to itself is injective. -/
lemma root (D : BraceSetup B p m n) (g : Circ B) (s : ℕ)
    (h : ∀ x, ∃ y, p^s • y = (D.ρ g - 1) x) : ∃ k : Circ B, D.ρ g = D.ρ k ^ p^s :=
  D.input.root g s h

theorem family (D : BraceSetup B p m n) : GroupFamily p m D.ρ := ⟨D.smallSet,D.root⟩

lemma roomLog (D : BraceSetup B p m n) : (D.family.sys D.base).Fits := by
  rcases D.room.affine D.exponent D.prime.pos D.two D.bounds with h|⟨t,hL,hf⟩
  · exact .inl (.inl h)
  have e (g : Circ B) : (D.family.sys0 D.base).Eval 1
      (logP (top m n) (X g)) (GroupFamily.lg D.base D.ρ g) :=
    D.base.eval_log (D.base.eval_letter D.smallSet (fun g => D.ρ g - 1) (fun g => ⟨g,rfl⟩) g)
  have hE : (D.family.sys D.base).Early := by
    intro w hw x hx
    refine (System.eval_lift e w).annihilate ?_
    intro v hv
    change FreeMonoid.lift (fun g => D.ρ g - 1) v x = _
    rw [FreeMonoid.lift_apply]
    exact hL _ (by
      simp only [List.mem_map]
      rintro _ ⟨i,_,rfl⟩
      exact ⟨i,(D.ρ_sub i).symm⟩) (by rw [List.length_map]; change len v+1 = _; omega) x hx
  rcases hf with h|h
  · exact .inl (.inr ⟨h,t,hE⟩)
  refine .inr ⟨hE,fun w hw x => (System.eval_lift e w).annihilate ?_⟩
  intro v hv
  change FreeMonoid.lift (fun g => D.ρ g - 1) v x = _
  rw [FreeMonoid.lift_apply]
  exact h _ (by
    simp only [List.mem_map]
    rintro _ ⟨i,_,rfl⟩
    exact ⟨i,(D.ρ_sub i).symm⟩) (by rw [List.length_map]; change p+1 ≤ len v + m; omega) x

/-! ### The pre-Lie product -/

/-- The translation part of the logarithm. -/
def Log (D : BraceSetup B p m n) (a : A) : A := (D.ℓ a (pt A p n)).2
lemma ℓ_pt (a : A) : D.ℓ a (pt A p n) = (0,D.Log a) := Prod.ext (D.ℓ_fst _ _) rfl

lemma ℓ_add (a b : A) : ∃ c, D.ℓ c = D.ℓ a + D.ℓ b := by
  obtain ⟨c,hc⟩ := D.family.lg_add D.base (.inl D.roomLog) a b
  exact ⟨c,by rwa [ℓ_eq,ℓ_eq,ℓ_eq] at hc⟩
lemma ℓ_br (a b : A) : ∃ c, D.ℓ c = br (D.ℓ a) (D.ℓ b) := by
  obtain ⟨c,hc⟩ := D.family.lg_br D.base (.inl D.roomLog) a b
  exact ⟨c,by rwa [ℓ_eq,ℓ_eq,ℓ_eq] at hc⟩
lemma ℓ_neg (a : A) : ∃ c, D.ℓ c = -D.ℓ a := by
  have := D.family.lg_neg D.base a
  rw [ℓ_eq] at this
  exact ⟨_,this.trans (congrArg Neg.neg (D.ℓ_eq a))⟩
lemma ℓ_zero {a : A} (h : D.Log a = 0) : a = 0 := by
  have h1 : D.ℓ a (pt A p n) = 0 := by rw [ℓ_pt,h]; rfl
  rw [ℓ,D.base.log_eq_zero (D.small a),T_pt] at h1
  exact congrArg Prod.snd h1
lemma ℓ_inj {a b : A} (h : D.ℓ a = D.ℓ b) : a = b := by
  have h1 : D.ρ a = D.ρ b := by rw [← Exp_ℓ,← Exp_ℓ,h]
  have h2 := LinearMap.congr_fun h1 (pt A p n)
  rw [ρ_eq,ρ_eq,LinearMap.add_apply,LinearMap.add_apply,T_pt,T_pt] at h2
  exact congrArg Prod.snd (add_left_cancel h2)
lemma ℓ_of_zero : D.ℓ 0 = 0 := by
  have : D.T 0 = 0 := by rw [← ρ_sub]; exact sub_eq_zero.mpr (map_one D.ρ)
  rw [ℓ,this,D.base.log_zero]

lemma Log_inj : Function.Injective D.Log := by
  intro a b h
  obtain ⟨c,hc⟩ := D.ℓ_neg b
  obtain ⟨d,hd⟩ := D.ℓ_add a c
  have h1 : D.Log d = 0 := by
    have := congrArg (fun T : EndZ (Space A p n) => (T (pt A p n)).2) hd
    dsimp only at this
    rw [hc,LinearMap.add_apply,LinearMap.neg_apply,ℓ_pt,ℓ_pt,ℓ_pt,h] at this
    simpa using this
  rw [D.ℓ_zero h1,ℓ_of_zero,hc] at hd
  exact D.ℓ_inj (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hd.symm))
lemma Log_bij : Function.Bijective D.Log := by
  haveI := D.finite
  exact Finite.injective_iff_bijective.mp D.Log_inj

/-- The inverse of `Log`. -/
def G (D : BraceSetup B p m n) : A → A := Function.invFun D.Log
lemma Log_G (a : A) : D.Log (D.G a) = a := Function.rightInverse_invFun D.Log_bij.2 a
lemma G_Log (a : A) : D.G (D.Log a) = a := Function.leftInverse_invFun D.Log_inj a

/-- The logarithm whose translation part is `a`. -/
def M (D : BraceSetup B p m n) (a : A) : EndZ (Space A p n) := D.ℓ (D.G a)
lemma M_pt (a : A) : D.M a (pt A p n) = (0,a) := by rw [M,ℓ_pt,Log_G]
lemma M_of {c a : A} (h : D.ℓ c (pt A p n) = (0,a)) : D.M a = D.ℓ c := by
  rw [ℓ_pt] at h
  rw [M,← show D.Log c = a from congrArg Prod.snd h,G_Log]
lemma M_add (a b : A) : D.M (a+b) = D.M a + D.M b := by
  obtain ⟨c,hc⟩ := D.ℓ_add (D.G a) (D.G b)
  rw [D.M_of (c:=c),hc]; · rfl
  rw [hc]
  change D.M a _ + D.M b _ = _
  rw [M_pt,M_pt]; ext <;> simp

/-- The linear part of the logarithm. -/
def lin (D : BraceSetup B p m n) (a : A) : Module.End ℤ A :=
  (AddMonoidHom.mk' (fun x => (D.M a (0,x)).2) fun x y => by
    dsimp only
    rw [show ((0,x+y) : Space A p n) = (0,x)+(0,y) by simp,map_add,Prod.snd_add]).toIntLinearMap
lemma M_vec (a x : A) : D.M a (0,x) = (0,D.lin a x) := Prod.ext (D.ℓ_fst _ _) rfl
lemma M_eq (a : A) : D.M a = aff D.exponent a (D.lin a) := by
  haveI := D.ne
  exact space_ext (by rw [M_pt,aff_pt]) fun x => by rw [M_vec,aff_vec]

/-- **The pre-Lie ring of the brace.** -/
def product (D : BraceSetup B p m n) : Product A where
  L := AddMonoidHom.mk' D.lin fun a b => by
    ext x
    have := congrArg (fun T : EndZ (Space A p n) => (T (0,x)).2) (D.M_add a b)
    simpa [LinearMap.add_apply,M_vec] using this
  lie a b := by
    obtain ⟨c,hc⟩ := D.ℓ_br (D.G a) (D.G b)
    have h : D.M (D.lin a b - D.lin b a) = br (D.M a) (D.M b) := by
      rw [D.M_of (c:=c),hc]; · rfl
      rw [hc]
      change D.M a (D.M b (pt A p n)) - D.M b (D.M a (pt A p n)) = _
      rw [M_pt,M_pt,M_vec,M_vec]; ext <;> simp
    ext x
    have := congrArg (fun T : EndZ (Space A p n) => (T (0,x)).2) h
    change (D.M _ (0,x)).2 = (D.M a (D.M b (0,x)) - D.M b (D.M a (0,x))).2 at this
    rw [M_vec,M_vec,M_vec,M_vec,M_vec] at this
    simpa using this
lemma product_L (a : A) : D.product.L a = D.lin a := rfl

/-- The product satisfies the same bounds. -/
theorem product_bounds (D : BraceSetup B p m n) : Bounds p m D.product.L := by
  refine bounds_of_small D.exponent (n:=n) D.pos ?_
  let S := D.family.sys D.base
  have hS (a : A) : S.L (D.G a) = aff D.exponent a (D.product.L a) := by
    rw [product_L,← M_eq]
    exact (D.family.sys_L D.base _).trans (D.ℓ_eq _)
  have lift (l : List (EndZ (Space A p n)))
      (hl : ∀ U ∈ l, U ∈ Set.range fun a => aff D.exponent a (D.product.L a)) :
      ∃ w : FreeMonoid (Circ B), len w = l.length ∧ S.E w = l.prod := by
    induction l with
    | nil => exact ⟨1,rfl,map_one _⟩
    | cons U l ih =>
      obtain ⟨w,h1,h2⟩ := ih fun V hV => hl V (List.mem_cons_of_mem _ hV)
      obtain ⟨a,ha⟩ := hl U List.mem_cons_self
      refine ⟨(FreeMonoid.of (D.G a) : FreeMonoid (Circ B))*w,by rw [len_mul,h1,len_letter,List.length_cons]; omega,?_⟩
      rw [map_mul,h2,List.prod_cons,← ha]
      exact congrArg (· * l.prod) (hS a)
  constructor
  · intro l hl hlen x
    obtain ⟨w,h1,h2⟩ := lift l hl
    rw [← h2]; exact S.image w (by omega) x
  · intro l hl hlen x hx
    obtain ⟨w,h1,h2⟩ := lift l hl
    rw [← h2]; exact S.kill w (by omega) x hx

theorem setup (D : BraceSetup B p m n) : Setup D.product p m n := { D.toBase with bounds := D.product_bounds, room := D.room }

end BraceSetup
end
end Flow
