import Flow21123.Logarithm

/-!
# The correspondence

The group of flows and the logarithm are mutually inverse. Both constructions are compatible
with additive maps, so they give an isomorphism between the category of finite pre-Lie rings with
`Bounds p m` and the category of finite left braces with `Bounds p m`, which is the identity on
additive groups.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

namespace Setup
open Defined
variable {P : Product A} (D : Setup P p m n)

/-- The multiplications of the brace satisfy the same bounds. -/
theorem star_bounds (D : Setup P p m n) : Bounds p m D.brace.star := by
  haveI := D.ne
  refine bounds_of_small D.exponent (n:=n) D.pos ?_
  have hS (a : A) : aff D.exponent a (D.brace.star a) = D.base.plusV (D.Λ (D.Ω a)) := by
    have h : D.base.plusV (D.Λ (D.Ω a)) = D.Φ a - 1 := by rw [Φ,H,Base.Exp,add_sub_cancel_left]
    rw [h]
    refine space_ext ?_ fun x => ?_
    · rw [aff_pt,LinearMap.sub_apply,Φ_pt]
      exact Prod.ext (by simp [pt]) (by simp [pt])
    · rw [aff_vec,LinearMap.sub_apply,Φ_vec,Module.End.one_apply,IsBrace.star_apply]
      exact Prod.ext (by simp) (by simp)
  have ev (a : A) : D.S.Eval 1 (plusP (top m n) (X (D.Ω a))) (aff D.exponent a (D.brace.star a)) := by
    rw [hS]; exact D.base.eval_plus (D.eval_X _)
  let S := D.S.derive (fun a : A => plusP (top m n) (X (D.Ω a))) _ ev
  have lift (l : List (EndZ (Space A p n)))
      (hl : ∀ U ∈ l, U ∈ Set.range fun a => aff D.exponent a (D.brace.star a)) :
      ∃ w : FreeMonoid A, len w = l.length ∧ S.E w = l.prod := by
    induction l with
    | nil => exact ⟨1,rfl,map_one _⟩
    | cons U l ih =>
      obtain ⟨w,h1,h2⟩ := ih fun V hV => hl V (List.mem_cons_of_mem _ hV)
      obtain ⟨a,ha⟩ := hl U List.mem_cons_self
      refine ⟨FreeMonoid.of a*w,by rw [len_mul,h1,len_letter,List.length_cons]; omega,?_⟩
      rw [map_mul,h2,List.prod_cons,← ha]
      exact congrArg (· * l.prod) (System.derive_letter ev a)
  constructor
  · intro l hl hlen x
    obtain ⟨w,h1,h2⟩ := lift l hl
    rw [← h2]; exact S.image w (by omega) x
  · intro l hl hlen x hx
    obtain ⟨w,h1,h2⟩ := lift l hl
    rw [← h2]; exact S.kill w (by omega) x hx

theorem braceSetup (D : Setup P p m n) [Finite A] : BraceSetup D.brace p m n :=
  { D.toBase with finite := ‹_›, bounds := D.star_bounds, room := D.room }

lemma T_eq [Finite A] (a : A) : D.braceSetup.T a = D.base.plusV (D.Λ (D.Ω a)) := by
  haveI := D.ne
  have h : D.base.plusV (D.Λ (D.Ω a)) = D.Φ a - 1 := by rw [Φ,H,Base.Exp,add_sub_cancel_left]
  rw [h]
  refine space_ext ?_ fun x => ?_
  · rw [BraceSetup.T_pt,LinearMap.sub_apply,Φ_pt]
    exact Prod.ext (by simp [pt]) (by simp [pt])
  · rw [BraceSetup.T_vec,LinearMap.sub_apply,Φ_vec,Module.End.one_apply,IsBrace.star_apply]
    exact Prod.ext (by simp) (by simp)

/-- The logarithm of the brace operator of `a` is the affine operator of `Ω a`. -/
theorem log_eq [Finite A] (a : A) : D.braceSetup.ℓ a = D.Λ (D.Ω a) := by
  rw [BraceSetup.ℓ,T_eq]; exact D.base.log_plus (D.small _)
theorem Log_eq [Finite A] : D.braceSetup.Log = D.Ω := by
  funext a
  rw [BraceSetup.Log,log_eq,Λ_pt]

/-- **The pre-Lie ring is recovered from its group of flows.** -/
theorem recover [Finite A] : D.braceSetup.product = P := by
  refine Product.ext' fun a b => ?_
  have h : D.braceSetup.M a = D.Λ a := by
    rw [← D.Ω_left a,← D.log_eq (D.W a)]
    refine D.braceSetup.M_of ?_
    rw [log_eq,Λ_pt]
  have := congrArg (fun T : EndZ (Space A p n) => (T (0,b)).2) h
  dsimp only at this
  rwa [BraceSetup.M_vec,Λ_vec] at this

end Setup

namespace BraceSetup
variable {op : A → A → A} {B : IsBrace op} (D : BraceSetup B p m n)

lemma Λ_eq (a : A) : D.setup.Λ a = D.M a := by
  rw [M_eq]; rfl
lemma H_Log (a : A) : D.setup.H (D.Log a) = D.ρ a := by
  rw [Defined.H,Λ_eq,D.M_of (D.ℓ_pt a)]; exact D.Exp_ℓ a
theorem W_Log (a : A) : D.setup.W (D.Log a) = a := by
  rw [Defined.W,H_Log,ρ_eq,LinearMap.add_apply,T_pt]
  exact zero_add a
theorem Ω_eq : D.setup.Ω = D.Log := by
  funext a
  rw [← D.setup.Ω_left (D.Log a),W_Log]

/-- **The brace is recovered as the group of flows of its pre-Lie ring.** -/
theorem recover : D.setup.op = op := by
  funext a b
  have h1 := D.setup.Φ_vec a b
  rw [Setup.Φ,Ω_eq,H_Log,ρ_eq,LinearMap.add_apply,T_vec,Module.End.one_apply] at h1
  have h2 := congrArg Prod.snd h1
  simp only [Prod.snd_add,B.star_apply] at h2
  linear_combination (norm:=abel) -h2

end BraceSetup

/-! ## The bijection -/

/-- Pre-Lie products on `A` satisfying the bounds. -/
def PreLieRings (A : Type*) [AddCommGroup A] (p m : ℕ) := {P : Product A // Bounds p m P.L}
/-- Left brace operations on `A` satisfying the bounds. -/
def Braces (A : Type*) [AddCommGroup A] (p m : ℕ) :=
  {op : A → A → A // ∃ B : IsBrace op, Bounds p m B.star}

/-- **The correspondence.** On a finite abelian group of exponent dividing `p^n`, the group of
flows is a bijection from the pre-Lie products satisfying the bounds onto the left brace
operations satisfying the bounds. -/
def correspondenceOf [Finite A] (N : Base A p m n) (hr : Capacity A p m n) : PreLieRings A p m ≃ Braces A p m where
  toFun P := let D : Setup P.1 p m n := { N with bounds := P.2, room := hr }; ⟨D.op,D.brace,D.star_bounds⟩
  invFun B := let D : BraceSetup B.2.choose p m n :=
      { N with finite := ‹_›, bounds := B.2.choose_spec, room := hr }
    ⟨D.product,D.product_bounds⟩
  left_inv P := by
    let D : Setup P.1 p m n := { N with bounds := P.2, room := hr }
    exact Subtype.ext D.recover
  right_inv B := by
    let D : BraceSetup B.2.choose p m n := { N with finite := ‹_›, bounds := B.2.choose_spec, room := hr }
    exact Subtype.ext D.recover

def correspondence [Finite A] (N : Base A p m n) (hr : 3*m ≤ p+1) : PreLieRings A p m ≃ Braces A p m :=
  correspondenceOf N (.inl hr)

/-! ## Compatibility with additive maps -/

section maps
variable {A' : Type*} [AddCommGroup A'] {n' : ℕ}

lemma Setup.raise {P : Product A} (D : Setup P p m n) {k : ℕ} (hk : n ≤ k) : Setup P p m k where
  prime := D.prime
  pos := D.pos
  two := D.two
  room := D.room.raise hk
  exponent x := by rw [← Nat.sub_add_cancel hk,pow_add,mul_smul,D.exponent,smul_zero]
  bounds := D.bounds

variable {P : Product A} {P' : Product A'}

/-- An additive map between the affine spaces of possibly different exponents. -/
def spaceMap (f : A →+ A') (h : n' ≤ n) : Space A p n →+ Space A' p n' :=
  AddMonoidHom.prodMap (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^n'))).toAddMonoidHom f
@[simp] lemma spaceMap_pt (f : A →+ A') (h : n' ≤ n) :
    spaceMap (p:=p) f h (pt A p n) = pt A' p n' :=
  Prod.ext (map_one (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^n')))) (map_zero f)
@[simp] lemma spaceMap_vec (f : A →+ A') (h : n' ≤ n) (x : A) :
    spaceMap (p:=p) f h (0,x) = (0,f x) := by simp [spaceMap]

lemma Setup.intertwine (D : Setup P p m n) (D' : Setup P' p m n') (h : n' ≤ n) {f : A →+ A'}
    (hf : ∀ a b, f (P.L a b) = P'.L (f a) (f b)) (a : A) :
    f (D.W a) = D'.W (f a) ∧ ∀ b, f (D.V a b) = D'.V (f a) (f b) := by
  haveI := D.ne
  have key (x) : spaceMap f h (D.Λ a x) = D'.Λ (f a) (spaceMap f h x) := by
    rw [space_eq x]
    simp only [map_add,map_nsmul,Defined.Λ_pt,Defined.Λ_vec,spaceMap_pt,spaceMap_vec,hf]
  have e := D.base.plus_intertwine D'.base (D.small a) (D'.small (f a)) key
  have e' (x) : spaceMap f h (D.H a x) = D'.H (f a) (spaceMap f h x) := by
    rw [Defined.H,Defined.H,Base.Exp,Base.Exp,LinearMap.add_apply,LinearMap.add_apply,map_add,e]; rfl
  constructor
  · have := congrArg Prod.snd (e' (pt A p n))
    rw [D.H_pt,spaceMap_pt,D'.H_pt] at this
    exact this
  · intro b
    have := congrArg Prod.snd (e' (0,b))
    rw [D.H_vec,spaceMap_vec,spaceMap_vec,D'.H_vec,map_add] at this
    exact add_left_cancel this

/-- The orbit map and the action do not depend on the chosen exponent, and additive maps
preserving the pre-Lie products preserve them. -/
theorem Setup.natural (D : Setup P p m n) (D' : Setup P' p m n') {f : A →+ A'}
    (hf : ∀ a b, f (P.L a b) = P'.L (f a) (f b)) (a : A) :
    f (D.W a) = D'.W (f a) ∧ ∀ b, f (D.V a b) = D'.V (f a) (f b) := by
  let E := D.raise (Nat.le_add_right n n')
  let E' := D'.raise (Nat.le_add_left n' n)
  have h1 := E.intertwine D (Nat.le_add_right n n') (f:=AddMonoidHom.id A) (fun _ _ => rfl) a
  have h2 := E.intertwine E' le_rfl hf a
  have h3 := E'.intertwine D' (Nat.le_add_left n' n) (f:=AddMonoidHom.id A') (fun _ _ => rfl) (f a)
  simp only [AddMonoidHom.id_apply] at h1 h3
  exact ⟨by rw [← h1.1,h2.1,h3.1],fun b => by rw [← h1.2,h2.2,h3.2]⟩

theorem Setup.natural_Ω (D : Setup P p m n) (D' : Setup P' p m n') {f : A →+ A'}
    (hf : ∀ a b, f (P.L a b) = P'.L (f a) (f b)) (a : A) : f (D.Ω a) = D'.Ω (f a) := by
  apply D'.W_inj
  rw [← (D.natural D' hf _).1,D.Ω_right a,D'.Ω_right]

/-- Pre-Lie homomorphisms are homomorphisms of the groups of flows. -/
theorem Setup.map_op (D : Setup P p m n) (D' : Setup P' p m n') {f : A →+ A'}
    (hf : ∀ a b, f (P.L a b) = P'.L (f a) (f b)) (a b : A) : f (D.op a b) = D'.op (f a) (f b) := by
  simp only [Setup.op,law,map_add,(D.natural D' hf _).2,D.natural_Ω D' hf]

lemma BraceSetup.raise {op : A → A → A} {B : IsBrace op} (D : BraceSetup B p m n) {k : ℕ}
    (hk : n ≤ k) : BraceSetup B p m k where
  prime := D.prime
  pos := D.pos
  two := D.two
  room := D.room.raise hk
  exponent x := by rw [← Nat.sub_add_cancel hk,pow_add,mul_smul,D.exponent,smul_zero]
  finite := D.finite
  bounds := D.bounds

variable {op : A → A → A} {op' : A' → A' → A'} {B : IsBrace op} {B' : IsBrace op'}

lemma BraceSetup.intertwine (D : BraceSetup B p m n) (D' : BraceSetup B' p m n') (h : n' ≤ n)
    {f : A →+ A'} (hf : ∀ a b, f (op a b) = op' (f a) (f b)) (a : A) :
    f (D.Log a) = D'.Log (f a) ∧ ∀ b, f ((D.ℓ a (0,b)).2) = (D'.ℓ (f a) (0,f b)).2 := by
  haveI := D.ne
  have key (x) : spaceMap f h (D.T a x) = D'.T (f a) (spaceMap f h x) := by
    rw [space_eq x]
    simp only [map_add,map_nsmul,T_pt,T_vec,spaceMap_pt,spaceMap_vec,IsBrace.star_apply,map_sub,hf]
  have e := D.base.log_intertwine D'.base (D.small a) (D'.small (f a)) key
  constructor
  · have := congrArg Prod.snd (e (pt A p n))
    rw [spaceMap_pt] at this
    exact this
  · intro b
    have := congrArg Prod.snd (e (0,b))
    rw [spaceMap_vec] at this
    exact this

/-- Homomorphisms of braces are homomorphisms of the attached pre-Lie rings. -/
theorem BraceSetup.map_product (D : BraceSetup B p m n) (D' : BraceSetup B' p m n') {f : A →+ A'}
    (hf : ∀ a b, f (op a b) = op' (f a) (f b)) (a b : A) :
    f (D.product.L a b) = D'.product.L (f a) (f b) := by
  let E := D.raise (Nat.le_add_right n n')
  let E' := D'.raise (Nat.le_add_left n' n)
  have h1 := E.intertwine D (Nat.le_add_right n n') (f:=AddMonoidHom.id A) (fun _ _ => rfl) (D.G a)
  have h2 := E.intertwine E' le_rfl hf (D.G a)
  have h3 := E'.intertwine D' (Nat.le_add_left n' n) (f:=AddMonoidHom.id A') (fun _ _ => rfl)
    (f (D.G a))
  simp only [AddMonoidHom.id_apply] at h1 h3
  have e1 : D'.Log (f (D.G a)) = f a := by rw [← h3.1,← h2.1,h1.1,D.Log_G]
  have e2 : D'.G (f a) = f (D.G a) := by rw [← e1,D'.G_Log]
  change f ((D.ℓ (D.G a) (0,b)).2) = (D'.ℓ (D'.G (f a)) (0,f b)).2
  rw [e2,← h1.2,h2.2,h3.2]

/-- **The correspondence is an isomorphism of categories.** An additive map preserves the pre-Lie
products if and only if it preserves the multiplications of the groups of flows. -/
theorem hom_iff [Finite A] [Finite A'] (D : Setup P p m n) (D' : Setup P' p m n') (f : A →+ A') :
    (∀ a b, f (P.L a b) = P'.L (f a) (f b)) ↔ ∀ a b, f (D.op a b) = D'.op (f a) (f b) := by
  refine ⟨D.map_op D',fun h a b => ?_⟩
  have := D.braceSetup.map_product D'.braceSetup h a b
  rwa [D.recover,D'.recover] at this

end maps
end
end Flow
