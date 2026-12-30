import Flow21123.Affine

/-!
# The group of flows

`Setup P p m n` collects the hypotheses on a pre-Lie ring. The orbit map `W`, the action `V`,
the inverse `Ω` and the resulting left brace are constructed from the exponentials of the affine
operators of left multiplications.
-/

namespace Flow
noncomputable section
open Finset
variable {A : Type*} [AddCommGroup A] {p m n : ℕ}

/-- The hypotheses under which the series are defined: `p` is prime, `1 ≤ m`, `2m ≤ p-1`,
`p^n A = 0`, and the two bounds hold. -/
structure Defined (P : Product A) (p m n : ℕ) : Prop extends Base A p m n where
  bounds : Bounds p m P.L

/-- The hypotheses under which they define a group: `Capacity` includes `3m ≤ p+1`. -/
structure Setup (P : Product A) (p m n : ℕ) : Prop extends Defined P p m n where
  room : Capacity A p m n

namespace Defined
variable {P : Product A} (D : Defined P p m n)

lemma base (D : Defined P p m n) : Base (Space A p n) p m n := D.toBase.space
lemma ne (D : Defined P p m n) : NeZero (p^n) := ⟨pow_ne_zero _ D.prime.ne_zero⟩

/-- The affine operator of left multiplication by `a`. -/
def Λ (D : Defined P p m n) : A →+ EndZ (Space A p n) where
  toFun a := aff D.exponent a (P.L a)
  map_zero' := by
    haveI := D.ne
    exact space_ext (by rw [aff_pt]; rfl) fun x => by rw [aff_vec,map_zero]; rfl
  map_add' a b := by
    haveI := D.ne
    exact space_ext (by rw [LinearMap.add_apply,aff_pt,aff_pt,aff_pt]; ext <;> simp) fun x => by
      rw [LinearMap.add_apply,aff_vec,aff_vec,aff_vec]; ext <;> simp

@[simp] lemma Λ_pt (a : A) : D.Λ a (pt A p n) = (0,a) := aff_pt _ _ _
@[simp] lemma Λ_vec (a x : A) : D.Λ a (0,x) = (0,P.L a x) := aff_vec _ _ _ _

lemma smallSet (D : Defined P p m n) : SmallSet p m (Set.range D.Λ) :=
  affine_small D.exponent D.prime.pos D.pos D.bounds

/-- The left multiplications of a pre-Lie ring form a saturated Lie ring of operators. -/
theorem family (D : Defined P p m n) : LieFamily p m D.Λ.range where
  small := by rw [AddMonoidHom.coe_range]; exact D.smallSet
  bracket := by
    haveI := D.ne
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    refine ⟨P.L a b - P.L b a,space_ext ?_ fun x => ?_⟩
    · rw [Λ_pt,br,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,Λ_pt,Λ_pt,Λ_vec,
        Λ_vec]; ext <;> simp
    · rw [Λ_vec,P.lie]
      change _ = D.Λ a (D.Λ b (0,x)) - D.Λ b (D.Λ a (0,x))
      rw [Λ_vec,Λ_vec,Λ_vec,Λ_vec]; ext <;> simp
  root := by
    rintro _ ⟨a,rfl⟩ s h
    obtain ⟨y,hy⟩ := h (pt A p n)
    rw [Λ_pt] at hy
    exact ⟨D.Λ y.2,⟨_,rfl⟩,by rw [← map_nsmul,show p^s • y.2 = a from congrArg Prod.snd hy]⟩

lemma small (a : A) : Small p m (D.Λ a) :=
  Base.small_of_eval (D.base.eval_letter D.smallSet D.Λ (fun a => ⟨a,rfl⟩) a)

/-- The exponential operator with parameter `a`. -/
def H (D : Defined P p m n) (a : A) : EndZ (Space A p n) := D.base.Exp (D.Λ a)
/-- The orbit series. -/
def W (D : Defined P p m n) (a : A) : A := (D.H a (pt A p n)).2
/-- The action series. -/
def V (D : Defined P p m n) (a b : A) : A := (D.H a (0,b)).2 - b

lemma H_zero : D.H 0 = 1 := by rw [H,map_zero,D.base.Exp_zero]
lemma H_neg (a : A) : D.H a * D.H (-a) = 1 := by rw [H,H,map_neg]; exact D.base.Exp_neg (D.small a)
lemma H_nsmul (a : A) (k : ℕ) : D.H (k • a) = D.H a ^ k := by
  rw [H,H,map_nsmul]; exact D.base.Exp_nsmul (D.small a) k

lemma H_nsmul_succ (a : A) (k : ℕ) : D.H (a + k • a) = D.H a * D.H (k • a) := by
  rw [← one_smul ℕ a,smul_smul,mul_one,← add_smul,H_nsmul,H_nsmul,H_nsmul,pow_add]
lemma H_apply (a : A) (x : Space A p n) : D.H a x = (x.1,(D.H a x).2) := by
  obtain ⟨Z,-,hZ⟩ := D.base.plus_factor (D.small a)
  refine Prod.ext ?_ rfl
  change (x + D.base.plusV (D.Λ a) x).1 = x.1
  rw [hZ,Prod.fst_add]
  exact add_zero _
lemma H_pt (a : A) : D.H a (pt A p n) = (1,D.W a) := D.H_apply a _
lemma H_vec (a b : A) : D.H a (0,b) = (0,b + D.V a b) := by
  rw [D.H_apply]; unfold V; ext <;> simp

/-- The fixed vectors of `H a` are the vectors killed by the affine operator. -/
lemma fixed (a : A) (x : Space A p n) : D.H a x = x ↔ D.Λ a x = 0 := by
  rw [← D.base.plus_eq_zero (D.small a),H,Base.Exp,LinearMap.add_apply,Module.End.one_apply,
    add_eq_left]
/-- The kernel of the action series is the kernel of the left multiplication. -/
lemma V_zero (a x : A) : D.V a x = 0 ↔ P.L a x = 0 := by
  have h := D.fixed a (0,x)
  rw [H_vec,Λ_vec] at h
  constructor
  · intro hv; exact congrArg Prod.snd (h.mp (by rw [hv,add_zero]))
  · intro hl
    have := congrArg Prod.snd (h.mpr (by rw [hl]; rfl))
    exact add_eq_left.mp this
lemma V_add (a x y : A) : D.V a (x+y) = D.V a x + D.V a y := by
  have : ((0,x+y) : Space A p n) = (0,x) + (0,y) := by ext <;> simp
  rw [V,V,V,this,map_add,Prod.snd_add]; abel
lemma H_fix {a : A} (h : D.H a (pt A p n) = pt A p n) : a = 0 := by
  have := (D.fixed a _).mp h
  rw [Λ_pt] at this
  exact congrArg Prod.snd this
lemma H_inj : Function.Injective D.H := by
  haveI := D.ne
  intro a b h
  have : D.Λ a = D.Λ b := by
    rw [← D.base.log_Exp (D.small a),← D.base.log_Exp (D.small b)]
    exact congrArg (fun T => D.base.logV (T-1)) h
  have := LinearMap.congr_fun this (pt A p n)
  rw [Λ_pt,Λ_pt] at this
  exact congrArg Prod.snd this

/-! ### Surjectivity of the orbit map

No finiteness is needed: the points of `1 + A` are reached step by step. The subgroup
`Reach i` consists of the values at the base point of words of length at least `i` with
admissible denominators. -/

/-- The system whose letters are the affine operators. -/
def S (D : Defined P p m n) : System A (Space A p n) p m n :=
  D.base.sys D.smallSet D.Λ fun a => ⟨a,rfl⟩
lemma eval_X (a : A) : D.S.Eval 1 (X a) (D.Λ a) := D.base.eval_letter D.smallSet D.Λ _ a

def Reach (D : Defined P p m n) (i : ℕ) (z : A) : Prop :=
  ∃ (f : Poly A) (U : EndZ (Space A p n)), D.S.Eval 1 f U ∧ Hi i f ∧ U (pt A p n) = (0,z)

lemma reach_one (z : A) : D.Reach 1 z := ⟨X z,D.Λ z,D.eval_X z,Hi.letter z,D.Λ_pt z⟩

lemma reach_step {i : ℕ} {z : A} (h : D.Reach i z) : ∃ z', D.Reach (i+1) z' ∧
    D.H (-z) (1,z) = (1,z') := by
  obtain ⟨f,U,hf,hi,hz⟩ := h
  let N := 2*(m*n)+1
  let Y : Poly A := -X z
  have hY : D.S.Eval 1 Y (D.Λ (-z)) := by rw [map_neg]; exact (D.eval_X z).neg
  have hP : D.S.Eval 1 (plusP (N+1) Y) (D.base.plusV (D.Λ (-z))) := D.base.eval_plus hY
  -- the part of `exp Y - 1` of degree at least two is `G Y`
  let G : Poly A := ∑ j ∈ range N, ((j+2).factorial:ℚ)⁻¹ • Y^(j+1)
  have hG : Adm p 0 G := Adm.sum fun j _ => by
    have := (Adm.X (p:=p) z).neg.pow (j+1)
    rw [one_mul] at this
    refine this.scale (Zp.recip D.prime (Nat.factorial_ne_zero _)) ?_
    have := budget D.prime (Nat.succ_pos (j+1))
    simp only [Nat.succ_eq_add_one] at this
    rw [show j+1+1 = j+2 from rfl] at this
    omega
  have hG1 : Hi 1 G := Hi.sum fun j _ =>
    ((((Hi.letter z).neg).pow (j+1)).mono (by omega)).scale _
  have e : plusP (N+1) Y = G * Y + Y := by
    simp only [plusP,expTerm,G,sum_range_succ',sum_mul,smul_mul_assoc,← pow_succ]
    simp
  obtain ⟨T,hT⟩ := D.S.exists_eval D.base.two hG
  have hP' : D.base.plusV (D.Λ (-z)) = T * D.Λ (-z) + D.Λ (-z) :=
    hP.unique (i:=1) (j:=0) (e ▸ ((hT.mul hY).weaken (by decide)).add (hY.weaken (by decide)))
  have hg : D.S.Eval 1 (plusP (N+1) Y * f - G * f) (D.base.plusV (D.Λ (-z)) * U - T * U) :=
    ((hP.mul hf).weaken (by decide)).sub (hT.mul hf)
  have hval : (D.base.plusV (D.Λ (-z)) * U - T * U) (pt A p n) =
      (0,((D.base.plusV (D.Λ (-z)) * U - T * U) (pt A p n)).2) := by
    have hl : ∃ Z, D.base.plusV (D.Λ (-z)) = D.Λ (-z) * Z :=
      let ⟨Z,_,h⟩ := D.base.plus_factor (D.small (-z)); ⟨Z,h⟩
    have hT0 : ∃ Z, T * D.Λ (-z) = D.Λ (-z) * Z := by
      obtain ⟨Z,h⟩ := hl
      exact ⟨Z-1,by rw [mul_sub,← h,hP',mul_one]; abel⟩
    have hTU : T * U = T * U := rfl
    refine Prod.ext ?_ rfl
    rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,hz,Prod.fst_sub]
    have h1 : (D.base.plusV (D.Λ (-z)) (0,z)).1 = 0 := by
      obtain ⟨Z,h⟩ := hl; rw [h]; rfl
    have h2 : (T (0,z)).1 = 0 := by
      have : ((0,z) : Space A p n) = D.Λ (-z) (-pt A p n) := by rw [map_neg,Λ_pt]; ext <;> simp
      obtain ⟨Z,h⟩ := hT0
      rw [this,← Module.End.mul_apply,h]; rfl
    rw [h1,h2,sub_zero]
  refine ⟨_,⟨_,_,hg,?_,hval⟩,?_⟩
  · exact ((((Hi.letter z).neg.plusP _).mul hi).mono (by omega)).sub ((hG1.mul hi).mono (by omega))
  · rw [H,Base.Exp,LinearMap.add_apply,Module.End.one_apply]
    have e1 : ((1,z) : Space A p n) = pt A p n + (0,z) := by ext <;> simp [pt]
    have e2 : D.base.plusV (D.Λ (-z)) (pt A p n) = -T (0,z) - (0,z) := by
      rw [hP',LinearMap.add_apply,Module.End.mul_apply,Λ_pt,
        show ((0,-z) : Space A p n) = -(0,z) by ext <;> simp,map_neg]; abel
    have e3 : (D.base.plusV (D.Λ (-z)) * U - T * U) (pt A p n) =
        D.base.plusV (D.Λ (-z)) (0,z) - T (0,z) := by
      rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,hz]
    have e4 : ∀ t : A, ((1,t) : Space A p n) = pt A p n + (0,t) := fun t => by ext <;> simp [pt]
    rw [e4 (((D.base.plusV (D.Λ (-z)) * U - T * U) (pt A p n)).2),← hval,e3,e1,map_add,e2]
    abel

end Defined

namespace Setup
open Defined
variable {P : Product A} (D : Setup P p m n)

lemma H_mul (a b : A) : ∃ c, D.H a * D.H b = D.H c := by
  obtain ⟨_,⟨c,rfl⟩,h⟩ := D.base.exp_closed (D.room.affine D.exponent D.prime.pos D.two D.bounds) D.family ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨c,h⟩
lemma W_inj : Function.Injective D.W := by
  intro a b h
  have he : D.H a (pt A p n) = D.H b (pt A p n) := by rw [H_pt,H_pt,h]
  obtain ⟨c,hc⟩ := D.H_mul (-b) a
  have hinv : D.H (-b) * D.H b = 1 := by simpa using D.H_neg (-b)
  have hz : c = 0 := D.H_fix (by
    rw [← hc,Module.End.mul_apply,he,← Module.End.mul_apply,hinv]; rfl)
  rw [hz,H_zero] at hc
  apply D.H_inj
  calc D.H a = D.H b * (D.H (-b) * D.H a) := by rw [← mul_assoc,H_neg,one_mul]
    _ = D.H b := by rw [hc,mul_one]

theorem W_surj : Function.Surjective D.W := by
  have key (d : ℕ) : ∀ i z, 2*(m*n) ≤ i+d → D.Reach i z → ∃ a, D.H a (pt A p n) = (1,z) := by
    induction d with
    | zero =>
      rintro i z hd ⟨f,U,hf,hi,hz⟩
      have : U = 0 := System.vanish (hf.weaken (by decide)) (hi.mono (by omega))
      rw [this] at hz
      have hz0 : z = 0 := (congrArg Prod.snd hz).symm
      exact ⟨0,by rw [H_zero,hz0]; rfl⟩
    | succ d ih =>
      intro i z hd hz
      obtain ⟨z',hz',e⟩ := D.reach_step hz
      obtain ⟨b,hb⟩ := ih (i+1) z' (by omega) hz'
      obtain ⟨c,hc⟩ := D.H_mul z b
      refine ⟨c,?_⟩
      rw [← hc,Module.End.mul_apply,hb,← e,← Module.End.mul_apply,H_neg]; rfl
  intro z
  obtain ⟨a,ha⟩ := key (2*(m*n)) 1 z (by omega) (D.reach_one z)
  exact ⟨a,congrArg Prod.snd ha⟩

/-! ### The brace -/

/-- The inverse of the orbit map. -/
def Ω (D : Setup P p m n) : A → A := Function.invFun D.W
lemma Ω_left : Function.LeftInverse D.Ω D.W := Function.leftInverse_invFun D.W_inj
lemma Ω_right : Function.RightInverse D.Ω D.W := Function.rightInverse_invFun D.W_surj

/-- The group of flows: `a ∘ b = a + b + V (Ω a) b`. -/
def op (D : Setup P p m n) : A → A → A := law D.Ω D.V
/-- The operator of `a`: `(c,x) ↦ (c, c a + λ_a x)`. -/
def Φ (D : Setup P p m n) (a : A) : EndZ (Space A p n) := D.H (D.Ω a)

lemma Φ_pt (a : A) : D.Φ a (pt A p n) = (1,a) := by rw [Φ,H_pt,D.Ω_right a]
lemma Φ_vec (a b : A) : D.Φ a (0,b) = (0,D.op a b - a) := by
  rw [Φ,H_vec,op,law]
  exact congrArg (Prod.mk 0) (by abel)
lemma Φ_inj : Function.Injective D.Φ := by
  intro a b h
  have := LinearMap.congr_fun h (pt A p n)
  rw [Φ_pt,Φ_pt] at this
  exact congrArg Prod.snd this
lemma Φ_zero : D.Φ 0 = 1 := by
  have h : D.W 0 = 0 := by rw [W,H_zero]; rfl
  have ho := D.Ω_left 0
  rw [h] at ho
  rw [Φ,ho,H_zero]
lemma Φ_mul (a b : A) : D.Φ (D.op a b) = D.Φ a * D.Φ b := by
  obtain ⟨c,hc⟩ := D.H_mul (D.Ω a) (D.Ω b)
  have h : D.W c = D.op a b := by
    unfold W
    rw [← hc,Module.End.mul_apply]
    change (D.Φ a (D.Φ b (pt A p n))).2 = _
    rw [Φ_pt,show ((1,b) : Space A p n) = pt A p n + (0,b) by ext <;> simp [pt],map_add,Φ_pt,Φ_vec]
    simp
  rw [← h,Φ,D.Ω_left c,← hc]; rfl

/-- **The group of flows is a group and a left brace.** -/
theorem brace : IsBrace D.op where
  assoc a b c := D.Φ_inj (by simp only [Φ_mul,mul_assoc])
  idL a := D.Φ_inj (by rw [Φ_mul,Φ_zero,one_mul])
  idR a := D.Φ_inj (by rw [Φ_mul,Φ_zero,mul_one])
  inverse a := by
    refine ⟨D.W (-D.Ω a), D.Φ_inj ?_, D.Φ_inj ?_⟩
    · rw [Φ_mul,Φ_zero,Φ,Φ,D.Ω_left,H_neg]
    · rw [Φ_mul,Φ_zero,Φ,Φ,D.Ω_left]
      simpa using D.H_neg (-D.Ω a)
  brace a b c := by
    simp only [op,law,V,show ((0,b+c) : Space A p n) = (0,b)+(0,c) by simp,map_add,Prod.snd_add]
    abel

lemma star_eq (a b : A) : D.brace.star a b = D.V (D.Ω a) b := by
  rw [IsBrace.star_apply,op,law]; abel

end Setup
end
end Flow
