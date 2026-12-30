import Flow21123.Projection

/-! # Two normalizations on torsion quotients -/
namespace Flow
noncomputable section
open Samples

variable {A : Type*} [AddCommGroup A] {p m n k ξ : ℕ}
  {op : A → A → A} {B : IsBrace op} {P : Product A}

def Product.scaled (P : Product A) (u : ℕ) : Product A where
  L := P.L.comp (nsmulAddMonoidHom u)
  lie a b := by
    change P.L (u • (P.L (u • a) b - P.L (u • b) a)) = _
    rw [smul_sub,← map_nsmul (P.L _),← map_nsmul (P.L _)]
    exact P.lie _ _

lemma scaled_bounds (h : Bounds p m P.L) (u : ℕ) : Bounds p m (P.scaled u).L := by
  have he (w : List A) : word (P.scaled u).L w = word P.L (w.map (fun a => u • a)) := by
    rw [word,word,List.map_map]; rfl
  constructor
  · intro w x hw
    rw [he]
    exact h.range _ x (by simpa using hw)
  · intro w i x hw hi hx
    rw [he]
    exact h.torsion _ i x (by simpa using hw) hi hx

abbrev factorMap (A : Type*) [AddCommGroup A] (p i : ℕ) := QuotientAddGroup.mk' (torsion A p i)

namespace BraceSetup
variable (E : BraceSetup B p m n) (hr : 3*m ≤ p+1)

def factor (E : BraceSetup B p m n) (i u : ℕ) :=
  (torsion_ideal (E.product.scaled u) p i).quotient

theorem factor_setup (E : BraceSetup B p m n) (hr : 3*m ≤ p+1) (i u : ℕ) :
    Setup (E.factor i u) p m n :=
  let D : Setup (E.product.scaled u) p m n :=
    ⟨⟨E.toBase,scaled_bounds E.product_bounds u⟩,.inl hr⟩
  D.quotient hr _ (standard_bounds E.pos D.bounds i).2

lemma factor_apply (i u : ℕ) (x y : A) :
    (E.factor i u).L (factorMap A p i x) (factorMap A p i y) =
      factorMap A p i (u • E.product.L x y) := by
  change factorMap A p i (E.product.L (u • x) y) = _
  rw [map_nsmul,LinearMap.smul_apply]

include hr
theorem factor_law (i u : ℕ) :
    ∃ W V Ω, Conclusions (E.factor i u) p m W V Ω ∧
      law Ω V = (E.factor_setup hr i u).op := by
  let D := E.factor_setup hr i u
  have h2 : 2 < p := by have := E.two; have := E.pos; omega
  obtain ⟨W,V,Ω,h⟩ := group_of_flows E.prime h2 E.pos hr D.exponent D.bounds
  obtain ⟨rfl,rfl⟩ := D.canonical.mp ((h.series W V).mpr ⟨rfl,rfl⟩)
  obtain rfl : Ω = D.Ω := funext fun a => D.W_inj ((h.right a).trans (D.Ω_right a).symm)
  exact ⟨_,_,_,h,rfl⟩

theorem factor_recovery (i : ℕ) (a b : A) :
    factorMap A p i (op a b) =
    (E.factor_setup hr i 1).op (factorMap A p i a) (factorMap A p i b) := by
  rw [← congrFun (congrFun E.recover a) b]
  exact E.setup.map_op (E.factor_setup hr i 1) (fun x y => by rw [E.factor_apply,one_smul]) a b

theorem scaled_recovery_iff (i : ℕ) (hk : 0 < k) :
    (∀ a b, factorMap A p i (op a b) =
      (E.factor_setup hr i (p^k)).op (factorMap A p i a) (factorMap A p i b)) ↔
      ∀ a b, p^i • E.product.L a b = 0 := by
  haveI := E.finite
  conv_lhs => enter [a,b,1]; rw [← congrFun (congrFun E.recover a) b]
  rw [← hom_iff E.setup (E.factor_setup hr i (p^k)) (factorMap A p i)]
  simp only [E.factor_apply,map_nsmul]
  constructor
  · intro h a b
    let x := factorMap A p i (E.product.L a b)
    have hx : ∀ s : ℕ, x = (p^k)^s • x := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ,mul_smul,← show x = p^k • x from h a b,← ih]
    have hd := pow_dvd_pow p (show n ≤ k*n from Nat.le_mul_of_pos_left n hk)
    obtain ⟨l,hl⟩ := hd
    have hz := hx n
    rw [← pow_mul,hl,mul_comm,mul_smul,(E.factor_setup hr i (p^k)).exponent,smul_zero] at hz
    exact (QuotientAddGroup.eq_zero_iff _).mp hz
  · intro h a b
    have hz : factorMap A p i (E.product.L a b) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (h a b)
    rw [hz,smul_zero]

omit hr in
theorem factor_average (hx : Root p n ξ) (hk : ∀ x : A, p^(k*(p-1)) • x = 0) (i : ℕ) (hi : k ≤ i)
    (a b : A) :
    let f := factorMap A p i
    let z := avg B p n (p^k) ξ a b
    (E.factor i (p^k)).L (f a) (f b) = f z ∧ (∃ w, p^k • w = z) ∧
      ∀ w : A, p^k • w = z → (E.factor i 1).L (f a) (f b) = f w := by
  haveI := E.finite
  intro f z
  have he : z = p^k • E.product.L a b :=
    project E hx (fun x => by rw [← pow_mul]; exact hk x) a b
  refine ⟨by rw [he]; exact E.factor_apply _ _ _ _,⟨_,he.symm⟩,fun w hw => ?_⟩
  dsimp only [f]
  rw [E.factor_apply,one_smul,← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change p^i • (E.product.L a b - w) = 0
  obtain ⟨l,hl⟩ := pow_dvd_pow p hi
  rw [hl,mul_comm,mul_smul,smul_sub,hw,he,sub_self,smul_zero]

end BraceSetup
end
end Flow
