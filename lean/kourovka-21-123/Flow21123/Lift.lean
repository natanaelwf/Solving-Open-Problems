import Flow21123.Orbit
import Flow21123.Quotients

/-!
# Lifting at twice the exponent

For a target killed by p^n it suffices to lift to a ring killed by p^(2n)
whose p^n-torsion dies under reduction. No completeness is needed.
-/

namespace Flow
noncomputable section
open scoped Classical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {p m n : ℕ} {P : Product A} {Q : Product B}
namespace Defined
variable (D : Defined P p m n) (E : Defined Q p m (n+n))
  (f : B →+ A) (hf : Function.Surjective f)
  (hm : ∀ a b, f (Q.L a b) = P.L (f a) (f b)) (ht : ∀ b, p^n • b = 0 → f b = 0)

lemma drop_scalar (hp : p.Prime) (x : ZMod (p^(n+n))) (hx : p^n • x = 0) :
    ZMod.castHom (pow_dvd_pow p (show n ≤ n+n by omega)) (ZMod (p^n)) x = 0 := by
  haveI : NeZero (p^(n+n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p^(n+n) ∣ p^n * x.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul,hx]
  conv at hd => lhs; rw [pow_add]
  have hx' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos n) hd
  conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast,ZMod.natCast_eq_zero_iff]; exact hx'

include E hf hm ht in
theorem lifted_lie {g : Poly A} (hg : g ∈ LieAdm p 1 1) :
    ∃ U ∈ D.Λ.range, D.S.Eval 0 g U := by
  haveI := D.ne
  haveI := E.ne
  let j := Function.surjInv hf
  have hj (a : A) : f (j a) = a := Function.rightInverse_surjInv hf a
  let F := spaceMap (p:=p) f (show n ≤ n+n by omega)
  let T := E.base.sys E.smallSet (fun a => E.Λ (j a)) fun a => ⟨_,rfl⟩
  have ht' (z : Space B p (n+n)) (hz : p^n • z = 0) : F z = 0 :=
    Prod.ext (drop_scalar E.prime z.1 (congrArg Prod.fst hz)) (ht z.2 (congrArg Prod.snd hz))
  have hsur : Function.Surjective F := by
    intro z
    obtain ⟨b,hb⟩ := hf z.2
    refine ⟨z.1.val • pt B p (n+n) + (0,b),?_⟩
    unfold F
    rw [map_add,map_nsmul,spaceMap_pt,spaceMap_vec,hb,← space_eq]
  have commute (a : B) (x) : F (E.Λ a x) = D.Λ (f a) (F x) := by
    rw [space_eq x]
    unfold F
    simp only [map_add,map_nsmul,Λ_pt,Λ_vec,spaceMap_pt,spaceMap_vec,hm]
  have hT (a : A) : T.L a = E.Λ (j a) := FreeMonoid.lift_eval_of _ _
  have hF (a : A) (x) : F (T.E (FreeMonoid.of a) x) = D.S.E (FreeMonoid.of a) (F x) := by
    change F (T.L a x) = D.S.L a (F x)
    rw [hT,commute,hj,show D.S.L a = D.Λ a from FreeMonoid.lift_eval_of _ _]
  have nest_mem (w : List A) : nest T.L w ∈ E.Λ.range := by
    induction w with
    | nil => exact E.Λ.range.zero_mem
    | cons a w ih =>
      by_cases he : w = []
      · subst w; exact ⟨j a,(hT a).symm⟩
      rw [nest_cons _ _ he]
      exact E.family.bracket _ ⟨j a,(hT a).symm⟩ _ ih
  induction hg using AddSubgroup.closure_induction with
  | zero => exact ⟨0,D.Λ.range.zero_mem,.zero⟩
  | add _ _ _ _ a b =>
    obtain ⟨U,hU,e⟩ := a
    obtain ⟨V,hV,e'⟩ := b
    exact ⟨_,D.Λ.range.add_mem hU hV,e.add e'⟩
  | neg _ _ a =>
    obtain ⟨U,hU,e⟩ := a
    exact ⟨_,D.Λ.range.neg_mem hU,e.neg⟩
  | mem _ ha =>
    obtain ⟨w,q,s,h1,h2,hq,rfl⟩ := ha
    have ha := LieAdm.adm (LieAdm.gen h1 h2 hq)
    obtain ⟨V,hV⟩ := D.S.exists_eval D.two ha
    by_cases hs : n ≤ s
    · have hb : 2*(m*n) ≤ len w := by
        rw [← mul_assoc]
        exact (Nat.mul_le_mul D.two hs).trans (by omega)
      have e := System.vanish (hV.weaken (Nat.zero_le _)) (((nest_hi w.toList).mono hb).scale q)
      exact ⟨_,e.symm ▸ D.Λ.range.zero_mem,hV.weaken (Nat.zero_le _)⟩
    obtain ⟨U,hU⟩ := T.exists_eval E.two ha
    have hu : p^s • U ∈ E.Λ.range := by
      obtain ⟨V',hv',ev⟩ := (T.eval_nest w.toList).smul_mem (nest_mem _) hq
      have e := hU.nsmul (p^s)
      rw [Nat.cast_pow,← mul_smul] at e
      rw [e.unique ev]; exact hv'
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := E.family.root _ hu s fun x => ⟨U x,rfl⟩
    have he : V = D.Λ (f b) := by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := hsur z
      rw [← System.Eval.intertwine hF hU hV,← commute]
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply ht'
      conv_lhs => lhs; rw [show n=n-s+s by omega,pow_add]
      rw [mul_smul,smul_sub,
        show p^s • U x = p^s • E.Λ b x from (LinearMap.congr_fun hb x).symm,sub_self,smul_zero]
    exact ⟨_,⟨f b,he.symm⟩,hV.weaken (Nat.zero_le _)⟩

include E hf hm ht in
theorem lifted_closed (a b : A) : ∃ c, D.H a * D.H b = D.H c := by
  obtain ⟨r,hr,he⟩ := D.base.bch
  obtain ⟨R,hR,e⟩ := he (D.eval_X a) (D.eval_X b)
  have hr' := LieAdm.rename (fun i : Bool => if i then b else a)
    (LieAdm.mono le_rfl (by decide) hr : r ∈ LieAdm p 1 1)
  obtain ⟨R',hR',e'⟩ := D.lifted_lie E f hf hm ht hr'
  have hh : R = R' := by
    refine hR.unique (i:=0) (j:=0) ?_
    convert e' using 3
    ext i; cases i <;> rfl
  obtain ⟨z,hz⟩ := hR'
  refine ⟨a+b+z,?_⟩
  rw [H,H,H,map_add,map_add,hz,← hh,← e,D.base.Exp_log
    (Base.small_of_eval (D.base.eval_prod (D.eval_X a) (D.eval_X b)))]
  abel

/-- A bounded lift suffices, regardless of the number of cyclic factors. -/
theorem lift_twice (f : B →+ A) (hf : Function.Surjective f)
    (hm : ∀ a b, f (Q.L a b) = P.L (f a) (f b)) (ht : ∀ b, p^n • b = 0 → f b = 0)
    (E : Defined Q p m (n+n)) :
    ∃ Ω, Function.LeftInverse Ω D.W ∧ Function.RightInverse Ω D.W ∧ IsBrace (law Ω D.V) :=
  D.braceOf (D.lifted_closed E f hf hm ht)

/-- A p-torsion-free pre-Lie lift. Pass to the quotient modulo p^(2n). -/
theorem lift_free (f : B →+ A) (hf : Function.Surjective f)
    (hm : ∀ a b, f (Q.L a b) = P.L (f a) (f b))
    (hinj : ∀ x : B, p • x = 0 → x = 0)
    (hr : ∀ (w : List B) x, w.length+1=m → ∃ y, p • y = word Q.L w x) :
    ∃ Ω, Function.LeftInverse Ω D.W ∧ Function.RightInverse Ω D.W ∧ IsBrace (law Ω D.V) := by
  have hQ : Bounds p m Q.L := (bounds_iff D.pos).mpr ⟨hr,fun w x _ hx => by rw [hinj _ hx,map_zero]⟩
  let K := multiples B p (n+n)
  let J : Ideal Q K := multiples_ideal _ _ _
  have hK : K ≤ f.ker := by
    rintro _ ⟨x,rfl⟩
    change f (p^(n+n) • x) = 0
    rw [map_nsmul,pow_add,mul_smul,D.exponent]
  let g := QuotientAddGroup.lift K f hK
  let π := QuotientAddGroup.mk' K
  have hs := QuotientAddGroup.mk'_surjective K
  have hg (x : B) : g (π x) = f x := rfl
  have hpow (i : ℕ) (x : B) (hx : p^i • x = 0) : x = 0 := by
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [pow_succ',mul_smul] at hx; exact ih (hinj _ hx)
  have he : Defined J.quotient p m (n+n) := by
    refine ⟨⟨D.prime,D.pos,D.two,?_⟩,(standard_bounds D.pos hQ (n+n)).1⟩
    intro x
    obtain ⟨a,rfl⟩ := hs x
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  refine D.lift_twice g ?_ ?_ ?_ he
  · intro x
    obtain ⟨b,rfl⟩ := hf x
    exact ⟨π b,hg b⟩
  · intro a b
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    exact hm x y
  · intro a ha
    obtain ⟨x,rfl⟩ := hs a
    rw [← map_nsmul] at ha
    obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp ha
    change p^(n+n) • y = p^n • x at hy
    have hx := hpow n (p^n • y - x) (by rw [smul_sub,← mul_smul,← pow_add,hy,sub_self])
    change f x = 0
    rw [← sub_eq_zero.mp hx,map_nsmul,D.exponent]
end Defined
end
end Flow
