import Flow21123.BracePairs
import Flow21123.Gap

/-! # The translation part of the logarithm throughout the domain -/
namespace Flow
noncomputable section
variable {A : Type*} [AddCommGroup A] {p m n : ℕ} {op : A → A → A}
namespace LogInput
open Pairs
variable {B : IsBrace op} (D : LogInput B p m n)

lemma natural {A' : Type*} [AddCommGroup A'] {op' : A' → A' → A'} {B' : IsBrace op'}
    {n' : ℕ} (D' : LogInput B' p m n') (h : n' ≤ n) {f : A →+ A'}
    (hf : ∀ a b, f (op a b) = op' (f a) (f b)) (a : A) :
    f (D.Log a) = D'.Log (f a) := by
  haveI := D.ne
  have key (x) : spaceMap f h (D.T a x) = D'.T (f a) (spaceMap f h x) := by
    rw [space_eq x]
    simp only [map_add,map_nsmul,T_pt,T_vec,spaceMap_pt,spaceMap_vec,IsBrace.star_apply,map_sub,hf]
  have e := D.base.log_intertwine D'.base (D.small a) (D'.small (f a)) key (pt A p n)
  rw [spaceMap_pt] at e
  exact congrArg Prod.snd e

lemma elementary (E : LogInput B p m 1) : Function.Injective E.Log := by
  intro a b hab
  obtain ⟨c,hc⟩ := E.family.lg_add E.base (.inr rfl) a (show Circ B from b)⁻¹
  rw [E.family.lg_neg,E.ℓ_eq,E.ℓ_eq,E.ℓ_eq] at hc
  have h : E.ℓ c (pt A p 1) = 0 := by
    rw [hc,LinearMap.add_apply,LinearMap.neg_apply,ℓ_pt,ℓ_pt,hab,add_neg_cancel]
  rw [ℓ,E.base.log_eq_zero (E.small c),T_pt] at h
  have ec : (show A from c) = 0 := congrArg Prod.snd h
  have hz : E.ℓ c = 0 := by
    change E.ℓ (show A from c) = 0
    rw [ec,ℓ,← ρ_sub,show E.ρ (0 : A) = 1 from map_one E.ρ,sub_self,E.base.log_zero]
  rw [hz,← sub_eq_add_neg,eq_comm,sub_eq_zero] at hc
  have he : E.ρ a = E.ρ b := by rw [← E.Exp_ℓ,← E.Exp_ℓ,hc]
  have h1 := LinearMap.congr_fun he (pt A p 1)
  rw [ρ_eq,ρ_eq,LinearMap.add_apply,LinearMap.add_apply,T_pt,T_pt] at h1
  exact congrArg Prod.snd (add_left_cancel h1)

abbrev Q (A : Type*) [AddCommGroup A] (p : ℕ) := A ⧸ multiples A p 1

def qop (D : LogInput B p m n) : Q A p → Q A p → Q A p :=
  Quotient.map₂ op (by
    intro a a' ha b b' hb
    rw [← Quotient.eq_iff_equiv] at ha hb ⊢
    have ha' := (Defined.same_first (p:=p) (x:=a) (y:=a')).mp ha
    have hb' := (Defined.same_first (p:=p) (x:=b) (y:=b')).mp hb
    apply (Defined.same_first (p:=p) (x:=op a b) (y:=op a' b')).mpr
    simpa only [pow_one] using D.compatible (s:=1) (a:=a') (b:=a) (x:=b') (y:=b)
      (by rwa [pow_one]) (by rwa [pow_one]))

theorem quotientBrace (D : LogInput B p m n) : IsBrace D.qop where
  assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Defined.reduce A p) (B.assoc a b c)
  idL := by rintro ⟨a⟩; exact congrArg (Defined.reduce A p) (B.idL a)
  idR := by rintro ⟨a⟩; exact congrArg (Defined.reduce A p) (B.idR a)
  inverse := by
    rintro ⟨a⟩
    obtain ⟨b,h,k⟩ := B.inverse a
    exact ⟨Defined.reduce A p b,congrArg (Defined.reduce A p) h,congrArg (Defined.reduce A p) k⟩
  brace := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Defined.reduce A p) (B.brace a b c)

lemma quotient_word (w : List A) (x : A) :
    Defined.reduce A p (word B.star w x) = word D.quotientBrace.star (w.map (Defined.reduce A p))
      (Defined.reduce A p x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,word_cons,word_cons,Module.End.mul_apply,Module.End.mul_apply,
      IsBrace.star_apply,map_sub,map_sub,IsBrace.star_apply,← ih]
    rfl

lemma killed (x : Q A p) : p • x = 0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples A p 1) x
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,by simp⟩

def quotient (D : LogInput B p m n) : LogInput D.quotientBrace p m 1 where
  toBase := ⟨D.prime,D.pos,D.two,fun x => by rw [pow_one,killed]⟩
  finite := by haveI := D.finite; infer_instance
  bounds := by
    have hf := QuotientAddGroup.mk'_surjective (multiples A p 1)
    have lift (w : List (Q A p)) : ∃ v : List A, v.map (Defined.reduce A p) = w :=
      ⟨w.map (Function.surjInv hf),by
        rw [List.map_map,(Function.rightInverse_surjInv hf).comp_eq_id,List.map_id]⟩
    have zero (w : List (Q A p)) (x : Q A p) (hw : w.length + 1 = m) :
        word D.quotientBrace.star w x = 0 := by
      obtain ⟨v,rfl⟩ := lift w
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,hb⟩ := D.bounds.range v a (by simpa using hw)
      rw [← D.quotient_word,← hb,map_nsmul,killed]
    rw [bounds_iff D.pos]
    constructor
    · exact fun w x hw => ⟨0,by rw [smul_zero,zero w x hw]⟩
    · intro w x hw _
      cases w with
      | nil => have := D.pos; simp at hw; omega
      | cons a w => rw [word_cons,Module.End.mul_apply,zero w x hw,map_zero]

lemma first_inj {a b : A} (h : ∃ z, p • z = D.Log b - D.Log a) : ∃ z, p • z = b-a := by
  by_cases hn : 1 ≤ n
  · have nat (x) : Defined.reduce A p (D.Log x) = D.quotient.Log (Defined.reduce A p x) :=
      D.natural D.quotient hn (fun _ _ => rfl) x
    apply Defined.same_first.mp
    apply D.quotient.elementary
    rw [← nat,← nat]
    exact Defined.same_first.mpr h
  · exact ⟨0,by simpa [show n = 0 by omega] using (D.exponent (b-a)).symm⟩

theorem isometry (s : ℕ) (a b : A) :
    (∃ t, p^s • t = D.Log b - D.Log a) ↔ ∃ t, p^s • t = b-a := by
  have left (j : ℕ) (v : pairs A (p^j)) :
      Left A (p^j) ((D.paired j).Log v) = D.Log (Left A (p^j) v) :=
    (D.paired j).natural D le_rfl (fun _ _ => rfl) v
  have right (j : ℕ) (v : pairs A (p^j)) :
      Right A (p^j) ((D.paired j).Log v) = D.Log (Right A (p^j) v) :=
    (D.paired j).natural D le_rfl (fun _ _ => rfl) v
  constructor
  · induction s with
    | zero => intro _; exact ⟨b-a,by simp⟩
    | succ s ih =>
      rintro ⟨t,ht⟩
      rw [pow_succ,mul_smul] at ht
      obtain ⟨v,hv⟩ := ih ⟨p • t,ht⟩
      let x : pairs A (p^s) := ⟨(a,b),v,hv⟩
      let y := diag (p^s) a
      let z : pairs A (p^s) := ⟨(0,p^s • t),t,by simp⟩
      have hw : p • z = (D.paired s).Log x - (D.paired s).Log y := by
        apply Pairs.eq
        · rw [map_nsmul,map_sub,left,left]
          change p • (0 : A) = D.Log a - D.Log a
          simp
        · rw [map_nsmul,map_sub,right,right]
          change p • p^s • t = D.Log b - D.Log a
          rw [smul_comm]; exact ht
      obtain ⟨w,hw'⟩ := (D.paired s).first_inj ⟨z,hw⟩
      rw [pow_succ]
      exact Defined.pair_witness (p^s) hw' rfl
  · rintro ⟨t,ht⟩
    let x : pairs A (p^s) := ⟨(a,b),t,ht⟩
    let y := (D.paired s).Log x
    have e : ∃ w, p^s • w = Right A (p^s) y - Left A (p^s) y := y.property
    rw [show y = _ from rfl,left,right] at e
    exact e

theorem bijective : Function.Bijective D.Log := by
  haveI := D.finite
  apply Finite.injective_iff_bijective.mp
  intro a b e
  obtain ⟨x,hx⟩ := (D.isometry n b a).mp ⟨0,by simp [e]⟩
  rw [D.exponent] at hx
  exact sub_eq_zero.mp hx.symm

end LogInput

theorem translation_bijective [Finite A] (N : Base A p m n) (B : IsBrace op) (h : Bounds p m B.star) :
    Function.Bijective (translation N B) ∧ ∀ (s : ℕ) (a b : A),
      (∃ t, p^s • t = translation N B b - translation N B a) ↔ ∃ t, p^s • t = b-a := by
  let D : LogInput B p m n := ⟨N,inferInstance,h⟩
  exact ⟨D.bijective,D.isometry⟩
end
end Flow
