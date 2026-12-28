import Radicais44
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace ATG44.Roots
open IntermediateField NumberField
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {P : Params} (U : Roots P K)

abbrev fieldOf := adjoin ℚ (Set.range U.val)

lemma mem (l : Labels) : U.val l ∈ U.fieldOf :=
  subset_adjoin _ _ (Set.mem_range_self l)

def elem (l : Labels) : U.fieldOf := ⟨U.val l,U.mem l⟩

lemma signed_mem {x : K} (h : x ∈ U.fieldOf) (b : Bool) : signed b x ∈ U.fieldOf := by
  cases b
  · exact neg_mem h
  · exact h

lemma zeta_mem : U.ζ ∈ U.fieldOf := by
  have hr : U.r ∈ U.fieldOf := U.mem (.inl 0)
  have hi : U.i ∈ U.fieldOf := U.mem (.inl 1)
  exact div_mem (add_mem hr hi) (by norm_num)

lemma image_mem (c : Choices) (l : Labels) : U.images c l ∈ U.fieldOf := by
  rcases l with j|j
  · fin_cases j
    · exact U.signed_mem (U.mem (.inl 0)) c.1
    · exact U.signed_mem (U.mem (.inl 1)) c.2.1
    · exact U.signed_mem (U.mem (.inl 2)) c.2.2.1
    · exact U.signed_mem (U.mem (.inl 3)) c.2.2.2.1
  · exact mul_mem (pow_mem U.zeta_mem _) (U.mem (.inr (alt c.2.2.1 c.2.2.2.1 j)))

lemma normal [Normal ℚ K] : Normal ℚ U.fieldOf := by
  apply normal_iff_forall_map_le.mpr
  intro f
  obtain ⟨c,hc⟩ := U.all_images f.toRingHom
  rw [fieldOf,adjoin_map,adjoin_le_iff]
  rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
  change f.toRingHom (U.val l) ∈ U.fieldOf
  rw [hc]
  exact U.image_mem c l

def inside : Roots P U.fieldOf where
  r := U.elem (.inl 0)
  i := U.elem (.inl 1)
  s := U.elem (.inl 2)
  t := U.elem (.inl 3)
  W j := U.elem (.inr j)
  hr := by
    apply (algebraMap U.fieldOf K).injective
    rw [map_pow,map_ofNat]
    exact U.hr
  hi := by
    apply (algebraMap U.fieldOf K).injective
    rw [map_pow,map_neg,map_one]
    exact U.hi
  hs := by
    apply (algebraMap U.fieldOf K).injective
    rw [map_pow,map_natCast]
    exact U.hs
  ht := by
    apply (algebraMap U.fieldOf K).injective
    rw [map_pow,map_natCast]
    exact U.ht
  hw j := by
    apply (algebraMap U.fieldOf K).injective
    simp only [Params.V,Params.A,map_mul,map_pow,map_add,map_signed,map_natCast,map_ofNat,map_neg]
    exact U.hw j

lemma inside_val (l : Labels) : U.inside.val l = U.elem l := by
  rcases l with j|j
  · fin_cases j <;> rfl
  · rfl

lemma choices_card : Nat.card Choices ≤ 2^20 := by
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  have hf : Nat.card (Fin 12) = 12 := by rw [Nat.card_eq_fintype_card,Fintype.card_fin]
  unfold Choices Signs
  simp only [Nat.card_prod,Nat.card_fun,hb,hf]
  decide

lemma automorphisms : Nat.card Gal(U.fieldOf/ℚ) ≤ 2^20 := by
  choose c hc using fun f : Gal(U.fieldOf/ℚ) =>
    U.inside.all_images f.toRingEquiv.toRingHom
  have hi : Function.Injective c := by
    intro f g h
    have hfg : f.toAlgHom = g.toAlgHom := by
      apply adjoin_algHom_ext
      rintro _ ⟨l,rfl⟩
      change f.toRingEquiv.toRingHom (U.elem l) = g.toRingEquiv.toRingHom (U.elem l)
      rw [← U.inside_val,hc,h,hc]
    exact AlgEquiv.ext (fun x => DFunLike.congr_fun hfg x)
  exact (Nat.card_le_card_of_injective c hi).trans choices_card

theorem bounded_field (P : Params) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧
      Module.finrank ℚ E ≤ 2^20 ∧ Nonempty (P.Data E) := by
  let K := AlgebraicClosure ℚ
  obtain ⟨U⟩ := exists_roots P K
  have hfin : Finite (Set.range U.val) := (Set.finite_range U.val).to_subtype
  let hd : FiniteDimensional ℚ U.fieldOf :=
    finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let hn : NumberField U.fieldOf := NumberField.of_module_finite ℚ _
  let hg : IsGalois ℚ U.fieldOf := { to_isSeparable := inferInstance, to_normal := U.normal }
  refine ⟨U.fieldOf,inferInstance,hn,hg,?_,⟨U.inside.data⟩⟩
  rw [← IsGalois.card_aut_eq_finrank]
  exact U.automorphisms

end ATG44.Roots
