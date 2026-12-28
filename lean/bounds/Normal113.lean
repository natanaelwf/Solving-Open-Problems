import Norma113
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace D113
open NumberField IntermediateField
open scoped Classical
variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]

lemma faithful [IsNormalClosure ℚ K E] :
    Function.Injective (fun g : Gal(E/ℚ) => fun f : K →ₐ[ℚ] E => g.toAlgHom.comp f) := by
  intro g h eq
  let A : IntermediateField ℚ E :=
    { g.toAlgHom.equalizer h.toAlgHom with
      inv_mem' := by
        intro x hx
        change g x = h x at hx
        change g x⁻¹ = h x⁻¹
        rw [map_inv₀,map_inv₀,hx] }
  have hle : normalClosure ℚ K E ≤ A := by
    apply normalClosure_le_iff.mpr
    intro f y hy
    obtain ⟨x,rfl⟩ := hy
    exact DFunLike.congr_fun (congrFun eq f) x
  rw [(Algebra.IsAlgebraic.isNormalClosure_iff.mp inferInstance).2] at hle
  exact AlgEquiv.ext fun x => hle (show x ∈ (⊤ : IntermediateField ℚ E) from trivial)

lemma normal_field (K : Type) [Field K] [NumberField K] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : K →+* E),
      IsGalois ℚ E ∧ deg E ≤ deg K ^ deg K := by
  let L := AlgebraicClosure ℚ
  let f : K →ₐ[ℚ] L := IsAlgClosed.lift
  let : Nonempty (K →ₐ[ℚ] L) := ⟨f⟩
  let E := normalClosure ℚ K L
  let nf : NumberField E := NumberField.of_module_finite ℚ _
  let hg : IsGalois ℚ E := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let e : (K →ₐ[ℚ] E) ≃ (K →ₐ[ℚ] L) := normalClosure.algHomEquiv ℚ K L
  refine ⟨E,inferInstance,nf,(e.symm f).toRingHom,hg,?_⟩
  have hc : Nat.card (K →ₐ[ℚ] E) = deg K := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card]
  have h := Nat.card_le_card_of_injective _ (faithful (K:=K) (E:=E))
  rw [Nat.card_fun,hc,IsGalois.card_aut_eq_finrank] at h
  exact h

end D113
