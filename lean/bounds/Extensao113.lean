import Trio113
import Normal113
import Raiz113

noncomputable section
namespace D113
open NumberField
open scoped Classical
variable {K E L : Type} [Field K] [Field E] [Field L]

lemma Trio.map_map (P : Trio K) (f : K →+* E) (g : E →+* L) :
    (P.map f).map g = P.map (g.comp f) := rfl

variable [NumberField K]
lemma two_roots (x y : K) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : K →+* E) (u v : E),
      u^2 = f x ∧ v^2 = f y ∧ deg E ≤ 4*deg K := by
  obtain ⟨E,_,_,f,u,hu,hd⟩ := radical x (by decide : 0 < 2)
  obtain ⟨L,_,_,g,v,hv,hl⟩ := radical (f y) (by decide : 0 < 2)
  exact ⟨L,_,_,g.comp f,g u,v,by rw [←map_pow,hu];rfl,hv,by omega⟩

lemma Trio.small_cover (P : Trio K) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : K →+* E),
      Nonempty (P.map f).Cover ∧ deg E ≤ 192*deg K := by
  obtain ⟨F,_,_,f,s,t,hs,ht,hF⟩ := two_roots P.B P.G
  obtain ⟨L,_,_,g,o,i,ho,hi,hL⟩ := two_roots (3:F) (-1)
  rw [map_ofNat] at ho
  rw [map_neg,map_one] at hi
  have hz : ((o+i)/2)^2-o*((o+i)/2)+1=0 := by linear_combination (hi-ho)/4
  let Q := P.map (g.comp f)
  have hS : (g s)^2=Q.B := by rw [←map_pow,hs,show Q.B = _ from P.map_B (g.comp f)];rfl
  have hT : (g t)^2=Q.G := by rw [←map_pow,ht,show Q.G = _ from P.map_G (g.comp f)];rfl
  obtain ⟨E,_,_,j,w,hw,hE⟩ := radical (Q.A (g s) / Q.V (g t)) (by decide : 0 < 12)
  refine ⟨E,_,_,j.comp (g.comp f),?_,by omega⟩
  change Nonempty (Q.map j).Cover
  refine ⟨⟨j (g s),j (g t),j o,j ((o+i)/2),w,?_,?_,?_,?_,?_⟩⟩
  · rw [←map_pow,hS,Q.map_B j]
  · rw [←map_pow,hT,Q.map_G j]
  · rw [←map_pow,ho,map_ofNat]
  · simpa using congrArg j hz
  · rw [map_V,map_A,hw,←map_mul,div_mul_cancel₀ _ (Q.Vn hT)]

lemma Trio.normal_cover (P : Trio K) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : K →+* E),
      IsGalois ℚ E ∧ Nonempty (P.map f).Cover ∧ deg E ≤ (192*deg K)^(192*deg K) := by
  obtain ⟨L,_,_,f,⟨Y⟩,hL⟩ := P.small_cover
  obtain ⟨E,_,_,g,hg,hE⟩ := normal_field L
  refine ⟨E,_,_,g.comp f,hg,⟨Y.map g⟩,hE.trans ?_⟩
  exact (Nat.pow_le_pow_left hL _).trans
    (Nat.pow_le_pow_right (by have := deg_pos K;omega) hL)

variable [NumberField E]

lemma deg_le (f : K →+* E) : deg K ≤ deg E :=
  LinearMap.finrank_le_finrank_of_injective (show Function.Injective f.toRatAlgHom.toLinearMap from f.injective)

lemma extend (f : K →+* E) (σ : K →+* ℂ) :
    ∃ τ : E →+* ℂ, ∀ x, τ (f x) = σ x := by
  let : Algebra K E := f.toAlgebra
  let : Algebra K ℂ := σ.toAlgebra
  let : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  let τ : E →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨τ.toRingHom,τ.commutes⟩

end D113
