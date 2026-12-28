import Caixa113
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace D113
open NumberField IntermediateField Polynomial
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma radical (x : K) {n : ℕ} (hn : 0<n) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : K →+* E) (y : E),
      y^n = f x ∧ deg E ≤ deg K*n := by
  let L := AlgebraicClosure K
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L x) hn
  have hi := Algebra.IsIntegral.isIntegral (R:=K) y
  let : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hi
  let nf : NumberField K⟮y⟯ := NumberField.of_module_finite K _
  refine ⟨K⟮y⟯,inferInstance,nf,algebraMap K K⟮y⟯,⟨y,mem_adjoin_simple_self K y⟩,?_,?_⟩
  · apply Subtype.ext
    exact hy
  · have hd : minpoly K y ∣ X^n - C x :=
      minpoly.dvd _ _ (by rw [map_sub,map_pow,aeval_X,aeval_C,hy,sub_self])
    have he := natDegree_le_of_dvd hd (monic_X_pow_sub_C x hn.ne').ne_zero
    rw [natDegree_X_pow_sub_C] at he
    unfold deg
    rw [← Module.finrank_mul_finrank ℚ K K⟮y⟯,adjoin.finrank hi]
    exact Nat.mul_le_mul_left _ he

end D113
