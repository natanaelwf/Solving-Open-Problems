import Gram44

noncomputable section
namespace ATG44.Gram
open NumberField Erdos364 Matrix Finset
open scoped ComplexConjugate Classical
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E]

abbrev Ind (F E : Type) [Field F] [Field E] [Algebra F E] :=
  Fin 2 ⊕ (Gal(E/F) × Fin 4)

def row (r : 𝓞 E) (z : Fin 2 → 𝓞 E) : Ind F E → Fin 2 → 𝓞 E :=
  Sum.elim (first r) (fun a =>
    let f := RingOfIntegers.mapRingHom a.1.toRingEquiv.toRingHom
    four r (f (z 0)) (f (z 1)) a.2)

def rows (r : 𝓞 E) (z : Fin 2 → 𝓞 E) :
    Matrix (Fin (Fintype.card (Ind F E)) ⊕ Fin 2) (Fin 2) (𝓞 E) :=
  fun j => Sum.elim (fun i => row F r z ((Fintype.equivFin (Ind F E)).symm i)) (fun _ _ => 0) j

def index (τ : Gal(E/F)) : Fin (Fintype.card (Ind F E)) ⊕ Fin 2 :=
  .inl (Fintype.equivFin (Ind F E) (.inr (τ,0)))

lemma slot (r : 𝓞 E) (z : Fin 2 → 𝓞 E) (τ : Gal(E/F)) (j : Fin 2) :
    (rows F r z (index F τ) j : E) = τ (z j : E) := by
  simp only [rows,index,Sum.elim_inl,Equiv.symm_apply_apply,row,Sum.elim_inr]
  fin_cases j <;> rfl

def size (r : E) (a b : E) (σ : E →+* ℂ) : ℝ :=
  4 + ∑ τ : Gal(E/F), scale (σ r) (σ (τ a)) (σ (τ b))

lemma size_pos (r a b : E) (σ : E →+* ℂ) : 0 < size F r a b σ := by
  unfold size scale
  positivity

variable (r : 𝓞 E) (z : Fin 2 → 𝓞 E) (σ : E →+* ℂ)
def complexRow (k : Ind F E) (j : Fin 2) : ℂ := σ (row F r z k j)

lemma product :
    let T := (rows F r z).map fun a => σ a
    Tᴴ * T = ∑ k : Ind F E, prodRow (complexRow F r z σ k) := by
  intro T
  have h (k : Ind F E) (j : Fin 2) :
      T (.inl (Fintype.equivFin (Ind F E) k)) j = complexRow F r z σ k j := by
    change σ (rows F r z (.inl _) j) = _
    simp only [rows,Sum.elim_inl,Equiv.symm_apply_apply,complexRow]
  have hz (i j : Fin 2) : T (.inr i) j = 0 := by
    change σ (0:E) = _
    rw [map_zero]
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.sum_apply]
  simp only [Matrix.conjTranspose_apply,hz,star_zero,zero_mul,sum_const_zero,add_zero]
  rw [← Equiv.sum_comp (Fintype.equivFin (Ind F E))]
  apply Finset.sum_congr rfl
  intro k _
  rw [h,h]
  rfl

omit [NumberField F] [NumberField E] in
lemma first_eval (i : Fin 2) :
    complexRow F r z σ (.inl i) = first (σ r : ℂ) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [complexRow,row,first,map_ofNat]

omit [NumberField F] in
lemma four_eval (τ : Gal(E/F)) (i : Fin 4) :
    complexRow F r z σ (.inr (τ,i)) =
      four (σ r) (σ (τ (z 0))) (σ (τ (z 1))) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [complexRow,row,four,RingOfIntegers.mapRingHom_apply,map_ofNat]

lemma balanced (hr : (r:E)^2 = 3) :
    let T := (rows F r z).map fun a => σ a
    1 + Tᴴ * T = (size F (r:E) (z 0) (z 1) σ:ℂ) • form (σ r) := by
  dsimp only
  have hg : (σ r)^2 = 3 := by rw [← map_pow,hr,map_ofNat]
  have hc := CoverField.real_sqrt_three hg
  rw [product F r z σ,Fintype.sum_sum_type,Fintype.sum_prod_type,← add_assoc]
  simp_rw [first_eval F r z σ,four_eval F r z σ,first_sum hg hc,four_sum hg hc]
  rw [← Finset.sum_smul,← add_smul,size,Complex.ofReal_add,Complex.ofReal_sum]
  norm_num

end ATG44.Gram
