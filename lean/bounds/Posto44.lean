import Custo44

noncomputable section
namespace ATG44
open NumberField Erdos364 CoverField Real
open scoped Classical BigOperators Matrix ComplexConjugate

variable {E : Type} [Field E] [NumberField E] {P : Params}

lemma denominator (x : E) : ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ ((N:E)*x) := by
  obtain ⟨d,hd,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd,?_⟩
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 d with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Int.cast_neg,neg_mul]
    exact hi.neg

omit [NumberField E] in
lemma int_root {r : E} (hr : r^2 = 3) : IsIntegral ℤ r := by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [hr]
  simpa using (isIntegral_natCast (R:=ℤ) (B:=E) 3)

namespace Params.Data
variable (X : P.Data E)

def rad : base X.r := ⟨X.r,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

lemma rad_sq : X.rad^2 = 3 := by
  apply (algebraMap (base X.r) E).injective
  rw [map_pow,map_ofNat]
  exact X.hr

def rootInt : 𝓞 (base X.r) := ⟨X.rad,int_root X.rad_sq⟩

lemma rootInt_sq : X.rootInt^2 = 3 := by
  apply Subtype.ext
  change algebraMap (𝓞 (base X.r)) (base X.r) (X.rootInt^2) =
    algebraMap (𝓞 (base X.r)) (base X.r) 3
  rw [map_pow,map_ofNat]
  exact X.rad_sq

lemma rootInt_map : algebraMap (base X.r) E (X.rootInt:base X.r) = X.r := rfl

omit [NumberField E] in
lemma not_real (h : X.Far) (σ : E →+* ℂ) : conj (σ X.Q) ≠ σ X.Q := by
  intro hc
  let W := X.map σ
  have hq : conj W.Q = W.Q := by rw [map_Q,hc]
  have hi : conj W.I = -W.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (W.i2.trans Complex.I_sq.symm) with e|e <;>
      rw [e] <;> simp
  have hr := real_sqrt_three W.hr
  have hz : conj W.ζ = W.r-W.ζ := by
    rw [I,map_sub,map_mul,map_ofNat,hr] at hi
    linear_combination hi/2
  have hnorm : ‖W.Q-W.ζ‖ = ‖W.Q-(W.r-W.ζ)‖ := by
    rw [← Complex.norm_conj (W.Q-W.ζ),map_sub,hq,hz]
  have hx : W.Q-W.ζ ≠ 0 := by
    intro e
    have he : W.I ≠ 0 := by intro he;have hh := W.i2;rw [he] at hh;norm_num at hh
    apply he
    have hy := (div_eq_iff W.denom).mp (sub_eq_zero.mp e : W.Y/(W.w+1) = W.ζ)
    unfold Y at hy
    unfold I
    linear_combination -hy
  have het : W.Q-(W.r-W.ζ) = -(W.Q-W.ζ)*W.w := by
    have he : W.Q*(W.w+1) = W.Y := div_mul_cancel₀ _ W.denom
    unfold Y at he
    linear_combination he
  rw [het,norm_mul,norm_neg] at hnorm
  have hu : ‖σ X.w‖ = 1 := mul_left_cancel₀ (norm_pos_iff.mpr hx).ne'
    (hnorm.symm.trans (mul_one _).symm)
  rcases h σ with ht|ht <;> linarith

lemma moves [IsGalois (base X.r) E] (h : X.Far) :
    ∃ τ : Gal(E/base X.r), τ X.Q ≠ X.Q := by
  by_contra! hh
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed X.Q).mpr hh
  have hm : X.Q ∈ base X.r := ha ▸ a.property
  let σ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  exact X.not_real h σ (base_real σ X.hr hm)

lemma rank [IsGalois (base X.r) E] (h : X.Far) {N : ℕ} (hn : 0 < N) :
    ∃ τ : Gal(E/base X.r),
      (N:E)*τ (N*X.Q) ≠ N*X.Q*τ N := by
  obtain ⟨τ,ht⟩ := X.moves h
  have he : (N:E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨τ,?_⟩
  rw [map_mul,← mul_assoc,mul_right_comm (N:E) X.Q]
  exact fun heq => ht (mul_left_cancel₀ (mul_ne_zero he ((map_ne_zero τ).mpr he)) heq)

lemma degree [IsGalois (base X.r) E] (h : X.Far) (hE : Module.finrank ℚ E ≤ 2^20) :
    2 ≤ Module.finrank (base X.r) E ∧ Fintype.card Gal(E/base X.r) ≤ 2^20 := by
  obtain ⟨τ,ht⟩ := X.moves h
  have hne : τ ≠ 1 := fun e => ht (e ▸ rfl)
  have h₀ : 1 < Fintype.card Gal(E/base X.r) :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨τ,1,hne⟩
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at h₀ ⊢
  have he := Module.finrank_mul_finrank ℚ (base X.r) E
  rw [base_degree X.hr] at he
  omega

end Params.Data
end ATG44
