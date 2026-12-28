import Selecao113
import Caixa113

noncomputable section
namespace D113
open ATG44 NumberField Erdos364 Real OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {H : ℝ}

lemma card_aut (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    Fintype.card Gal(E/ℚ) = deg E := by
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

lemma Selector.box_den (S : Selector E) (hH : 1 ≤ H) (hs : ∀ φ ∈ S.bad, Box (2*H) (S.b φ)) :
    Box (7*deg E*H) S.den := by
  have hc (u : Finset Gal(E/ℚ)) : (u.card:ℝ) ≤ deg E :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans (card_aut E).le)
  have hh : Box (S.bad.card*((2:ℕ)*(2*H+1))) (S.coeff S.bad) :=
    Box.prod fun φ h => ((hs φ h).sub ((hs φ h).map φ.toRingEquiv.toRingHom)).pow 2
  refine ((Box.nat _).mul hh).mono ?_
  push_cast
  have he := deg_one E
  nlinarith only [hc S.badᶜ,mul_le_mul_of_nonneg_right (hc S.bad)
    (show 0 ≤ 2*(2*H+1) by linarith),mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (deg E:ℝ))]

lemma pack {x : E} (hi : Box H x) (hn : x ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ 12 ∣ N ∧ log N ≤ 12+deg E*H ∧
      ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]), ‖(N:ℂ_[p])‖ ≤ ‖σ x‖ := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi.1)
  have hne : z ≠ 0 := by
    intro he
    rw [he,map_zero] at hz
    exact Algebra.norm_ne_zero_iff.mpr hn hz.symm
  have h0 := Int.natAbs_pos.mpr hne
  refine ⟨12*z.natAbs,by positivity,dvd_mul_right _ _,?_,?_⟩
  · have hh := prod_upper hi
    rw [prod_eq_nat hz] at hh
    push_cast
    rw [log_mul (by norm_num) (by positivity)]
    exact add_le_add (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)])
      ((log_le_iff_le_exp (by positivity)).mpr hh)
  intro p σ
  have hprod := Algebra.norm_eq_prod_automorphisms ℚ x
  rw [← hz,algebraMap_int_eq,eq_intCast,map_intCast] at hprod
  have he := congrArg (fun y => ‖σ y‖) hprod
  rw [map_intCast,map_prod,norm_prod] at he
  apply le_trans (dvd_norm (dvd_mul_left z.natAbs 12))
  have he' : ‖(z.natAbs:ℂ_[p])‖ = ‖(z:ℂ_[p])‖ := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg,norm_neg]
  rw [he',he,← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : Gal(E/ℚ)))]
  exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun ψ _ => atFinite σ (map_isIntegral_int ψ hi.1))

end D113
