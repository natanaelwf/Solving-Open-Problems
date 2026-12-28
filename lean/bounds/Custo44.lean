import Taxa44

noncomputable section
namespace ATG44
open NumberField Erdos364 Real Relative Gram
open scoped Classical BigOperators Matrix ComplexConjugate
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {P : Params}

lemma sqrt_three_le {r : ℂ} (hr : r^2 = 3) : ‖r‖ ≤ 2 := by
  have h := congrArg norm hr
  rw [norm_pow,Complex.norm_ofNat] at h
  nlinarith

lemma scale_bound {r x y : ℂ} {N : ℝ} (hr : r^2 = 3) (hx : ‖x‖ = N)
    (hy : ‖y‖ ≤ N * 3) :
    scale r x y ≤ 65*N^2 := by
  have hh : ‖r*x-2*y‖ ≤ 8*N := by
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul_of_nonneg_right (sqrt_three_le hr) (norm_nonneg x),hx,hy]
  unfold scale
  rw [hx]
  nlinarith [norm_nonneg (r*x-2*y)]

namespace Params.Data
variable (X : P.Data E) (F : Type) [Field F] [NumberField F] [Algebra F E]

lemma norm_Q (h : X.Far) (σ : E →+* ℂ) : ‖σ X.Q‖ ≤ 3 := by
  have hz : ‖σ X.ζ‖ = 1 := (X.map σ).zunit
  have hz' : ‖σ X.r-σ X.ζ‖ = 1 := (X.map σ).zunit'
  have hd := (map_ne_zero σ).mpr X.denom
  rw [Q,map_div₀,norm_div,div_le_iff₀ (norm_pos_iff.mpr hd),Y,map_add,map_mul,map_sub,
    map_add,map_one]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,hz,one_mul,hz']
  rcases h σ with ht|ht
  · have hh := norm_sub_norm_le (1:ℂ) (-(σ X.w))
    rw [norm_one,norm_neg,sub_neg_eq_add,add_comm] at hh
    linarith
  · have hh := norm_sub_norm_le (σ X.w) (-1:ℂ)
    rw [norm_neg,norm_one,sub_neg_eq_add] at hh
    linarith

lemma size_bound (h : X.Far) {N : ℕ} (hn : 0 < N)
    (hk : Fintype.card Gal(E/F) ≤ 2^20) (σ : E →+* ℂ) :
    size F X.r (N:E) (N*X.Q) σ ≤ 2^27 * (N:ℝ)^2 := by
  have he : (σ X.r)^2 = 3 := by rw [← map_pow,X.hr,map_ofNat]
  have ht (τ : Gal(E/F)) : scale (σ X.r) (σ (τ (N:E))) (σ (τ (N*X.Q))) ≤
      65*(N:ℝ)^2 := by
    apply scale_bound he
    · rw [map_natCast,map_natCast,Complex.norm_natCast]
    · rw [map_mul,map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (X.norm_Q h (σ.comp τ.toRingEquiv.toRingHom)) (by positivity)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun τ _ => ht τ)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hk' : (Fintype.card Gal(E/F):ℝ) ≤ 2^20 := by exact_mod_cast hk
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  unfold size
  linarith only [hh,one_le_pow₀ hN (n:=2),
    mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 65*(N:ℝ)^2)]

lemma log_size (h : X.Far) {N : ℕ} (hn : 0 < N)
    (hk : Fintype.card Gal(E/F) ≤ 2^20) (σ : E →+* ℂ) :
    log (size F X.r (N:E) (N*X.Q) σ) ≤ 2*log N + 27 := by
  have hh := log_le_log (size_pos _ _ _ _ _) (X.size_bound F h hn hk σ)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at hh
  push_cast at hh
  linarith only [hh,log2_le]

lemma flat_cost (s : Input F E) (h : X.Far) {N : ℕ} (hn : 0 < N)
    (hk : Fintype.card Gal(E/F) ≤ 2^20)
    (hm : ∀ σ, s.flatXi σ = ((size F X.r (N:E) (N*X.Q) σ:ℝ):ℂ) • form (σ X.r)) :
    s.flatJ ≤ 2*log N+27 := by
  unfold Input.flatJ
  apply Finset.expect_le Finset.univ_nonempty
  intro σ _
  have he : (σ X.r)^2=3 := by rw [← map_pow,X.hr,map_ofNat]
  rw [hm,det_form he,norm_pow,Complex.norm_real,Real.norm_of_nonneg (size_pos _ _ _ _ _).le,
    log_pow]
  push_cast
  linarith only [X.log_size F h hn hk σ]

end Params.Data
end ATG44
