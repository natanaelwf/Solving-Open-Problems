import Taxa113

noncomputable section
namespace D113
open ATG44 NumberField Erdos364 Real Relative Gram
open scoped Classical BigOperators Matrix ComplexConjugate
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E]

lemma scale_bound' {r x y : ℂ} {N : ℝ} (hr : r^2 = 3) (hx : ‖x‖ ≤ N)
    (hy : ‖y‖ ≤ N * 24) :
    scale r x y ≤ 2501*N^2 := by
  have hh : ‖r*x-2*y‖ ≤ 50*N := by
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul_of_nonneg_right (sqrt_three_le hr) (norm_nonneg x),hx,hy]
  unfold scale
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, pow_le_pow_left₀ (norm_nonneg _) hh 2]

lemma geom_bound (z : ℂ) :
    ‖z^12-1‖ ≤ (12*(max 1 ‖z‖)^11) * ‖z+1‖ := by
  have h : ‖∑ i ∈ Finset.range 12, (-z)^i‖ ≤ 12*(max 1 ‖z‖)^11 := by
    refine (norm_sum_le _ _).trans ?_
    have hh (i : ℕ) (hi : i ∈ Finset.range 12) : ‖(-z)^i‖ ≤ (max 1 ‖z‖)^11 := by
      rw [norm_pow,norm_neg]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa using Finset.sum_le_sum hh
  rw [← show (-z)^12 = z^12 by ring,← geom_sum_mul,norm_mul,neg_sub_left, norm_neg,add_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

namespace Point
variable (X : Point E) (F : Type) [Field F] [NumberField F] [Algebra F E]
  {B : ℝ} {R : ℕ}

lemma norm_Q (h : X.Gap B) (σ : E →+* ℂ) : ‖σ X.Q‖ ≤ 24 * exp B := by
  have hz : ‖σ X.ζ‖ = 1 := (X.map σ).zunit
  have hz' : ‖σ X.r-σ X.ζ‖ = 1 := (X.map σ).zunit'
  have hd := (map_ne_zero σ).mpr X.denom
  rw [Q,map_div₀,norm_div,div_le_iff₀ (norm_pos_iff.mpr hd),Y,map_add,map_mul,map_sub,
    map_add,map_one]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,hz,one_mul,hz']
  have hh := h σ
  rw [map_sub,map_pow,map_one] at hh
  have ha := hh.trans (mul_le_mul_of_nonneg_left (geom_bound _) (exp_pos _).le)
  have ht : max 1 ‖σ X.w‖ ≤ 12 * exp B * ‖σ X.w + 1‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < (max 1 ‖σ X.w‖)^11 by positivity)
    linarith only [ha]
  linarith only [ht,le_max_left 1 ‖σ X.w‖,le_max_right 1 ‖σ X.w‖]

lemma size_bound (h : X.Gap B) (hb : 0 ≤ B) {N : ℕ} (hn : 0 < N)
    (hk : Fintype.card Gal(E/F) ≤ R) (σ : E →+* ℂ) :
    size F X.r (N:E) (N*X.Q) σ ≤ 2^12 * (R:ℝ) * ((N:ℝ) * exp B)^2 := by
  have he : (σ X.r)^2 = 3 := by rw [← map_pow,X.hr,map_ofNat]
  have he1 := Real.one_le_exp hb
  have ht (τ : Gal(E/F)) : scale (σ X.r) (σ (τ (N:E))) (σ (τ (N*X.Q))) ≤
      2501*((N:ℝ)*exp B)^2 := by
    apply scale_bound' he
    · rw [map_natCast,map_natCast,Complex.norm_natCast]
      exact le_mul_of_one_le_right (by positivity) he1
    · rw [map_mul,map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast,
        mul_assoc,mul_comm (exp B)]
      exact mul_le_mul_of_nonneg_left (X.norm_Q h (σ.comp τ.toRingEquiv.toRingHom)) (by positivity)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun τ _ => ht τ)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hk' : (Fintype.card Gal(E/F):ℝ) ≤ R := by exact_mod_cast hk
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (Fintype.card_pos.trans_le hk)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  unfold size
  linarith only [hh,one_le_mul_of_one_le_of_one_le hR (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le hN he1) (n:=2)),
    mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 2501*((N:ℝ)*exp B)^2)]

lemma log_size (h : X.Gap B) (hb : 0 ≤ B) {N : ℕ} (hn : 0 < N)
    (hk : Fintype.card Gal(E/F) ≤ R) (σ : E →+* ℂ) :
    log (size F X.r (N:E) (N*X.Q) σ) ≤ 2*log N + (12+log R+2*B) := by
  have hR : 0 < R := Fintype.card_pos.trans_le hk
  have hh := log_le_log (size_pos _ _ _ _ _) (X.size_bound F h hb hn hk σ)
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_mul (by norm_num) (by positivity),log_pow] at hh
  push_cast at hh
  linarith only [hh,log2_le]

lemma flat_cost (s : Input F E) (h : X.Gap B) (hb : 0 ≤ B) {N : ℕ} (hn : 0 < N)
    (hk : Fintype.card Gal(E/F) ≤ R)
    (hm : ∀ σ, s.flatXi σ = ((size F X.r (N:E) (N*X.Q) σ:ℝ):ℂ) • form (σ X.r)) :
    s.flatJ ≤ 2*log N+(12+log R+2*B) := by
  unfold Input.flatJ
  apply Finset.expect_le Finset.univ_nonempty
  intro σ _
  have he : (σ X.r)^2=3 := by rw [← map_pow,X.hr,map_ofNat]
  rw [hm,det_form he,norm_pow,Complex.norm_real,Real.norm_of_nonneg (size_pos _ _ _ _ _).le,
    log_pow]
  push_cast
  linarith only [X.log_size F h hb hn hk σ]

end Point
end D113
