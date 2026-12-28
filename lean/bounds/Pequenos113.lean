import Faixas113
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elements of the first interval are distinct modulo a rational integer. -/
noncomputable section
namespace D113
open NumberField Real Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {x : K} {H : ℝ} {m : ℕ}

lemma large_embedding (hi : IsIntegral ℤ x) (hn : x ≠ 0) :
    ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  obtain ⟨σ,_,hs⟩ := exists_max_image univ (fun σ : K →+* ℂ => ‖σ x‖) univ_nonempty
  refine ⟨σ,?_⟩
  by_contra! h
  have ht := Finset.prod_le_prod₀ (s:=univ) (f:=fun τ : K →+* ℂ => ‖τ x‖)
    (g:=fun _ => ‖σ x‖) (fun _ _ => norm_nonneg _) hs
  rw [Finset.prod_const,card_univ,Embeddings.card] at ht
  exact (pow_lt_one₀ (norm_nonneg _) h (deg_pos K).ne').not_ge ((prod_lower hi hn).trans ht)

lemma mod_count (A : Finset K) (h : ∀ x ∈ A, Box H x) (hm : 2*exp H < m) :
    A.card ≤ m^deg K := by
  let I := Ideal.span {(m:𝓞 K)}
  let f : A → 𝓞 K := fun x => ⟨x.val,(h x x.property).1⟩
  let g : A → (𝓞 K ⧸ I) := fun x => Ideal.Quotient.mk I (f x)
  have hi : Function.Injective g := by
    intro a b e
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e : f a - f b ∈ I)
    have he := congrArg (algebraMap (𝓞 K) K) hz
    rw [map_sub,map_mul,map_natCast] at he
    change (a:K)-(b:K) = (m:K)*(z:K) at he
    by_cases hn : (z:K) = 0
    · rw [hn,mul_zero] at he
      exact Subtype.ext (sub_eq_zero.mp he)
    obtain ⟨σ,hσ⟩ := large_embedding z.property hn
    have ht := norm_sub_le (σ a) (σ b)
    rw [←map_sub,he,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
    have hl := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) hσ).trans ht
    rw [two_mul] at hm
    exact (hm.not_ge (hl.trans (add_le_add ((h a a.property).2 σ)
      ((h b b.property).2 σ)))).elim
  have hq : Nat.card (𝓞 K ⧸ I) = m^deg K := by
    change Ideal.absNorm I = _
    rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,RingOfIntegers.rank,
      Int.natAbs_pow,Int.natAbs_natCast]
  have hm' : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < 2*exp H).trans hm)
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (hq.symm ▸ (pow_pos hm' _).ne')
  rw [← hq,← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective g hi

def low (d : ℕ) := 2^((12*d+2)*d)

lemma first_range (A : Finset K) (h : ∀ x ∈ A, Box (threshold K 0) x) : A.card ≤ low (deg K) := by
  unfold low
  rw [pow_mul]
  apply mod_count A h
  have ht : 8*(deg K:ℝ) ≤ 12*deg K*log 2 := by
    linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : 0 ≤ (deg K:ℝ)),
      show 0 ≤ (deg K:ℝ) by positivity]
  have he : exp (threshold K 0) ≤ (2:ℝ)^(12*deg K) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow,threshold,pow_zero,mul_one]
    push_cast
    exact ht
  push_cast
  rw [pow_add]
  linarith only [he,exp_pos (threshold K 0)]

end D113
