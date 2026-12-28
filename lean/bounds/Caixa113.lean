import Alturas113

/-! A single box bounds all complex absolute values simultaneously. -/
noncomputable section
namespace D113
open NumberField Real
open scoped Classical
variable {K L : Type} [Field K] [Field L] {x y : K} {H T : ℝ}

def Box (H : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp H

namespace Box
lemma mono (h : Box H x) (ht : H ≤ T) : Box T x :=
  ⟨h.1,fun σ => (h.2 σ).trans (exp_monotone ht)⟩

lemma map (h : Box H x) (f : K →+* L) : Box H (f x) :=
  ⟨map_isIntegral_int f h.1,fun σ => h.2 (σ.comp f)⟩

lemma mul (h : Box H x) (g : Box T y) : Box (H+T) (x*y) := by
  refine ⟨h.1.mul g.1,fun σ => ?_⟩
  rw [map_mul,norm_mul,exp_add]
  exact mul_le_mul (h.2 σ) (g.2 σ) (norm_nonneg _) (exp_pos _).le

lemma neg (h : Box H x) : Box H (-x) :=
  ⟨h.1.neg,fun σ => by rw [map_neg,norm_neg];exact h.2 σ⟩

lemma add (h : Box H x) (g : Box H y) : Box (H+1) (x+y) := by
  refine ⟨h.1.add g.1,fun σ => ?_⟩
  rw [map_add,exp_add]
  exact (norm_add_le _ _).trans ((add_le_add (h.2 σ) (g.2 σ)).trans
    (by linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos H).le]))

lemma sub (h : Box H x) (g : Box H y) : Box (H+1) (x-y) := by
  rw [sub_eq_add_neg];exact h.add g.neg

lemma pow (h : Box H x) (n : ℕ) : Box (n*H) (x^n) := by
  refine ⟨h.1.pow _,fun σ => ?_⟩
  rw [map_pow,norm_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) _

lemma root (h : Box H (x^2)) : Box (H/2) x := by
  refine ⟨IsIntegral.of_pow (by decide : 0<2) h.1,fun σ => ?_⟩
  have hs := h.2 σ
  rw [map_pow,norm_pow] at hs
  have he : exp (H/2)^2 = exp H := by rw [sq,←exp_add,add_halves]
  nlinarith only [hs,he,exp_pos (H/2)]

lemma nat (n : ℕ) : Box n (n:K) :=
  ⟨isIntegral_natCast n,fun σ => by rw [map_natCast,Complex.norm_natCast]
                                    linarith [add_one_le_exp n]⟩

lemma one : Box 0 (1:K) := ⟨isIntegral_one,by simp⟩

lemma prod {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, Box H (f i)) :
    Box (s.card*H) (∏ i ∈ s, f i) := by
  refine ⟨IsIntegral.prod _ (fun i hi => (h i hi).1),fun σ => ?_⟩
  rw [map_prod,norm_prod,exp_nat_mul,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => (h i hi).2 σ)
end Box

variable [NumberField K]
abbrev deg (K : Type) [Field K] [NumberField K] := Module.finrank ℚ K

lemma deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := Module.finrank_pos
lemma deg_one (K : Type) [Field K] [NumberField K] : (1:ℝ) ≤ deg K := by
  exact_mod_cast deg_pos K

lemma prod_eq_nat {z : ℤ} (hz : (algebraMap ℤ ℚ) z = Algebra.norm ℚ x) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = (z.natAbs:ℝ) := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f x‖)
    (fun φ => ‖φ x‖) (fun _ => rfl),← norm_prod,← Algebra.norm_eq_prod_embeddings,
    ←hz,algebraMap_int_eq,eq_intCast,map_intCast,Complex.norm_intCast,
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma prod_lower (h : IsIntegral ℤ x) (hn : x ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ x‖ := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ h)
  have hne : z ≠ 0 := by
    intro he
    rw [he,map_zero] at hz
    exact Algebra.norm_ne_zero_iff.mpr hn hz.symm
  rw [prod_eq_nat hz]
  exact_mod_cast Int.natAbs_pos.mpr hne

lemma Box.lower (h : Box H x) (h0 : 0 ≤ H) (hn : x ≠ 0) (σ : K →+* ℂ) :
    exp (-(deg K:ℝ)*H) ≤ ‖σ x‖ := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := prod_lower h.1 hn
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ σ)] at he
  apply he.trans
  rw [mul_comm ‖σ x‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let s := Finset.univ.erase σ
  have ht := Finset.prod_le_prod₀ (s:=s) (f:=fun τ => ‖τ x‖) (g:=fun _ => exp H)
    (fun _ _ => norm_nonneg _) (fun i _ => h.2 i)
  rw [Finset.prod_const,← exp_nat_mul] at ht
  have hc : s.card ≤ deg K := Finset.card_le_univ _ |>.trans (Embeddings.card K ℂ).le
  exact ht.trans (exp_monotone (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h0))

lemma prod_upper (h : Box H x) :
    ∏ σ : K →+* ℂ, ‖σ x‖ ≤ exp (deg K * H) := by
  have ht := Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun σ : K →+* ℂ => ‖σ x‖)
    (g:=fun _ => exp H) (fun _ _ => norm_nonneg _) (fun i _ => h.2 i)
  rwa [Finset.prod_const,Finset.card_univ,Embeddings.card,← exp_nat_mul] at ht

end D113
