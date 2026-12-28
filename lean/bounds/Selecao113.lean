import Traco113

/-! Double-root interpolation. The selector factors lie in the Galois field and their size depends only on the separating elements. -/
noncomputable section
namespace D113
open ATG44 NumberField Erdos364 OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical

structure Selector (E : Type) [Field E] [NumberField E] where
  bad : Finset Gal(E/ℚ)
  b : Gal(E/ℚ) → E
  int : ∀ φ ∈ bad, IsIntegral ℤ (b φ)
  moves : ∀ φ ∈ bad, b φ ≠ φ (b φ)
  fixes : ∀ ψ ∉ bad, ∀ φ ∈ bad, ψ (b φ) = b φ

namespace Selector
variable {E : Type} [Field E] [NumberField E] (S : Selector E)
  {p : Nat.Primes} (σ : E →+* ℂ_[p]) (J : Jet ℂ_[p] ℂ_[p])

def coeff (s : Finset Gal(E/ℚ)) := ∏ φ ∈ s, (S.b φ - φ (S.b φ))^2

def den := (S.badᶜ.card:E) * S.coeff S.bad

lemma int_den : IsIntegral ℤ S.den :=
  (isIntegral_natCast _).mul <| IsIntegral.prod _ fun φ h =>
    ((S.int φ h).sub (map_isIntegral_int φ (S.int φ h))).pow 2

lemma count_pos : 0 < S.badᶜ.card :=
  Finset.card_pos.mpr ⟨1,Finset.mem_compl.mpr fun h => S.moves 1 h rfl⟩

lemma den_ne : S.den ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr S.count_pos.ne')
  (Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero 2 (sub_ne_zero.mpr (S.moves i hi)))

variable [IsGalois ℚ E]

lemma twist_all (s : Finset Gal(E/ℚ)) (hs : s ⊆ S.bad) :
    ∃ α β, moment σ J α β ∧ (∀ ψ ∈ s, α ψ = 0 ∧ β ψ = 0) ∧
      ∀ ψ ∉ S.bad, α ψ = J.f (σ (S.coeff s)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,_,moment_base σ J,by simp,by simp [coeff]⟩
  | @insert φ s hφ ih =>
    obtain ⟨α,β,hm,hz,ha⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    have hi := hs (Finset.mem_insert_self φ s)
    have hb := S.int φ hi
    have hc := map_isIntegral_int φ hb
    refine ⟨_,_,(hm.twist hb hc).twist hb hc,?_,?_⟩
    · intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl|h
      · simp
      · simp [(hz ψ h).1,(hz ψ h).2]
    · intro ψ hψ
      rw [ha ψ hψ,S.fixes ψ hψ φ hi,coeff,coeff,Finset.prod_insert hφ]
      simp only [map_mul,map_pow,map_sub]
      ring

lemma control {u : E} (hu : IsIntegral ℤ u) (he : ∀ ψ ∉ S.bad, ψ u = u) :
    J.Controlled ‖σ S.den‖ (σ u) := by
  obtain ⟨α,β,hm,hz,ha⟩ := S.twist_all σ J S.bad (Finset.Subset.refl _)
  have hβ : ‖∑ ψ, β ψ‖ ≤ 1 := by
    have h1 := hm.2 1 isIntegral_one
    simp only [map_one,mul_one,Finset.sum_add_distrib] at h1
    have hd := J.good_one.2
    rw [sub_zero] at hd
    have ht := sum_small (s:=Finset.univ) (f:=fun ψ => α ψ*J.D 1)
      (fun ψ _ => Jet.mul_bound (hm.1 ψ) hd)
    simpa using Jet.plus ((norm_neg _).le.trans ht) h1
  have hv := hm.2 u hu
  have hi : ‖(∑ ψ, β ψ) * J.f (σ u)‖ ≤ 1 :=
    Jet.mul_bound hβ (by rw [J.iso];exact atFinite σ hu)
  have hsum : ∑ ψ : Gal(E/ℚ), (α ψ * J.D (σ (ψ u)) + β ψ * J.f (σ (ψ u))) =
      J.D (σ u)*J.f (σ S.den) + (∑ ψ, β ψ)*J.f (σ u) := by
    rw [Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    · rw [← Finset.sum_add_sum_compl S.bad,Finset.sum_eq_zero
        (s:=S.bad) (fun ψ h => by rw [(hz ψ h).1,zero_mul]),zero_add]
      calc
        _ = ∑ _ψ ∈ S.badᶜ, J.f (σ (S.coeff S.bad)) * J.D (σ u) := by
          apply Finset.sum_congr rfl
          intro ψ hψ
          have h := Finset.mem_compl.mp hψ
          rw [ha ψ h,he ψ h]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,den,map_mul,map_natCast,map_mul,map_natCast];ring
    · apply Finset.sum_congr rfl
      intro ψ _
      by_cases h : ψ ∈ S.bad
      · simp [(hz ψ h).2]
      · rw [he ψ h]
  rw [hsum] at hv
  have hd := Jet.plus hv ((norm_neg _).le.trans hi)
  rw [add_neg_cancel_right,norm_mul,J.iso] at hd
  exact ⟨atFinite σ hu,hd⟩

end Selector
end D113
