import Lugares113

/-! A linear moment in jets of algebraic integers. Starting with the trace, multiply by b and subtract an integral scalar to eliminate an unwanted automorphism. -/
noncomputable section
namespace D113
open ATG44 NumberField Erdos364 OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
  (σ : E →+* ℂ_[p]) (J : Jet ℂ_[p] ℂ_[p])

lemma atFinite {u : E} (hu : IsIntegral ℤ u) : ‖σ u‖ ≤ 1 := by
  rw [← abv_hom σ (v:=(PPlace.ofHom p σ).val) rfl]
  exact FinPlace.abv_le_one _ (⟨u,hu⟩ : 𝓞 E)

lemma sum_small {ι : Type*} {s : Finset ι} {f : ι → ℂ_[p]}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Jet.plus (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj =>
      hf j (Finset.mem_insert_of_mem hj)))

lemma track_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ_[p]}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    J.Tracks (∑ i ∈ s, f i) (∑ i ∈ s, J.D (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [Jet.Tracks,J.D_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact Jet.Tracks.add ⟨hf i (Finset.mem_insert_self _ _),by simp⟩
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

variable [IsGalois ℚ E]
lemma trace_small {u : E} (hu : IsIntegral ℤ u) :
    ‖∑ ψ : Gal(E/ℚ), J.D (σ (ψ u))‖ ≤ 1 := by
  have h := track_sum J (s:=Finset.univ) (f:=fun ψ : Gal(E/ℚ) => σ (ψ u))
    (fun ψ _ => atFinite σ (map_isIntegral_int ψ hu))
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L:=ℚ) hu)
  apply h.solve
  rw [← map_sum,← trace_eq_sum_automorphisms,←hz]
  rw [algebraMap_int_eq,eq_intCast,map_intCast,map_intCast]
  exact intCast_mem J.integral z

def moment (α β : Gal(E/ℚ) → ℂ_[p]) : Prop :=
  (∀ ψ, ‖α ψ‖ ≤ 1) ∧ ∀ u : E, IsIntegral ℤ u →
    ‖∑ ψ : Gal(E/ℚ), (α ψ * J.D (σ (ψ u)) + β ψ * J.f (σ (ψ u)))‖ ≤ 1

lemma moment_base : moment σ J (fun _ => 1) (fun _ => 0) :=
  ⟨fun _ => norm_one.le,fun _ hu => by simpa using trace_small σ J hu⟩

variable {σ J} {α β : Gal(E/ℚ) → ℂ_[p]} {b c : E}

omit [IsGalois ℚ E] in
lemma moment.twist (h : moment σ J α β) (hb : IsIntegral ℤ b) (hc : IsIntegral ℤ c) :
    moment σ J
      (fun ψ => α ψ * (J.f (σ (ψ b))-J.f (σ c)))
      (fun ψ => β ψ * (J.f (σ (ψ b))-J.f (σ c)) + α ψ * J.D (σ (ψ b))) := by
  have hb' (ψ : Gal(E/ℚ)) := atFinite σ (map_isIntegral_int ψ hb)
  have hc' : ‖J.f (σ c)‖ ≤ 1 := by rw [J.iso];exact atFinite σ hc
  constructor
  · intro ψ
    refine Jet.mul_bound (h.1 ψ) ?_
    rw [sub_eq_add_neg]
    exact Jet.plus (by rw [J.iso];exact hb' ψ) (by rw [norm_neg];exact hc')
  intro u hu
  have hu' (ψ : Gal(E/ℚ)) := atFinite σ (map_isIntegral_int ψ hu)
  let err (ψ : Gal(E/ℚ)) := α ψ * (J.D (σ (ψ b)*σ (ψ u)) -
    J.f (σ (ψ b))*J.D (σ (ψ u))-J.f (σ (ψ u))*J.D (σ (ψ b)))
  have herr : ‖∑ ψ, err ψ‖ ≤ 1 := by
    apply sum_small
    intro ψ _
    refine Jet.mul_bound (h.1 ψ) ((J.mul _ _).trans ?_)
    rw [← norm_mul]
    exact Jet.mul_bound (hb' ψ) (hu' ψ)
  have h₁ := h.2 (b*u) (hb.mul hu)
  have h₂ := Jet.mul_bound hc' (h.2 u hu)
  rw [Finset.mul_sum] at h₂
  have hs := Jet.plus (Jet.plus h₁ (show ‖-(_ : ℂ_[p])‖ ≤ 1 from
    (norm_neg _).le.trans h₂)) ((norm_neg _).le.trans herr)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib] at hs
  convert hs using 2
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [map_mul,err]
  ring

end D113
