import Vertical113
import Extensao113

/-! Embeddings are partitioned by their restrictions to the height box of radius 2H. Each sufficiently large gap separates two embeddings. -/
noncomputable section
namespace D113
open NumberField Real
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {H T : ℝ}

def Agree (H : ℝ) (σ τ : K →+* ℂ) := ∀ u : K, Box (2*H) u → σ u = τ u

omit [NumberField K] in
lemma Agree.mono {σ τ : K →+* ℂ} (h : Agree T σ τ) (ht : H ≤ T) : Agree H σ τ :=
  fun u hu => h u (hu.mono (by linarith))

def span (d : ℕ) := 2^18*d^2

lemma rank_scale {d R : ℕ} (hd : 0 < d) (hr : R ≤ (192*d)^(192*d)) :
    30000*(R:ℝ)^3 ≤ (2:ℝ)^span d := by
  have hb : R ≤ 2^((192*d)*(192*d)) := by
    rw [pow_mul]
    exact hr.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
  have he : 15+(192*d)*(192*d)*3 ≤ span d := by
    unfold span
    nlinarith [show 1 ≤ d^2 by exact one_le_pow₀ hd]
  have h : 30000*R^3 ≤ 2^span d := by
    refine (Nat.mul_le_mul (show 30000 ≤ 2^15 by decide) (Nat.pow_le_pow_left hb 3)).trans ?_
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  exact_mod_cast h

omit [NumberField K] in
lemma selector (f : K →+* E) (H : ℝ) :
    ∃ S : Selector E, (∀ φ ∈ S.bad, Box (2*H) (S.b φ)) ∧
      ∀ ψ ∉ S.bad, ∀ u : K, Box (2*H) u → ψ (f u) = f u := by
  let I := Finset.univ.filter (fun ψ : Gal(E/ℚ) => ∃ u : K, Box (2*H) u ∧ f u ≠ ψ (f u))
  have he (φ : Gal(E/ℚ)) : ∃ u : K, φ ∈ I → Box (2*H) u ∧ f u ≠ φ (f u) := by
    by_cases h : φ ∈ I
    · obtain ⟨u,hu⟩ := (Finset.mem_filter.mp h).2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose b hb using he
  have hf (ψ : Gal(E/ℚ)) (hψ : ψ ∉ I) (u : K) (hu : Box (2*H) u) : ψ (f u) = f u := by
    by_contra hne
    exact hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,Ne.symm hne⟩)
  exact ⟨⟨I,fun φ => f (b φ),fun φ h => ((hb φ h).1.map f).1,fun φ h => (hb φ h).2,
    fun ψ hψ φ hφ => hf ψ hψ _ (hb φ hφ).1⟩,fun φ h => (hb φ h).1.map f,hf⟩

namespace Trio
variable {P : Trio K}

lemma Safe.map (hs : P.Safe H) (hH : 0 ≤ H) (f : K →+* E) : (P.map f).Safe H := by
  intro σ
  change _ ≤ ‖σ ((f P.r)^2)‖
  rw [←map_pow]
  have hd : (deg K:ℝ) ≤ deg E := Nat.cast_le.mpr (deg_le f)
  exact (exp_monotone (by nlinarith : -5*(deg E:ℝ)*H ≤ -5*(deg K:ℝ)*H)).trans (hs (σ.comp f))

omit [NumberField K] in
lemma root_box {u a x : K} (ha : Box H a) (hx : Box T x) (hH : 1 ≤ H) (ht : H ≤ T)
    (hu : u^2=a*x+1) : Box (2*T) u := by
  have he : Box (H+T+1) (u^2) := by
    rw [hu]
    exact (ha.mul hx).add (Box.one.mono (by linarith))
  exact he.root.mono (by linarith)

omit [NumberField K] in
lemma known (f : K →+* E) (h : P.Small H) (ht : H ≤ T) (hx : Box T P.x)
    (ha : ∀ σ τ : K →+* ℂ, Agree H σ τ → Agree T σ τ) :
    ∃ S : Selector E, (∀ φ ∈ S.bad, Box (2*H) (S.b φ)) ∧ (P.map f).Seen S := by
  obtain ⟨S,hb,hf⟩ := selector f H
  refine ⟨S,hb,?_⟩
  intro ψ hψ
  let σ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  have hh := ha ((σ.comp ψ.toRingEquiv.toRingHom).comp f) (σ.comp f)
    (fun u hu => congrArg σ (hf ψ hψ u hu))
  have hr (u : K) (hu : Box (2*T) u) : ψ (f u) = f u := σ.injective (hh u hu)
  have hH := h.large
  exact ⟨hr _ (h.a.mono (by linarith)),hr _ (h.b.mono (by linarith)),
    hr _ (h.c.mono (by linarith)),hr _ (hx.mono (by linarith)),
    hr _ (root_box h.a hx hH ht P.hr),hr _ (root_box h.b hx hH ht P.hy),
    hr _ (root_box h.c hx hH ht P.hz)⟩

theorem height_box (h : P.Small H) (hs : P.Safe H) (ht : H ≤ T) (hx : Box T P.x)
    (ha : ∀ σ τ : K →+* ℂ, Agree H σ τ → Agree T σ τ) :
    Box (2^span (deg K)*H) P.x := by
  obtain ⟨E,_,_,f,hg,⟨Y⟩,hd⟩ := P.normal_cover
  obtain ⟨S,hb,hf⟩ := known f h ht hx ha
  have h0 : 0 ≤ H := by linarith [h.large]
  have he := Y.vertical (h.map f) (hs.map h0 f) hf hb
  have he' := he.mono (mul_le_mul_of_nonneg_right (rank_scale (deg_pos K) hd) h0)
  refine ⟨h.x,fun σ => ?_⟩
  obtain ⟨τ,hτ⟩ := extend f σ
  rw [←hτ]
  exact he'.2 τ

end Trio
end D113
