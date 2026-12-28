import Lugares113

noncomputable section
namespace D113.Point
open ATG44 Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open CoverField Quadratic Real Filter
open scoped Classical Matrix
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E]  (X : Point E) {r : 𝓞 F} (hr : r^2 = 3)
  (hr' : algebraMap F E (r:F) = X.r) (v : FinPlace E)

def marker : Relative.Flag F where
  mat := if X.hotPlace v then flagMatrix hr (X.idx v)
    else if v.abv X.Q ≤ 1 then 1 else !![0,1;-1,0]
  det := by
    split
    · exact flagMatrix_det _ _
    · split
      · exact Matrix.det_one
      · simp [Matrix.det_fin_two]
  w := X.mass v
  c := X.mass v
  d := X.charge v
  w_nonneg := X.mass_nonneg v
  c_nonneg := X.mass_nonneg v
  d_le := X.charge_le v

omit [Algebra F E] in
lemma marker_finite : {v : FinPlace E | ¬(X.marker hr v).Null}.Finite := by
  have h : ∀ᶠ a : FinPlace E in cofinite, (X.marker hr a).Null := by
    filter_upwards [X.almost_cold] with a ha
    simp [Relative.Flag.Null,marker,charge,mass,ha.1,ha.2]
  exact eventually_cofinite.mp h

include hr' in
lemma embed_order (a : O) : algebraMap F E (orderMap hr a : F) = embed X.hr a := by
  rw [order_map hr,embed_eq,embed_eq,hr']

include hr' in
lemma alpha (h : X.hotPlace v) :
    (X.marker hr v).α E 0 = embed X.hr (basis (X.idx v)).x ∧
    (X.marker hr v).α E 1 = embed X.hr (basis (X.idx v)).y := by
  simp only [Relative.Flag.α,marker,ite_eq_left h]
  exact ⟨X.embed_order hr hr' _,X.embed_order hr hr' _⟩

include hr' in
lemma beta (h : X.hotPlace v) :
    (X.marker hr v).β E 0 = embed X.hr (basis (X.idx v)).u ∧
    (X.marker hr v).β E 1 = embed X.hr (basis (X.idx v)).v := by
  simp only [Relative.Flag.β,marker,ite_eq_left h]
  exact ⟨X.embed_order hr hr' _,X.embed_order hr hr' _⟩

variable {x : Fin 2 → E}
include hr' in
lemma slope_hot (h : X.hotPlace v) (hx : x 0 ≠ 0) (hxq : x 1 = x 0*X.Q) :
    (X.marker hr v).pivot x ≠ 0 ∧
    (X.marker hr v).slope x = flagRatio X.hr X.Q (X.idx v) := by
  obtain ⟨ha,hb⟩ := X.alpha hr hr' v h
  obtain ⟨hc,hd⟩ := X.beta hr hr' v h
  have hp : (X.marker hr v).pivot x = x 0 * flagHot X.hr X.Q (X.idx v) := by
    rw [Relative.Flag.pivot,hc,hd,hxq,flagHot];ring
  have he : (X.marker hr v).cross x = x 0 * flagError X.hr X.Q (X.idx v) := by
    rw [Relative.Flag.cross,ha,hb,hxq,flagError];ring
  rw [Relative.Flag.slope,hp,he,mul_div_mul_left _ _ hx]
  exact ⟨mul_ne_zero hx (X.hot_ne_place v h),rfl⟩

lemma slope_cold (h : ¬X.hotPlace v) (hx : x 0 ≠ 0) (hxq : x 1 = x 0*X.Q) :
    (X.marker hr v).pivot x ≠ 0 ∧
    (X.marker hr v).slope x = if v.abv X.Q ≤ 1 then X.Q else -X.Q⁻¹ := by
  by_cases hq : v.abv X.Q ≤ 1
  · simp [Relative.Flag.slope,Relative.Flag.cross,Relative.Flag.pivot,Relative.Flag.α,
      Relative.Flag.β,marker,h,hq,hxq,hx]
  · have hq0 : X.Q ≠ 0 := by intro e;rw [e,map_zero] at hq;exact hq zero_le_one
    have hp : (X.marker hr v).pivot x = x 0*X.Q := by
      simp [Relative.Flag.pivot,Relative.Flag.β,marker,h,hq,hxq]
    have he : (X.marker hr v).cross x = -x 0 := by
      simp [Relative.Flag.cross,Relative.Flag.α,marker,h,hq]
    rw [Relative.Flag.slope,hp,he,ite_eq_right hq]
    refine ⟨mul_ne_zero hx hq0,?_⟩
    rw [neg_div,← one_div,← mul_div_mul_left 1 X.Q hx,mul_one]

variable {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hσ : (PPlace.ofHom p σ).val = v)

include hσ in
lemma cold_ctrl (H : X.Certified) (J : Jet ℂ_[p] ℂ_[p]) (hg : J.Good (σ X.r)) :
    J.Controlled (v.abv X.loss)
      (σ (if v.abv X.Q ≤ 1 then X.Q else -X.Q⁻¹)) := by
  have hc := (X.map σ).ctrl_inactive (H σ J) hg
  rw [abv_hom σ hσ,map_natCast,abv_hom σ hσ]
  rw [slope0,X.map_Q] at hc
  by_cases h : ‖σ X.Q‖ ≤ 1
  · rw [ite_eq_left h] at hc ⊢
    exact hc
  · rw [ite_eq_right h] at hc ⊢
    rw [map_neg,map_inv₀]
    exact hc.neg (X.map σ).rpos (nat_norm _ _)

include hr' hσ in
lemma at_embedding (H : X.Certified) (hx : x 0 ≠ 0) (hxq : x 1 = x 0*X.Q) :
    let f := X.marker hr v
    f.pivot x ≠ 0 ∧ ‖σ (f.slope x)‖ ≤ exp (-f.c) ∧
      ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (r:F))) →
        ‖J.D (σ (f.slope x))‖ ≤ exp (-f.d) := by
  dsimp only
  rw [hr']
  by_cases h : X.hotPlace v
  · obtain ⟨hne,he⟩ := X.slope_hot hr hr' v h hx hxq
    have ha := (X.hot_hom v σ hσ).mp h
    have hi := X.idx_hom v h σ hσ
    have hc : (X.marker hr v).c = -log (X.map σ).adj := by
      rw [← X.adjust_hom v σ hσ]
      exact ite_eq_left h
    have hd : (X.marker hr v).d = -log (X.map σ).adj/2 := by
      change X.charge v = _
      rw [charge,ite_eq_left h]
      exact congrArg (· / 2) hc
    rw [he,X.ratio_hom σ,hc,neg_neg,exp_log (X.map σ).adj_pos,hd,show -(-log (X.map σ).adj / 2) = log (X.map σ).adj / 2 by ring,
      Real.exp_half,exp_log (X.map σ).adj_pos]
    refine ⟨hne,((X.map σ).ratio_bound _ ha hi).trans (X.map σ).near_le_adj,?_⟩
    intro J hg
    exact (X.map σ).jet_ratio _ ha hi (H σ J) hg
  · obtain ⟨hne,he⟩ := X.slope_cold hr v h hx hxq
    have hc : (X.marker hr v).c = 0 := ite_eq_right h
    have hd : (X.marker hr v).d = log (v.abv X.loss) := ite_eq_right h
    rw [he,hc,neg_zero,exp_zero,hd,exp_neg,exp_log (abv_nat_pos _ X.loss_pos)]
    refine ⟨hne,?_,?_⟩
    · have hg : (zeroJet ℂ_[p]).Good (σ X.r) := by
        refine ⟨?_,by simp [zeroJet]⟩
        change ‖(X.map σ).r‖ ≤ 1
        rw [← embed_root (X.map σ).hr]
        exact small _ _
      exact (X.cold_ctrl v σ hσ H _ hg).1
    intro J hg
    rw [← one_div (v.abv (X.loss:E)),le_div_iff₀ (abv_nat_pos _ X.loss_pos)]
    exact (X.cold_ctrl v σ hσ H J hg).2

omit [Algebra F E] in
lemma witness (v : FinPlace E) :
    ∃ p : Nat.Primes, ∃ σ : E →+* ℂ_[p], (PPlace.ofHom p σ).val = v :=
  ⟨v.resPrime, realization v⟩

def twin (f : Relative.Flag F) (r : 𝓞 F) (v : FinPlace E) (x : Fin 2 → E) : Prop :=
  f.pivot x ≠ 0 ∧ v.abv (f.slope x) ≤ exp (-f.c) ∧
    ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]), (PPlace.ofHom p σ).val = v →
      ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (r : F))) →
        ‖J.D (σ (f.slope x))‖ ≤ exp (-f.d)
lemma twin_eq (f : Relative.Flag F) : twin f r v x = f.Fits r v x := rfl

lemma fits_via (f : Relative.Flag F)
    (H : ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]), (PPlace.ofHom p σ).val = v →
      f.pivot x ≠ 0 ∧ ‖σ (f.slope x)‖ ≤ exp (-f.c) ∧
        ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (r:F))) →
          ‖J.D (σ (f.slope x))‖ ≤ exp (-f.d)) :
    twin f r v x := by
  obtain ⟨p,σ,hσ⟩ := witness v
  exact ⟨(H σ hσ).1, (abv_hom σ hσ (f.slope x)).le.trans (H σ hσ).2.1,
    fun τ hτ => (H τ hτ).2.2⟩

include hr' in
lemma fits (H : X.Certified) (hx : x 0 ≠ 0) (hxq : x 1 = x 0*X.Q) :
    (X.marker hr v).Fits r v x := by
  rw [← twin_eq]
  exact fits_via v _ (fun τ hτ => X.at_embedding hr hr' v τ hτ H hx hxq)

end D113.Point
