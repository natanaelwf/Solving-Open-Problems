import Posto44

noncomputable section
namespace ATG44.Params.Data
open Erdos364 NumberField Real Relative Gram CoverField
open scoped Classical BigOperators Matrix
variable {P : Params} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (X : P.Data E)

/-- Explicit cost of the construction over a Galois field of degree at most 2^20 containing the cover data. -/
theorem height_bound (spec : FlatInequality) (h : X.Far)
    (hE : Module.finrank ℚ E ≤ 2^20) :
    height X.w ≤ 4 * log P.loss + 105 := by
  have he : Limit P 27 = 4 * log P.loss + 105 := by unfold Limit;ring
  rw [← he]
  by_contra! hh
  let F := base X.r
  let : IsTotallyComplex E := totally_complex X.i2
  let : IsGalois (base X.r) E := IsGalois.tower_top_of_isGalois ℚ (base X.r) E
  obtain ⟨N,hN,hint⟩ := denominator X.Q
  obtain ⟨hk,hk'⟩ := X.degree h hE
  have hn : (N:E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let y : Fin 2 → 𝓞 E := ![⟨(N:E),isIntegral_natCast N⟩,⟨N*X.Q,hint⟩]
  let rr : 𝓞 E := ⟨X.r,int_root X.hr⟩
  have hz : y ≠ 0 := fun heq => hn (congrArg (fun f : Fin 2 → 𝓞 E => (f 0:E)) heq)
  have hs := X.stable X.rootInt_sq X.rootInt_map (X.stable_large h (by norm_num) hh)
  let S : Input F E :=
    { r := X.rootInt
      hr := X.rootInt_sq
      hF := base_degree X.hr
      hk := hk
      x := y
      x_ne_zero := hz
      rank := X.rank h hN
      flag := X.marker X.rootInt_sq
      fits := fun v => X.fits X.rootInt_sq X.rootInt_map v (x:=fun i => y i) hn rfl
      stable := hs
      finite := X.marker_finite X.rootInt_sq
      m := Fintype.card (Gram.Ind F E)
      L := Gram.rows F rr y
      slot := Gram.index F
      slot_eq := Gram.slot F rr y
      Ldummy := fun _ _ => rfl }
  have hmat (σ : E →+* ℂ) :
      S.flatXi σ = ((size F X.r (N:E) (N*X.Q) σ:ℝ):ℂ) • form (σ X.r) :=
    Gram.balanced F rr y σ X.hr
  have hfee := X.flat_fee X.rootInt_sq X.rootInt_map S
  apply hh.not_ge
  refine X.bounded X.rootInt_sq S h (by norm_num) hN rfl rfl (fun _ => rfl) ?_
    (X.flat_cost F S h hN hk' hmat) (spec S)
  intro v hv
  exact hfee v (fun _ => rfl) (fun σ => ⟨_,size_pos _ _ _ _ _,hmat σ⟩) hv

end ATG44.Params.Data
