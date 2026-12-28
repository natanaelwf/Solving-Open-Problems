import Inativo44
import CoverFlags
import OAI.NumberTheory.Beal.Weighted

/-! Local distances are normalized by |p| = 1/p. At each place the label is fixed before the jet is chosen. -/
noncomputable section
namespace ATG44
open Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Weighted
open CoverField Quadratic Real Filter
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {P : Params}

lemma abv_hom {v : FinPlace E} {p : Nat.Primes} (σ : E →+* ℂ_[p])
    (hσ : (PPlace.ofHom p σ).val = v) (x : E) : v.abv x = ‖σ x‖ := by
  subst v
  exact PPlace.abv_ofHom _ _ _

lemma abv_nat (v : FinPlace E) (n : ℕ) : v.abv (n:E) ≤ 1 := by
  obtain ⟨σ,hσ⟩ := realization v
  rw [abv_hom σ hσ,map_natCast]
  exact nat_norm _ _

lemma abv_nat_pos (v : FinPlace E) {n : ℕ} (hn : 0 < n) : 0 < v.abv (n:E) :=
  v.abv.pos (Nat.cast_ne_zero.mpr hn.ne')

lemma abv12 (v : FinPlace E) : v.abv 12 ≤ 1 := by simpa using abv_nat v 12

lemma eventual_unit {x : E} (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, v.abv x = 1 := by
  filter_upwards [(total_log x).eventually] with v h
  have ha := congrArg Real.exp h
  rwa [exp_log (v.abv.pos hx),exp_zero] at ha

namespace Params.Data
variable (X : P.Data E) (v : FinPlace E)

def ap := v.abv (X.w^12-1) / (max 1 (v.abv X.w))^12 / v.abv 12
def hotPlace := X.ap v < (v.abv P.loss)^4
def mass := if X.hotPlace v then -log (X.ap v) else 0
def charge := if X.hotPlace v then X.mass v/2 else log (v.abv P.loss)

lemma ap_hom {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hσ : (PPlace.ofHom p σ).val = v) :
    X.ap v = (X.map σ).near := by
  simp only [ap,near,dist12,map,abv_hom σ hσ,map_sub,map_pow,map_one,map_ofNat]

lemma hot_hom {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hσ : (PPlace.ofHom p σ).val = v) :
    X.hotPlace v ↔ (X.map σ).Active := by
  rw [hotPlace,Active,X.ap_hom v σ hσ,abv_hom σ hσ,map_natCast]

lemma ap_pos : 0 < X.ap v := by
  obtain ⟨σ,hσ⟩ := realization v
  rw [X.ap_hom v σ hσ]
  exact (X.map σ).near_pos

lemma ap_lt (h : X.hotPlace v) : X.ap v < 1 :=
  lt_of_lt_of_le h (pow_le_one₀ (v.abv.nonneg _) (abv_nat v _))

lemma mass_nonneg : 0 ≤ X.mass v := by
  unfold mass
  split
  · rename_i h
    exact neg_nonneg.mpr (log_nonpos (X.ap_pos v).le (X.ap_lt v h).le)
  · exact le_rfl

lemma charge_le : X.charge v ≤ X.mass v := by
  unfold charge
  split
  · linarith [X.mass_nonneg v]
  · exact (log_nonpos (v.abv.nonneg _) (abv_nat v _)).trans (X.mass_nonneg v)

lemma almost_cold : ∀ᶠ v in cofinite, ¬X.hotPlace v ∧ v.abv (P.loss:E) = 1 := by
  filter_upwards [eventual_unit (sub_ne_zero.mpr X.off),eventual_unit X.wn,
    eventual_unit (by norm_num : (12:E) ≠ 0),
    eventual_unit (Nat.cast_ne_zero.mpr P.loss_pos.ne' : (P.loss:E) ≠ 0)] with a h1 h2 h3 h4
  simp only [hotPlace,ap,h1,h2,h3,h4,max_self,one_pow,div_one,lt_self_iff_false,
    not_false_eq_true,and_self]

lemma total_mass : Total X.mass (wsum X.mass) := by
  apply total_wsum'
  filter_upwards [X.almost_cold] with a h
  exact ite_eq_right h.1

lemma label_exists : ∃ i : Fin 12, X.hotPlace v → v.abv (X.w-X.ζ^i.val) ≤ X.ap v := by
  by_cases h : X.hotPlace v
  · obtain ⟨σ,hσ⟩ := realization v
    obtain ⟨i,hi⟩ := (X.map σ).exists_close ((X.hot_hom v σ hσ).mp h)
    refine ⟨i,fun _ => ?_⟩
    rw [abv_hom σ hσ,map_sub,map_pow,X.ap_hom v σ hσ]
    exact hi
  · exact ⟨0,fun e => (h e).elim⟩

def idx := (X.label_exists v).choose

lemma idx_bound (h : X.hotPlace v) : v.abv (X.w-X.ζ^(X.idx v).val) ≤ X.ap v :=
  (X.label_exists v).choose_spec h

lemma idx_hom (h : X.hotPlace v) {p : Nat.Primes} (σ : E →+* ℂ_[p])
    (hσ : (PPlace.ofHom p σ).val = v) :
    ‖(X.map σ).w-(X.map σ).ζ^(X.idx v).val‖ ≤ (X.map σ).near := by
  have hh := X.idx_bound v h
  rw [abv_hom σ hσ,map_sub,map_pow,X.ap_hom v σ hσ] at hh
  exact hh

omit [NumberField E] in
lemma ratio_hom {p : Nat.Primes} (σ : E →+* ℂ_[p]) (i : Fin 12) :
    σ (flagRatio X.hr X.Q i) = flagRatio (X.map σ).hr (X.map σ).Q i := by
  let : Algebra E ℂ_[p] := σ.toAlgebra
  rw [X.map_Q]
  exact flagRatio_map X.hr (X.map σ).hr rfl X.Q i

lemma hot_ne_place (h : X.hotPlace v) : flagHot X.hr X.Q (X.idx v) ≠ 0 := by
  obtain ⟨σ,hσ⟩ := realization v
  have hh := (X.map σ).hot_ne _ ((X.hot_hom v σ hσ).mp h) (X.idx_hom v h σ hσ)
  have he : σ (flagHot X.hr X.Q (X.idx v)) = flagHot (X.map σ).hr (X.map σ).Q (X.idx v) := by
    rw [X.map_Q]
    simp only [flagHot,embed_eq,map_sub,map_mul,map_add,map_intCast,map]
  exact (map_ne_zero σ).mp (he ▸ hh : σ (flagHot X.hr X.Q (X.idx v)) ≠ 0)

end Params.Data
end ATG44
