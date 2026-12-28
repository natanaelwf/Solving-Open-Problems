import Inativo113
import Alturas44
import CoverFlags
import OAI.NumberTheory.Beal.Weighted

/-! Local distances are normalized by |p| = 1/p. At each place the label is fixed before the jet is chosen. -/
noncomputable section
namespace D113
open ATG44 Erdos364 NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Weighted
open CoverField Quadratic Real Filter
open scoped Classical
variable {E : Type} [Field E] [NumberField E]

namespace Point
variable (X : Point E) (v : FinPlace E)

def Certified := ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]) (J : Jet ℂ_[p] ℂ_[p]), (X.map σ).Valid J

def ap := v.abv (X.w^12-1) / (max 1 (v.abv X.w))^12 / v.abv 12
def hotPlace := X.ap v < (v.abv X.loss)^4
def adjust := X.ap v / (v.abv X.loss)^4
def mass := if X.hotPlace v then -log (X.adjust v) else 0
def charge := if X.hotPlace v then X.mass v/2 else log (v.abv X.loss)

lemma ap_hom {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hσ : (PPlace.ofHom p σ).val = v) :
    X.ap v = (X.map σ).near := by
  simp only [ap,near,dist12,map,abv_hom σ hσ,map_sub,map_pow,map_one,map_ofNat]

lemma hot_hom {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hσ : (PPlace.ofHom p σ).val = v) :
    X.hotPlace v ↔ (X.map σ).Active := by
  rw [hotPlace,Active,X.ap_hom v σ hσ,abv_hom σ hσ,map_natCast]
  rfl

lemma ap_pos : 0 < X.ap v := by
  obtain ⟨σ,hσ⟩ := realization v
  rw [X.ap_hom v σ hσ]
  exact (X.map σ).near_pos

lemma ap_lt (h : X.hotPlace v) : X.ap v < 1 :=
  lt_of_lt_of_le h (pow_le_one₀ (v.abv.nonneg _) (abv_nat v _))

lemma adjust_hom {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hσ : (PPlace.ofHom p σ).val = v) :
    X.adjust v = (X.map σ).adj := by
  rw [adjust,adj,rootCost,X.ap_hom v σ hσ,abv_hom σ hσ,map_natCast]
  rfl

lemma adjust_pos : 0 < X.adjust v :=
  div_pos (X.ap_pos v) (pow_pos (abv_nat_pos v X.loss_pos) 4)

lemma ap_le_adjust : X.ap v ≤ X.adjust v :=
  (le_div_iff₀ (pow_pos (abv_nat_pos v X.loss_pos) 4)).mpr
    (mul_le_of_le_one_right (X.ap_pos v).le (pow_le_one₀ (v.abv.nonneg _) (abv_nat v _)))

lemma adjust_lt (h : X.hotPlace v) : X.adjust v < 1 :=
  (div_lt_one (pow_pos (abv_nat_pos v X.loss_pos) 4)).mpr h

lemma mass_nonneg : 0 ≤ X.mass v := by
  unfold mass
  split
  · rename_i h
    exact neg_nonneg.mpr (log_nonpos (X.adjust_pos v).le (X.adjust_lt v h).le)
  · exact le_rfl

lemma charge_le : X.charge v ≤ X.mass v := by
  unfold charge
  split
  · linarith [X.mass_nonneg v]
  · exact (log_nonpos (v.abv.nonneg _) (abv_nat v _)).trans (X.mass_nonneg v)

lemma almost_cold : ∀ᶠ v in cofinite, ¬X.hotPlace v ∧ v.abv (X.loss:E) = 1 := by
  filter_upwards [eventual_unit (sub_ne_zero.mpr X.off),eventual_unit X.wn,
    eventual_unit (by norm_num : (12:E) ≠ 0),
    eventual_unit (Nat.cast_ne_zero.mpr X.loss_pos.ne' : (X.loss:E) ≠ 0)] with a h1 h2 h3 h4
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

end Point
end D113
