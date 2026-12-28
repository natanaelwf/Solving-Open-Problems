import Correcao
import Ehrhart
import Mathlib.Tactic.NormNum

/-! The integer certificate gives the coefficients over every field of characteristic zero. -/
noncomputable section
namespace HLTV
open Polynomial Triple
variable {b : List ℕ}

lemma scaled_coefficients {c d e : ℤ} (h : calculate b = ⟨c,d,e⟩) :
    (scaled (profile b) b.length).coeff 0 = c ∧
    (scaled (profile b) b.length).coeff 1 = d ∧
    (scaled (profile b) b.length).coeff 2 = e := by
  rw [calculate_eq,trunc] at h
  exact Triple.mk.inj h

theorem coefficient_values (K : Type) [Field K] {c d e : ℤ} (h : calculate b = ⟨c,d,e⟩) :
    (ehrhart K b).coeff 0 = (b.length.factorial:K)⁻¹ * (c:K) ∧
    (ehrhart K b).coeff 1 = (b.length.factorial:K)⁻¹ * (d:K) ∧
    (ehrhart K b).coeff 2 = (b.length.factorial:K)⁻¹ * (e:K) := by
  obtain ⟨h0,h1,h2⟩ := scaled_coefficients h
  simp only [ehrhart,coeff_C_mul,coeff_map,Int.coe_castRingHom,h0,h1,h2]
  trivial

theorem quadratic_values (K : Type) [Field K] {c d e : ℤ} (h : calculate b = ⟨c,d,e⟩) :
    (ehrhart K b).coeff 2 = (b.length.factorial:K)⁻¹ * (e:K) ∧
    mu b.length (ehrhart K b) 2 = (b.length.factorial:K)⁻¹ *
      ((e:K) - ((c:K)*(b.length.choose 2:K) +
        ((d:K) - (c:K)*(b.length:K)) * ((b.length-1:ℕ):K))) := by
  obtain ⟨h0,h1,h2⟩ := coefficient_values K h
  exact ⟨h2,by rw [mu_two,h0,h1,h2]; ring⟩

end HLTV
