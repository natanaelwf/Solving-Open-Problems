import Rede
import Avaliacao
import Magica

/-! Ehrhart polynomials over any field of characteristic zero. The conjecture is stated in terms of the geometric lattice count. -/
noncomputable section
namespace HLTV
open Finset Polynomial

def ehrhart (K : Type) [Field K] (b : List ℕ) : K[X] :=
  C ((b.length.factorial:K)⁻¹) *
    (scaled (profile b) b.length).map (Int.castRingHom K)

def MagicExpansion (b : List ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, (∑ i ∈ range (b.length+1), μ i * (t:ℝ)^i * (1+(t:ℝ))^(b.length-i)) = count b t

def MagicPositive (b : List ℕ) : Prop :=
  ∃ μ : ℕ → ℝ, (∀ i ≤ b.length, 0 ≤ μ i) ∧ MagicExpansion b μ

def Conjecture81 : Prop := ∀ b : List ℕ, 3 ≤ b.length → Positive b → MagicPositive b

variable {b : List ℕ} {K : Type} [Field K] [CharZero K]

theorem degree_ehrhart (K : Type) [Field K] (b : List ℕ) :
    (ehrhart K b).natDegree ≤ b.length :=
  (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (degree_scaled _ _))

theorem ehrhart_count (K : Type) [Field K] [CharZero K] (hb : Positive b) (t : ℕ) :
    eval (t:K) (ehrhart K b) = (count b t:K) := by
  have h := eval_map_apply (p:=scaled (profile b) b.length) (Int.castRingHom K) (t:ℤ)
  rw [eval_scaled (profile_anti b)] at h
  simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast] at h
  rw [ehrhart,eval_mul,eval_C,h,count_eq hb,inv_mul_cancel_left₀ (by
    exact_mod_cast b.length.factorial_ne_zero)]

theorem ehrhart_unique (hb : Positive b) (P : K[X])
    (hP : ∀ t : ℕ, eval (t:K) P = (count b t:K)) : P = ehrhart K b := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R:=K))).mono ?_
  rintro _ ⟨t,rfl⟩
  exact (hP t).trans (ehrhart_count K hb t).symm

theorem magic_iff (hb : Positive b) (μ : ℕ → ℝ) :
    MagicExpansion b μ ↔ magic b.length μ = ehrhart ℝ b := by
  have he (t : ℕ) : eval (t:ℝ) (magic b.length μ) =
      ∑ i ∈ range (b.length+1), μ i * (t:ℝ)^i * (1+(t:ℝ))^(b.length-i) := by
    simp only [magic,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,eval_add,eval_one,mul_assoc]
  constructor
  · intro h
    exact ehrhart_unique hb _ (fun t => (he t).trans (h t))
  · intro h t
    rw [←he,h,ehrhart_count ℝ hb]

theorem magic_exists (hb : Positive b) :
    MagicExpansion b (mu b.length (ehrhart ℝ b)) :=
  (magic_iff hb _).mpr (magic_mu _ (degree_ehrhart ℝ _))

theorem magic_unique (hb : Positive b) {μ : ℕ → ℝ} (he : MagicExpansion b μ)
    (i : ℕ) (hi : i ≤ b.length) : μ i = mu b.length (ehrhart ℝ b) i :=
  mu_unique _ _ ((magic_iff hb μ).mp he) i hi

theorem magic_fails (hb : Positive b) (hn : 2 ≤ b.length)
    (h : mu b.length (ehrhart ℝ b) 2 < 0) : ¬MagicPositive b := by
  rintro ⟨μ,hμ,he⟩
  exact (not_lt_of_ge (hμ 2 hn)) ((magic_unique hb he 2 hn).trans_lt h)

end HLTV
