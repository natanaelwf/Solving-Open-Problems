import Capacidades
import Mathlib.Data.Finset.Max

/-! Mixed differences of the feasibility indicator. -/
noncomputable section
namespace HLTV
open Finset
open scoped Classical
variable {n : ℕ} {a : ℕ → ℕ} {t : ℕ} {z : Fin n → ℕ} {u : Finset (Fin n)}

def delta (a : ℕ → ℕ) (t : ℕ) (z : Fin n → ℕ) : ℤ :=
  ∑ u ∈ (supp z).powerset, if Good a t (down z u) then (-1:ℤ)^u.card else 0

lemma low_pair (ha : Antitone a) (hl : mass z ≤ t*cap a (supp z).card)
    {i : Fin n} (hmin : ∀ j ∈ supp z, z i ≤ z j) (hi : i ∉ u) :
    Good a t (down z u) ↔ Good a t (down z (insert i u)) := by
  constructor
  · intro h
    apply h.mono
    intro j
    by_cases he : j = i
    · subst j; simp [down,hi]
    · simp [down,he]
  intro h
  apply good_of_supported (supp_down z u)
  intro v hv
  by_cases hiv : i ∈ v
  · by_cases hsmall : z i ≤ t*a (v.erase i).card
    · have he : ∑ j ∈ v.erase i, down z u j =
          ∑ j ∈ v.erase i, down z (insert i u) j := by
        apply sum_congr rfl
        intro j hj
        simp [down,(mem_erase.mp hj).1]
      rw [←sum_erase_add _ _ hiv, he, ←card_erase_add_one hiv,cap_succ,Nat.mul_add]
      exact Nat.add_le_add (h _) (by simpa [down,hi] using hsmall)
    · have hv' := card_le_card hv
      have hh : t*a v.card ≤ z i := by
        have hc := card_le_card (erase_subset i v)
        exact (Nat.mul_le_mul_left _ (ha hc)).trans (by omega)
      have hb := cap_inc ha t hh hv'
      have hd : ((supp z).card - v.card)*z i ≤ ∑ j ∈ supp z \ v, z j := by
        rw [←card_sdiff_of_subset hv, ←Nat.nsmul_eq_mul, ←sum_const]
        exact sum_le_sum fun j hj => hmin j (mem_sdiff.mp hj).1
      have hs := sum_sdiff (f:=z) hv
      rw [mass_on (Subset.refl _)] at hs
      refine (sum_le_sum (s:=v) (f:=down z u) (g:=z) (fun j _ => Nat.sub_le _ _)).trans ?_
      omega
  · have he : ∑ j ∈ v, down z u j = ∑ j ∈ v, down z (insert i u) j := by
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ i := by rintro rfl;contradiction
      simp [down,hne]
    rw [he]
    exact h _

lemma delta_low (ha : Antitone a) (hk : (supp z).Nonempty)
    (hl : mass z ≤ t*cap a (supp z).card) : delta a t z = 0 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (supp z) z hk
  unfold delta
  rw [←insert_erase hi, sum_powerset_insert (notMem_erase _ _), ←sum_add_distrib]
  apply sum_eq_zero
  intro u hu
  have hn : i ∉ u := fun h => notMem_erase _ _ (mem_powerset.mp hu h)
  rw [←low_pair ha hl hmin hn,card_insert_of_notMem hn,pow_succ]
  split <;> ring

lemma delta_high (hh : t*cap a (supp z).card + (supp z).card < mass z) :
    delta a t z = 0 := by
  apply sum_eq_zero
  intro u hu
  apply ite_eq_right
  intro hg
  have hs := mem_powerset.mp hu
  have he := mass_up (down z u) u
  rw [up_down hs] at he
  have hm := hg (supp z)
  rw [mass_on (supp_down z u)] at hm
  have hc := card_le_card hs
  omega

end HLTV
