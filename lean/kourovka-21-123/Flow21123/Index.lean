import Flow21123.TestRings
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# The divisibility test on the index

If the divisions in degree `j` of the action are omitted whenever `p ∤ j`, although `p ∣ j!`, the
operation is not associative. For every prime `p ≥ 5` this happens on `(ℤ/p^{p+1})²` with the
product `(0, p a₁ b₂)`, where the associator of `e, e, z` is `(0, 2 p^p)`.
-/

namespace Flow.Test
noncomputable section
open Finset

/-- The number of divisions prescribed by the test on the index. -/
def idx (p j : ℕ) : ℕ := if p ∣ j then val p j else 0

variable {p : ℕ}

lemma val_fits {A : Type*} [AddCommGroup A] {m n : ℕ} (B : Base A p m n) (hm : 2 ≤ m) : Fits (val p) := by
  intro j hj
  have h1 := two_val B hj
  have h2 := Nat.mul_le_mul_right (val p j) hm
  omega
lemma fits_val (hp : p.Prime) (h5 : 5 ≤ p) : Fits (val p) :=
  val_fits (setup hp h5 le_rfl 1 false).toBase le_rfl
lemma fits_idx (hp : p.Prime) (h5 : 5 ≤ p) : Fits (idx p) := by
  intro j hj
  unfold idx; split
  · exact fits_val hp h5 j hj
  · omega

lemma val_below (hp : p.Prime) {j : ℕ} (hj : j < p) : val p j = 0 :=
  padicValNat.eq_zero_of_not_dvd fun h => absurd (hp.dvd_factorial.mp h) (by omega)
lemma val_next (hp : p.Prime) : val p (p+1) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := padicValNat_factorial_mul_add (p:=p) 1 (n:=1) hp.one_lt
  rw [mul_one] at h1
  have h2 := padicValNat_factorial_mul (p:=p) 1
  rw [mul_one] at h2
  unfold val; rw [h1,h2]; simp

/-- The two rules differ in one coefficient. -/
lemma F_idx (hp : p.Prime) (h5 : 5 ≤ p) (x : R p (p+1)) :
    F 1 (val p) x - F 1 (idx p) x = cf p (p+1) (p+1) * p^p * x^(p+1) := by
  have hz : (p:R p (p+1))^(p+1) = 0 := zero_pow le_rfl
  have e (r : ℕ → ℕ) : F 1 r x =
      1 + ∑ i ∈ range (2*(p+1)+1), p * x * term 1 r x i := by rw [F,G,g,← mul_sum]; ring
  rw [e,e,add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single p]
  · have h1 : idx p (p+1) = 0 := if_neg fun h => by
      have := (Nat.dvd_add_right (dvd_refl p)).mp h
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
    rw [term,term,h1,val_next hp,one_mul,Nat.sub_zero]
    have h2 : (p:R p (p+1))^p = p * p^(p-1) := by rw [← pow_succ']; congr 1; omega
    have h3 : (p:R p (p+1)) * p^p = 0 := by rw [← pow_succ',hz]
    linear_combination (- (cf p (p+1) (p+1) * x^(p+1))) * h3 - cf p (p+1) (p+1) * x^(p+1) * h2
  · intro i hi hne
    have hb : (p-1) * val p (i+1) + 1 ≤ i+1 := budget hp (Nat.succ_pos i)
    rcases lt_trichotomy i p with h|h|h
    · have : idx p (i+1) = val p (i+1) := by
        unfold idx; split
        · rfl
        · rename_i hd
          have : i+1 < p := by
            rcases Nat.lt_or_ge (i+1) p with h'|h'
            · exact h'
            · exact absurd (by rw [show i+1 = p by omega]) hd
          rw [val_below hp this]
      rw [term,term,this,sub_self]
    · exact absurd h hne
    · -- both terms vanish
      have hv : p + val p (i+1) ≤ i := by
        by_contra hlt
        have h1 : i + 1 ≤ p + val p (i+1) := by omega
        obtain ⟨t,rfl⟩ : ∃ t, i = p+1+t := ⟨i-(p+1),by omega⟩
        obtain ⟨q,rfl⟩ : ∃ q, p = q+5 := ⟨p-5,by omega⟩
        have h2 : t+2 ≤ val (q+5) (q+5+1+t+1) := by omega
        have h3 := Nat.mul_le_mul_left (q+5-1) h2
        have h4 := (Nat.succ_le_succ h3).trans hb
        rw [show q+5-1 = q+4 by omega] at h4
        nlinarith
      have zero (r : ℕ → ℕ) (hr : r (i+1) ≤ val p (i+1)) : p * x * term 1 r x i = 0 := by
        have : (p:R p (p+1)) * p^(1*i-r (i+1)) = 0 := by rw [← pow_succ']; exact zero_pow (by omega)
        rw [term]; linear_combination x * cf p (p+1) (i+1) * x^i * this
      rw [zero _ le_rfl,zero _ (by unfold idx; split <;> omega),sub_self]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- By Wilson's theorem the coefficient of degree `p+1` is `-1` modulo `p`. -/
lemma cf_next (hp : p.Prime) : cf p (p+1) (p+1) * (p:R p (p+1))^p = -p^p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : (p+1).factorial / p^val p (p+1) = (p-1).factorial * (p+1) := by
    rw [val_next hp,pow_one,Nat.factorial_succ,← Nat.mul_factorial_pred hp.ne_zero]
    exact Nat.div_eq_of_eq_mul_left hp.pos (by ring)
  obtain ⟨q,hq⟩ : p ∣ (p-1).factorial * (p+1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma]; simp
  have h2 := cf_mul hp (p+1) (p+1)
  rw [h1] at h2
  have h3 : (((p-1).factorial * (p+1) : ℕ) : R p (p+1)) + 1 = p * q := by exact_mod_cast congrArg _ hq
  have h4 : (p:R p (p+1)) * p^p = 0 := by rw [← pow_succ']; exact zero_pow le_rfl
  linear_combination (-(p:R p (p+1))^p) * h2 + cf p (p+1) (p+1) * p^p * h3 + cf p (p+1) (p+1) * q * h4

/-- The associator defect in terms of the multiplier. -/
lemma idx_defect (hp : p.Prime) (h5 : 5 ≤ p) :
    F 1 (idx p) (2:R p (p+1)) - F 1 (idx p) 1 * F 1 (idx p) 1 = 2 * (p:R p (p+1))^p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h4 : (p:R p (p+1)) * p^p = 0 := by rw [← pow_succ']; exact zero_pow le_rfl
  have h1 := F_idx hp h5 (1:R p (p+1))
  have h2 := F_idx hp h5 (2:R p (p+1))
  have h3 := F_mul hp h5 le_rfl (N:=p+1) 1 1
  rw [cf_next hp] at h1 h2
  rw [one_add_one_eq_two] at h3
  obtain ⟨q,hq⟩ : (p:ℤ) ∣ 2^p - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card,sub_self]
  have h6 : (2:R p (p+1))^p - 2 = p * (q : R p (p+1)) := by exact_mod_cast congrArg (Int.cast (R:=R p (p+1))) hq
  have h7 : F 1 (val p) (1:R p (p+1)) = 1 + p * G 1 (val p) (1:R p (p+1)) := by rw [F,pow_one]
  have h8 : (p:R p (p+1))^p * p^p = 0 := by
    rw [← pow_add]; exact zero_pow (by omega)
  have e1 : F 1 (idx p) (1:R p (p+1)) = F 1 (val p) 1 + (p:R p (p+1))^p := by linear_combination -h1
  have e2 : F 1 (idx p) (2:R p (p+1)) = F 1 (val p) 2 + (p:R p (p+1))^p * 2^(p+1) := by linear_combination -h2
  rw [e1,e2,h3,pow_succ (2:R p (p+1)) p]
  linear_combination 2 * (p:R p (p+1))^p * h6 + 2 * (q:R p (p+1)) * h4 - 2*(p:R p (p+1))^p * h7 -
    2 * G 1 (val p) (1:R p (p+1)) * h4 - h8

lemma two_ne (hp : p.Prime) (h5 : 5 ≤ p) : 2 * (p:R p (p+1))^p ≠ 0 := by
  intro h
  have h1 : ((2 * p^p : ℕ) : R p (p+1)) = 0 := by push_cast; exact h
  have h2 := (ZMod.natCast_eq_zero_iff _ _).mp h1
  rw [pow_succ',Nat.mul_dvd_mul_iff_right (pow_pos hp.pos p)] at h2
  exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)

/-- **The index rule fails for every prime.** Whatever numbers of divisions are used in the orbit
series, the associator of `e = (1,0)`, `e`, `z = (0,1)` is `(0, 2 p^p) ≠ 0`. -/
theorem index_defect (hp : p.Prime) (h5 : 5 ≤ p) {m : ℕ} (hm : 2 ≤ m) {r : ℕ → ℕ}
    {W Ω : A p (p+1) → A p (p+1)} {V : A p (p+1) → A p (p+1) → A p (p+1)}
    (hf : Flexible (prod p (p+1) 1 false) p m r (idx p) W V) (hi : Function.RightInverse Ω W) :
    law Ω V (law Ω V (1,0) (1,0)) (0,1) - law Ω V (1,0) (law Ω V (1,0) (0,1)) = (0,2*(p:R p (p+1))^p) ∧
    law Ω V (law Ω V (1,0) (1,0)) (0,1) ≠ law Ω V (1,0) (law Ω V (1,0) (0,1)) := by
  obtain ⟨rfl,rfl⟩ := local_formulas hp le_rfl (hf.weaken hm)
  have hΩ (z : A p (p+1)) : (Ω z).1 = z.1 := by
    have := congrArg Prod.fst (hi z); exact this
  have h1 : law Ω (action false 1 (idx p)) (law Ω (action false 1 (idx p)) (1,0) (1,0)) (0,1) -
      law Ω (action false 1 (idx p)) (1,0) (law Ω (action false 1 (idx p)) (1,0) (0,1)) =
        (0,2*(p:R p (p+1))^p) := by
    simp only [law_eq,hΩ,Bool.false_eq_true,if_false,mul_zero,add_zero,zero_add,mul_one]
    refine Prod.ext (by simp) ?_
    change F 1 (idx p) (1+1) - F 1 (idx p) 1 * F 1 (idx p) 1 = _
    rw [one_add_one_eq_two]; exact idx_defect hp h5
  refine ⟨h1,fun h => two_ne hp h5 ?_⟩
  rw [h,sub_self] at h1
  exact (congrArg Prod.snd h1).symm

/-- The series with the index rule exist on these rings, and the orbit map is bijective. -/
theorem index_exists (hp : p.Prime) (h5 : 5 ≤ p) {m : ℕ} (hm : 2 ≤ m) (h2 : 2*m ≤ p-1) :
    ∃ W V, Flexible (prod p (p+1) 1 false) p m (idx p) (idx p) W V ∧ Function.Bijective W := by
  have D : Defined (prod p (p+1) 1 false) p m (p+1) :=
    { prime := hp, pos := by omega, two := h2, exponent := exponent, bounds := bounds le_rfl hm }
  have ht (a x w) (hw : D.Λ a w = (0,x)) (j : ℕ) : ∃ z, 0 < j →
      Allowed (prod p (p+1) 1 false) p m (idx p) a x j z := by
    by_cases hj : 0 < j
    · by_cases hd : p ∣ j
      · obtain ⟨z,hz⟩ := D.terms_exist hw hj
        refine ⟨z,fun _ => ?_⟩
        simpa only [Allowed,idx,if_pos hd] using hz
      · refine ⟨cf p (p+1) j • ((prod p (p+1) 1 false).L a ^ (j-1)) x,fun _ => ⟨0,x,by simp [idx,hd],
          by simp [idx,hd],?_⟩⟩
        rw [← Nat.cast_smul_eq_nsmul (R p (p+1)),smul_smul,cf_mul hp,one_smul,Nat.sub_zero]
    · exact ⟨0,fun h => absurd h hj⟩
  choose B hB using fun a j => ht a a _ (D.Λ_pt a) j
  choose C hC using fun a b j => ht a _ _ (D.Λ_vec a b) j
  have hr := fits_idx hp h5
  have weak {a x z : A p (p+1)} {j : ℕ} (h : Allowed (prod p (p+1) 1 false) p m (idx p) a x j z) :
      Allowed (prod p (p+1) 1 false) p 2 (idx p) a x j z := by
    obtain ⟨i,y,h3,h4⟩ := h
    exact ⟨i,y,(Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _).trans h3,h4⟩
  refine ⟨orbit false 1 (idx p),fun a x => action false 1 (idx p) a x,
    ⟨B,C,hB,hC,2*(p+1)+1,fun k hk a x => ?_⟩,orbit_bij hp le_rfl hr _ _⟩
  rw [local_sum hp le_rfl hr (fun j hj => weak (hB a j hj)) hk,
    local_sum hp le_rfl hr (fun j hj => weak (hC a x j hj)) hk,L]
  constructor
  · rfl
  · ext <;> simp [act,action,F,G]; ring

end
end Flow.Test
