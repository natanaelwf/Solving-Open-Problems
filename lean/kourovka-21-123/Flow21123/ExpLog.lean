import Flow21123.Formal
import Flow21123.OneVar

/-!
# Exponentials and logarithms of word polynomials

The one-variable identities are transported to word polynomials without constant term, and
Legendre's formula is used to control the denominators.
-/

namespace Flow
noncomputable section
open Finset

/-! ## Word polynomials -/

variable {ι : Type*} {i N p : ℕ} {f g : Poly ι}

lemma hi_aeval (hf : Hi 1 f) {P : Polynomial ℚ} (h : Polynomial.X^N ∣ P) :
    Hi N (Polynomial.aeval f P) := by
  obtain ⟨Q,rfl⟩ := h
  rw [map_mul,map_pow,Polynomial.aeval_X]
  exact (hf.pow N).right _

theorem log_exp (hf : Hi 1 f) (N : ℕ) : EqLow (N+1) (logP N (plusP N f)) f := by
  have := hi_aeval hf (OneVar.log_exp N)
  rwa [map_sub,map_logP,map_plusP,Polynomial.aeval_X] at this

theorem exp_log (hf : Hi 1 f) (N : ℕ) : EqLow (N+1) (plusP N (logP N f)) f := by
  have := hi_aeval hf (OneVar.exp_log N)
  rwa [map_sub,map_plusP,map_logP,Polynomial.aeval_X] at this

lemma Hi.plusP (h : Hi 1 f) (N : ℕ) : Hi 1 (Flow.plusP N f) :=
  Hi.sum fun j _ => ((h.pow _).mono (by omega)).scale _
lemma Hi.logP (h : Hi 1 f) (N : ℕ) : Hi 1 (Flow.logP N f) :=
  Hi.sum fun j _ => ((h.pow _).mono (by omega)).scale _

/-- Partial sums of different lengths agree in low degrees. -/
lemma plusP_tail (h : Hi 1 f) {N N' : ℕ} (h1 : i ≤ N+1) (h2 : i ≤ N'+1) :
    EqLow i (Flow.plusP N f) (Flow.plusP N' f) := by
  have key {k N : ℕ} (hk : k ≤ N) (hi : i ≤ k+1) : EqLow i (Flow.plusP N f) (Flow.plusP k f) := by
    unfold EqLow
    rw [Flow.plusP,← sum_range_add_sum_Ico _ hk,Flow.plusP,add_sub_cancel_left]
    exact Hi.sum fun j hj => ((h.pow _).mono (by have := (mem_Ico.mp hj).1; omega)).scale _
  rcases le_total N N' with h'|h'
  · exact (key h' h1).symm
  · exact key h' h2
lemma logP_tail (h : Hi 1 f) {N N' : ℕ} (h1 : i ≤ N+1) (h2 : i ≤ N'+1) :
    EqLow i (Flow.logP N f) (Flow.logP N' f) := by
  have key {k N : ℕ} (hk : k ≤ N) (hi : i ≤ k+1) : EqLow i (Flow.logP N f) (Flow.logP k f) := by
    unfold EqLow
    rw [Flow.logP,← sum_range_add_sum_Ico _ hk,Flow.logP,add_sub_cancel_left]
    exact Hi.sum fun j hj => ((h.pow _).mono (by have := (mem_Ico.mp hj).1; omega)).scale _
  rcases le_total N N' with h'|h'
  · exact (key h' h1).symm
  · exact key h' h2

/-! ## Denominators: Legendre's bound -/

theorem budget (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    (p-1) * padicValNat p j.factorial + 1 ≤ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  have aux (l : List ℕ) (hl : l.sum = 0) : Nat.ofDigits p l = 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.sum_cons, Nat.add_eq_zero_iff] at hl
      simp [Nat.ofDigits, hl.1, ih hl.2]
  have hd : (p.digits j).sum ≠ 0 := fun h => by
    have h' := aux _ h
    rw [Nat.ofDigits_digits] at h'
    omega
  rw [sub_one_mul_padicValNat_factorial]
  omega

lemma val_le (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    padicValNat p j ≤ padicValNat p j.factorial := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le (p:=p) (Nat.factorial_ne_zero j)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.dvd_factorial hj le_rfl))

lemma Adm.expTerm (hp : p.Prime) (hf : Adm p 1 f) {j : ℕ} (hj : 0 < j) :
    Adm p 1 (Flow.expTerm f j) := by
  have := hf.pow j
  rw [one_mul] at this
  exact this.scale (Zp.recip hp (Nat.factorial_ne_zero j)) (budget hp hj)

lemma Adm.plusP (hp : p.Prime) (hf : Adm p 1 f) (N : ℕ) : Adm p 1 (Flow.plusP N f) :=
  Adm.sum fun j _ => hf.expTerm hp (Nat.succ_pos j)

/-- For `i = 1` the bound is preserved, and for `i ≥ 2` every nonlinear term of the logarithm
gains at least one unit. -/
lemma Adm.logTerm (hp : p.Prime) (hi : 1 ≤ i) (hf : Adm p i f) (j : ℕ) :
    Adm p (i*(j+1)-j) (Flow.logTerm f j) := by
  have h1 := (Nat.mul_le_mul_left (p-1) (val_le hp (Nat.succ_pos j))).trans
    (Nat.le_of_succ_le_succ (budget hp (Nat.succ_pos j)))
  have h2 := Nat.mul_le_mul_right (j+1) hi
  refine (hf.pow (j+1)).scale (t:=padicValNat p (j+1)) ?_ (by simp only [Nat.succ_eq_add_one] at h1; omega)
  rw [mul_left_comm]
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (Zp.recip hp (Nat.succ_ne_zero j))

lemma Adm.logP (hp : p.Prime) (hi : 1 ≤ i) (hf : Adm p i f) (N : ℕ) : Adm p i (Flow.logP N f) :=
  Adm.sum fun j _ => (hf.logTerm hp hi j).mono (by
    have := Nat.mul_le_mul_right j hi
    rw [Nat.mul_succ]; omega)

end
end Flow
