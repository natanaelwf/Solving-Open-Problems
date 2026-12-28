import Calculo

/-! Agreement of the integer table with the symbolic recurrence. -/
namespace HLTV.Triple
open Polynomial Finset

lemma fill_spec {α : Type} (z : α) (step : ℕ → (ℕ → α) → α)
    (P : ℕ → α → Prop) (n : ℕ)
    (h : ∀ i < n, ∀ old : ℕ → α, (∀ j < i, P j (old j)) → P i (step i old)) :
    ∀ i < n, P i (fill z step n i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    intro i hi
    rw [fill]
    by_cases he : i = n
    · subst i
      simpa using h n hi _ hh
    · simpa [he] using hh i (by omega)

lemma bin_eq {k l : ℕ} (h : l ≤ k) : bin k l = (k.choose l:ℤ) := by
  rw [bin,Nat.choose_eq_factorial_div_factorial h]

lemma partials_eq (a : ℕ → ℕ) : partials a = cap a := by
  funext m
  induction m with
  | zero => simp [partials]
  | succ m ih => rw [partials,cap_succ,ih]

lemma rising_zero (A m : ℕ) (hm : 0 < m) : (rising A m).c = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [rising,times]
    | succ m => rw [rising];simp [times,ih (by omega)]

lemma positiveProduct_eq (A m : ℕ) (x : Triple) (hm : 0 < m) :
    positiveProduct A m x = times (rising A m) x := by
  simp [positiveProduct,times,rising_zero A m hm]

lemma row_spec (a : ℕ → ℕ) (n k : ℕ) (rows : ℕ → ℕ → Triple)
    (h : ∀ l < k, ∀ j < n+1, rows l j = trunc (F a l j)) :
    ∀ j < n+1, row n (cap a) k rows j = trunc (F a k j) := by
  unfold row
  by_cases hk : k = 0
  · subst k
    intro j _
    rw [F_eq]
    simp only [beq_self_eq_true,↓reduceIte,trunc_C]
  simp only [beq_iff_eq,hk,↓reduceIte]
  apply fill_spec _ _ (fun j x => x = trunc (F a k j))
  intro j hj prev hp
  rw [F_eq,ite_eq_right hk]
  by_cases hjk : j < k
  · rw [ite_eq_left hjk,ite_eq_left hjk,trunc_neg,trunc_sum]
    congr 1
    apply total_congr
    intro l hl
    rw [h l hl j hj,bin_eq hl.le,trunc_scale]
  · rw [ite_eq_right hjk,ite_eq_right hjk,trunc_neg,trunc_sum]
    congr 1
    apply total_congr
    intro l hl
    rw [positiveProduct_eq _ _ _ (by omega),hp l hl,bin_eq hl.le,mul_assoc,trunc_scale,trunc_times,trunc_rise]

theorem result_eq (a : ℕ → ℕ) (n : ℕ) :
    result n (cap a) = trunc (scaled a n) := by
  have h := fill_spec (fun _ => const 0) (row n (cap a))
    (fun k r => ∀ j < n+1, r j = trunc (F a k j)) (n+1) (fun k _ => row_spec a n k)
  rw [result,scaled,trunc_sum]
  apply total_congr
  intro k hk
  rw [h k hk n (by omega),bin_eq (by omega : k ≤ n),trunc_scale]

theorem calculate_eq (b : List ℕ) :
    calculate b = trunc (scaled (profile b) b.length) := by
  rw [calculate,partials_eq,result_eq]

end HLTV.Triple
