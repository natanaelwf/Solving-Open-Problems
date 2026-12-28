import Ehrhart

/-! Both the dimension and the degree equal the length of b. -/
noncomputable section
namespace HLTV
open Finset Polynomial
variable {b : List ℕ}

private lemma cap_pos (hb : Positive b) (hn : 2 ≤ b.length) {k : ℕ} (hk : 0 < k) :
    1 ≤ cap (profile b) k := by
  apply le_trans _ (cap_mono (profile b) (show 1 ≤ k from hk))
  have h := List.length_le_sum_of_one_le b hb
  rw [cap_succ,cap_zero,zero_add]
  simp [profile]
  omega

theorem full_dimension (hb : Positive b) (hn : 2 ≤ b.length) :
    affineSpan ℝ (polytope b) = ⊤ := by
  rw [polytope_eq_region hb]
  let u : Fin b.length → ℝ := fun _ => 1
  have hu : u ∈ region b := ⟨fun _ => le_rfl,fun _ => by simp [u]⟩
  have hv (j : Fin b.length) : (Pi.single j 1 : Fin b.length → ℝ) ∈ vectorSpan ℝ (region b) := by
    have hj : Pi.single j 1 + u ∈ region b := by
      constructor
      · intro i
        simp [u,Pi.single_apply]
        split <;> norm_num
      · intro s
        simp only [Pi.add_apply,u,add_sub_cancel_right,Pi.single_apply]
        rw [sum_ite_eq']
        split
        next h => exact_mod_cast cap_pos hb hn (card_pos.mpr ⟨j,h⟩)
        next => exact Nat.cast_nonneg _
    simpa using vsub_mem_vectorSpan ℝ hj hu
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ _ _ ⟨u,hu⟩).mpr
  rw [Submodule.eq_top_iff']
  intro x
  have he : x = ∑ i, x i • (Pi.single i 1 : Fin b.length → ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i))

lemma lower_count (hb : Positive b) (hn : 2 ≤ b.length) (t : ℕ) :
    t^b.length ≤ count b (b.length*t) := by
  rw [count_eq hb]
  let box := Fintype.piFinset (fun _ : Fin b.length => range t)
  have hbox : box.card = t^b.length := by simp [box,Fintype.card_piFinset]
  rw [←hbox]
  apply card_le_card
  intro x hx
  refine mem_points.mpr ⟨subset_univ _,?_⟩
  rw [Fintype.mem_piFinset] at hx
  intro s
  by_cases hs : s = ∅
  · simp [hs]
  have hle : s.card ≤ b.length := by simpa using card_le_univ s
  have hc := cap_pos hb hn (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
  calc
    _ ≤ ∑ _i ∈ s, t := sum_le_sum fun i _ => (mem_range.mp (hx i)).le
    _ = s.card*t := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ b.length*t := Nat.mul_le_mul_right _ hle
    _ ≤ _ := Nat.le_mul_of_pos_right _ hc

private lemma degree_lower (p : ℝ[X]) (n : ℕ)
    (h : ∀ t : ℕ, (t:ℝ)^n ≤ eval ((n:ℝ)*t) p) : n ≤ p.natDegree := by
  by_contra! hdeg
  let B := ∑ i ∈ range (p.natDegree+1), |p.coeff i * (n:ℝ)^i|
  obtain ⟨t,ht⟩ := exists_nat_gt (max B 1)
  have ht1 := (le_max_right B 1).trans ht.le
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans_le ht1
  have htB := (le_max_left B 1).trans_lt ht
  have he : eval ((n:ℝ)*t) p ≤ B * (t:ℝ)^p.natDegree := by
    unfold B
    conv => lhs;arg 2;rw [p.as_sum_range_C_mul_X_pow]
    rw [eval_finsetSum,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht0.le _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (Nat.le_of_lt_succ (mem_range.mp hi)))
        (abs_nonneg _))
  have hf := ((h t).trans he).trans_lt (mul_lt_mul_of_pos_right htB (pow_pos ht0 _))
  rw [←pow_succ'] at hf
  exact (not_lt_of_ge (pow_le_pow_right₀ ht1 hdeg)) hf

theorem exact_degree (hb : Positive b) (hn : 2 ≤ b.length) :
    (ehrhart ℝ b).natDegree = b.length := by
  apply le_antisymm (degree_ehrhart _ _) (degree_lower _ _ ?_)
  intro t
  rw [←Nat.cast_mul,ehrhart_count ℝ hb]
  exact_mod_cast lower_count hb hn t

end HLTV
