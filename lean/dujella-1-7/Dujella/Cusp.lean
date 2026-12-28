import Dujella.Quadratic

/-! A uniform estimate at the thin ends of the cubic region. -/
noncomputable section
namespace D17
open Set

def region (x : ℝ) := {p : Vec | Pos p ∧ (cubic p : ℝ)^2 ≤ x^3}
def wing (x : ℝ) := {p ∈ region x | p.1 ≤ p.2}

private def g (x : ℝ) (i : ℕ) := 2 * √x * √(√x) * √(i:ℝ)
private def width (x : ℝ) (i : ℕ) := g x (i+1) - g x i

private lemma width_nn (x : ℝ) (i : ℕ) : 0 ≤ width x i := by
  apply sub_nonneg.mpr
  unfold g
  gcongr
  omega

private lemma wing_row {x : ℝ} (hx : 0 ≤ x) {p : Vec} (hp : p ∈ wing x) :
    p.1-1 ∈ Finset.range ⌊√x⌋₊ ∧ (p.2:ℝ) ≤ width x (p.1-1) := by
  obtain ⟨⟨⟨ha,hb⟩,hl⟩,hab⟩ := hp
  have h1 : (1:ℝ) ≤ p.1 := by exact_mod_cast (show 1 ≤ p.1 from ha)
  have h2 : (p.1:ℝ) ≤ p.2 := by exact_mod_cast hab
  have h3 : (p.1:ℝ)*p.2^2 ≤ (cubic p:ℝ) := by
    simp only [cubic,line]
    push_cast
    nlinarith [show 0 ≤ (p.1:ℝ)^2*p.2 by positivity]
  have h4 := (pow_le_pow_left₀ (by positivity) h3 2).trans hl
  have h5 : (p.1:ℝ)^2 ≤ x := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) hx (by decide : (3:ℕ) ≠ 0)).mp
    calc
      _ = ((p.1:ℝ)*p.1^2)^2 := by ring
      _ ≤ _ := le_trans (by gcongr) h4
  have ht := Nat.le_floor (Real.le_sqrt_of_sq_le h5)
  refine ⟨Finset.mem_range.mpr (by omega),?_⟩
  have h6 : (p.1:ℝ)*p.2^2 ≤ √x * x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (√x) x,Real.sq_sqrt hx]
    nlinarith only [h4]
  have h7 : √(p.1:ℝ)*(p.2:ℝ) ≤ √x*√(√x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hx,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    linarith
  have he : 1 ≤ 2*(√(p.1:ℝ)-√((p.1-1:ℕ):ℝ))*√(p.1:ℝ) := by
    have hb' := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (p.1-1))
    rw [Nat.cast_sub ha,Nat.cast_one] at hb'
    rw [Nat.cast_sub ha,Nat.cast_one]
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p.1),hb',
      sq_nonneg (√(p.1:ℝ)-√((p.1:ℝ)-1))]
  have hz : 0 ≤ √(p.1:ℝ)-√((p.1-1:ℕ):ℝ) := by
    apply sub_nonneg.mpr
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _))
  unfold width g
  rw [Nat.sub_add_cancel ha]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) p.2),
    mul_le_mul_of_nonneg_left h7 hz]

theorem wing_bound {x : ℝ} (hx : 0 ≤ x) :
    (wing x).Finite ∧ size (wing x) ≤ 2*x := by
  let m := ⌊√x⌋₊
  let rows (i : ℕ) := Icc 1 ⌊width x i⌋₊
  have hr (i : ℕ) : (rows i).Finite := finite_Icc _ _
  have sub {p : Vec} (hp : p ∈ wing x) : p.2 ∈ rows (p.1-1) :=
    ⟨hp.1.1.2,Nat.le_floor (wing_row hx hp).2⟩
  have hf : (wing x).Finite := by
    have ha := (Finset.range m).finite_toSet
    apply fin_inj (ha.prod (ha.biUnion (t:=rows) (fun i _ => hr i))) (fun p => (p.1-1,p.2))
    · exact fun p hp => ⟨(wing_row hx hp).1,mem_biUnion (wing_row hx hp).1 (sub hp)⟩
    · intro p hp q hq he
      have := hp.1.1.1
      have := hq.1.1.1
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (by omega) he.2
  refine ⟨hf,?_⟩
  rw [size_fibers hf (fun p => p.1-1) (Finset.range m) (fun _ hp => (wing_row hx hp).1)]
  calc
    _ ≤ ∑ i ∈ Finset.range m, width x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply le_trans (b:=size (rows i))
      · refine size_inj (hr i) Prod.snd ?_ ?_
        · exact fun p h => h.2 ▸ sub h.1
        · intro p hp q hq he
          have := hp.1.1.1.1
          have := hq.1.1.1.1
          have := hp.2
          have := hq.2
          exact Prod.ext (by omega) he
      · unfold rows; rw [size_Icc]
        exact Nat.floor_le (width_nn x i)
    _ = g x m := by
      unfold width
      rw [Finset.sum_range_sub]
      simp [g]
    _ ≤ 2*x := by
      calc
        _ ≤ 2 * √x * √(√x) * √(√x) := by
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (Real.sqrt_nonneg x)))
            (by positivity)
        _ = _ := by
          rw [mul_assoc,Real.mul_self_sqrt (Real.sqrt_nonneg _),mul_assoc,Real.mul_self_sqrt hx]

theorem region_bound {x : ℝ} (hx : 0 ≤ x) :
    (region x).Finite ∧ size (region x) ≤ 4*x := by
  obtain ⟨hf,hb⟩ := wing_bound hx
  have hh := hf.union (hf.image Prod.swap)
  have hsub : region x ⊆ wing x ∪ Prod.swap '' wing x := by
    intro p hp
    rcases le_total p.1 p.2 with h|h
    · exact Or.inl ⟨hp,h⟩
    · have he : cubic p.swap = cubic p := by simp [cubic,line,mul_comm,add_comm]
      exact Or.inr ⟨p.swap,⟨⟨⟨hp.1.2,hp.1.1⟩,by rw [he]; exact hp.2⟩,h⟩,rfl⟩
  refine ⟨hh.subset hsub, (size_le hh hsub).trans ((size_union_le _ _).trans ?_)⟩
  rw [size_image (s:=wing x) Prod.swap (fun _ _ _ _ h => congrArg Prod.swap h)]
  linarith
end D17
