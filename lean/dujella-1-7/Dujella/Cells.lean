import Dujella.Beta

/-! Each pair (a,b) represents an interval on the line a+b+1=r.
Its weighted integral is one. Distinct intervals at the same level are disjoint. -/
noncomputable section
namespace D17.Slice
open Set Real MeasureTheory

def level (p : Vec) := p.1+p.2+1
def cell (p : Vec) := Ioc ((p.1:ℝ)/level p) (((p.1:ℝ)+1)/level p)
def pulse (p : Vec) := (cell p).indicator (fun _ => (level p:ℝ))
def profile (S : Finset Vec) (y : ℝ) := ∑ p ∈ S, pulse p y
open Classical in
def levels (S : Finset Vec) (y : ℝ) := (S.filter fun p => y ∈ cell p).image level

theorem level_pos (p : Vec) : (0:ℝ) < level p := Nat.cast_pos.mpr (Nat.succ_pos _)

theorem cell_subset (p : Vec) : cell p ⊆ Ioc 0 1 := by
  have h := level_pos p
  apply Ioc_subset_Ioc (by positivity)
  rw [div_le_one h]
  simp [level]

theorem pulse_int (p : Vec) :
    IntegrableOn (pulse p) (Ioo 0 1) ∧ (∫ y in Ioo (0:ℝ) 1, pulse p y) = 1 := by
  have h := level_pos p
  have hm : MeasurableSet (cell p) := measurableSet_Ioc
  refine ⟨?_,?_⟩
  · exact ((integrableOn_const.mpr (.inr measure_Ioc_lt_top)).integrable_indicator hm).integrableOn
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,pulse,integral_indicator hm,
      Measure.restrict_restrict_of_subset (cell_subset p),setIntegral_const,
      cell,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr (by gcongr; linarith)),smul_eq_mul]
    field_simp

theorem profile_int (S : Finset Vec) :
    IntegrableOn (profile S) (Ioo 0 1) ∧ (∫ y in Ioo (0:ℝ) 1, profile S y) = S.card := by
  constructor
  · exact integrable_finset_sum S (f:=pulse) (fun p _ => (pulse_int p).1)
  · unfold profile
    rw [integral_finset_sum S (f:=pulse) (fun p _ => (pulse_int p).1)]
    simp [(pulse_int _).2]

theorem in_cell {y : ℝ} {p : Vec} : y ∈ cell p ↔
    (p.1:ℝ) < (level p:ℝ)*y ∧ (level p:ℝ)*y ≤ p.1+1 := by
  rw [cell,mem_Ioc,div_lt_iff₀' (level_pos p),le_div_iff₀' (level_pos p)]

theorem cell_unique {y : ℝ} {p q : Vec} (hp : y ∈ cell p) (hq : y ∈ cell q)
    (he : level p = level q) : p = q := by
  have h := in_cell.mp hp
  have h' := in_cell.mp hq
  rw [he] at h
  have h1 : p.1 < q.1+1 := by exact_mod_cast lt_of_lt_of_le h.1 h'.2
  have h2 : q.1 < p.1+1 := by exact_mod_cast lt_of_lt_of_le h'.1 h.2
  unfold level at he
  exact Prod.ext (by omega) (by omega)

theorem mem_levels {S : Finset Vec} {y : ℝ} {r : ℕ} :
    r ∈ levels S y ↔ ∃ p ∈ S, y ∈ cell p ∧ level p = r := by
  simp only [levels,Finset.mem_image,Finset.mem_filter,and_assoc]

theorem profile_levels (S : Finset Vec) (y : ℝ) :
    profile S y = ∑ r ∈ levels S y, (r:ℝ) := by
  classical
  unfold levels
  rw [Finset.sum_image (fun _ ha _ hb he =>
    cell_unique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he),Finset.sum_filter]
  simp [profile,pulse,Set.indicator]

theorem profile_nn (S : Finset Vec) (y : ℝ) : 0 ≤ profile S y := by
  rw [profile_levels]
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem level_sum (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, (r:ℝ)) = (n:ℝ)*(n+1)/2 := by
  have h1 : Finset.Icc 1 n ⊆ Finset.range (n+1) := by
    intro r hr
    simp at hr ⊢
    omega
  rw [Finset.sum_subset h1 (by
    intro r hr hn
    have h : r = 0 := by simp at hr hn; omega
    rw [h,Nat.cast_zero])]
  have h := Finset.sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at h
  have h' := congrArg (Nat.cast (R:=ℝ)) h
  push_cast at h'
  linarith only [h']

end D17.Slice
