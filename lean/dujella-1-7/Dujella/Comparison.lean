import Dujella.Radius

/-! Upper and lower sums for the area. Shifting both coordinates by one
bounds the lattice discrepancy, provided the two axes are counted separately. -/
noncomputable section
namespace D17.Slice
open Real Set

def up (p : Vec) : Vec := (p.1+1,p.2+1)
def high (x : ℝ) := {p : Vec | up p ∈ region x}
def low (x : ℝ) :=
  region x ∪ (({0} : Set ℕ) ×ˢ Iio ⌊err x⌋₊ ∪ Iio ⌊err x⌋₊ ×ˢ ({0} : Set ℕ))

variable {x y : ℝ} {p : Vec}

theorem high_info (hx : 0 ≤ x) :
    (high x).Finite ∧ size (high x) = size (region x) := by
  have hi : Set.InjOn up (high x) := by
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simp [up] at he
    exact Prod.ext he.1 he.2
  exact ⟨fin_inj (region_bound hx).1 up (fun _ h => h) hi,
    size_bij up (fun _ h => h) hi (by
      rintro ⟨a,b⟩ hp
      have ha : 0 < a := hp.1.1
      have hb : 0 < b := hp.1.2
      have he : up (a-1,b-1) = (a,b) := by simp [up,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
      exact ⟨(a-1,b-1),show up (a-1,b-1) ∈ region x by rwa [he],he⟩)⟩

theorem low_info (hx : 0 ≤ x) :
    (low x).Finite ∧ size (low x) ≤ size (region x) + 2 * err x := by
  have h := finite_Iio ⌊err x⌋₊
  have hz := finite_singleton (0:ℕ)
  refine ⟨(region_bound hx).1.union ((hz.prod h).union (h.prod hz)),?_⟩
  unfold low
  refine (size_union_le _ _).trans (add_le_add (le_refl _) ((size_union_le _ _).trans ?_))
  rw [size_prod,size_prod,size_Iio,show size ({0}:Set ℕ) = 1 by simp [size]]
  linarith only [Nat.floor_le (show 0 ≤ err x from Real.rpow_nonneg hx _)]

theorem high_level (hx : 0 < x) (hy : y ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ high x) (hc : y ∈ cell p) : (level p:ℝ) ≤ radius x y := by
  have h := ((region_iff hx.le).mp hp).2
  simp only [up,Nat.cast_add,Nat.cast_one] at h
  have h1 := in_cell.mp hc
  have hr := level_pos p
  have h2 : (level p:ℝ)*(1-y) ≤ p.2+1 := by
    linarith only [h1.1,show (level p:ℝ) = p.1+p.2+1 by simp [level]]
  have h3 : (level p:ℝ) ≤ p.1+1+(p.2+1:ℝ) := by simp [level]; linarith
  have hy' := hy.1
  have hy'' := sub_pos.mpr hy.2
  rw [radius_iff hx hy hr.le]
  exact le_trans (mul_le_mul (mul_le_mul h1.2 h2 (by positivity) (by positivity)) h3
    hr.le (by positivity)) h

theorem low_level (hx : 0 < x) (hy : y ∈ Ioo (0:ℝ) 1)
    (hp : (level p:ℝ) ≤ radius x y) (he : (level p:ℝ) ≤ err x)
    (hc : y ∈ cell p) : p ∈ low x := by
  have hl := Nat.le_floor he
  unfold level at hl
  by_cases h1 : p.1 = 0
  · exact Or.inr (Or.inl ⟨h1,show p.2 < ⌊err x⌋₊ by omega⟩)
  by_cases h2 : p.2 = 0
  · exact Or.inr (Or.inr ⟨show p.1 < ⌊err x⌋₊ by omega,h2⟩)
  have h := in_cell.mp hc
  have hr := level_pos p
  have h3 : (p.2:ℝ) ≤ (level p:ℝ)*(1-y) := by
    linarith only [h.2,show (level p:ℝ) = p.1+p.2+1 by simp [level]]
  have h4 : (p.1:ℝ)+p.2 ≤ level p := by simp [level]
  have hy' := hy.1
  have hy'' := sub_pos.mpr hy.2
  rw [radius_iff hx hy hr.le] at hp
  refine Or.inl ((region_iff hx.le).mpr ⟨⟨Nat.pos_of_ne_zero h1,Nat.pos_of_ne_zero h2⟩,?_⟩)
  exact le_trans (mul_le_mul (mul_le_mul h.1.le h3 (by positivity) (by positivity)) h4
    (by positivity) (by positivity)) hp

theorem cell_exists (hy : y ∈ Ioo (0:ℝ) 1) {r : ℕ} (hr : 0 < r) :
    ∃ p : Vec, y ∈ cell p ∧ level p = r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h := mul_pos hr' hy.1
  let m := ⌈(r:ℝ)*y⌉₊
  have hm : 0 < m := Nat.cast_pos.mp (h.trans_le (Nat.le_ceil _))
  have hn : m ≤ r := Nat.ceil_le.mpr (mul_le_of_le_one_right hr'.le hy.2.le)
  have he : level (m-1,r-m) = r := by simp only [level]; omega
  refine ⟨(m-1,r-m),in_cell.mpr ?_,he⟩
  rw [he]
  simp only [Nat.cast_sub hm,Nat.cast_one]
  have ha : (m:ℝ) < r*y+1 := Nat.ceil_lt_add_one h.le
  have hb : (r:ℝ)*y ≤ m := Nat.le_ceil _
  constructor <;> linarith only [ha,hb]

theorem upper_profile (hx : 1 ≤ x) (hy : y ∈ Ioo (0:ℝ) 1)
    {S : Finset Vec} (hs : ∀ p ∈ S, p ∈ high x) :
    profile S y ≤ x/2 * weight (-(2/3)) y + err x * weight (-(5/6)) y := by
  have hx' := zero_lt_one.trans_le hx
  let B := radius x y
  have hB := radius_pos hx' hy
  have hh : levels S y ⊆ Finset.Icc 1 ⌊B⌋₊ := by
    intro r hr
    obtain ⟨p,hp,hc,rfl⟩ := mem_levels.mp hr
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _,Nat.le_floor (high_level hx' hy (hs p hp) hc)⟩
  rw [profile_levels]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  rw [level_sum]
  have h1 := Nat.floor_le hB.le
  have h2 := mul_le_mul h1 (add_le_add h1 (le_refl 1)) (by positivity) hB.le
  linarith only [h2,hB,radius_sq hx'.le hy,radius_le hx hy]

theorem lower_profile (hx : 1 ≤ x) (hy : y ∈ Ioo (0:ℝ) 1)
    {S : Finset Vec} (hs : ∀ p ∈ low x, p ∈ S) :
    x/2 * weight (-(2/3)) y ≤ profile S y + err x * weight (-(5/6)) y := by
  have hx' := zero_lt_one.trans_le hx
  have hB := radius_pos hx' hy
  rcases le_total (radius x y) (err x) with hl|hl
  · have hh : Finset.Icc 1 ⌊radius x y⌋₊ ⊆ levels S y := by
      intro r hr
      obtain ⟨hr,hr'⟩ := Finset.mem_Icc.mp hr
      obtain ⟨p,hp,rfl⟩ := cell_exists hy hr
      have h2 := (Nat.cast_le.mpr hr').trans (Nat.floor_le hB.le)
      exact mem_levels.mpr ⟨p,hs p (low_level hx' hy h2 (h2.trans hl) hp),hp,rfl⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hh (f:=fun r : ℕ => (r:ℝ))
      (fun _ _ _ => Nat.cast_nonneg _)
    rw [level_sum,← profile_levels] at h1
    have h2 := Nat.lt_floor_add_one (radius x y)
    have h3 := mul_le_mul (show radius x y - 1 ≤ (⌊radius x y⌋₊:ℝ) by linarith)
      h2.le hB.le (Nat.cast_nonneg _)
    linarith only [h1,h3,hB,radius_sq hx'.le hy,radius_le hx hy]
  · linarith only [radius_tail hx' hy hl,radius_sq hx'.le hy,profile_nn S y,
      sq_nonneg (radius x y)]

end D17.Slice
