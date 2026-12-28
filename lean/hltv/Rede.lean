import Separacao

/-! Explicit bijection between lattice points of the dilate and the counted vectors, including t = 0. -/
noncomputable section
namespace HLTV
open Finset
variable {b : List ℕ} {n t : ℕ}

def lattice (b : List ℕ) (t : ℕ) : Set (Fin b.length → ℤ) :=
  {z | ∃ y ∈ polytope b, ∀ i, (z i:ℝ) = (t:ℝ)*y i}

def count (b : List ℕ) (t : ℕ) := (lattice b t).ncard

def shift (t : ℕ) (x : Fin n → ℕ) : Fin n → ℤ := fun i => (t:ℤ) + (x i:ℤ)

lemma shift_injective (t : ℕ) : Function.Injective (shift (n:=n) t) := by
  intro x y h
  ext i
  simpa [shift] using congrFun h i

private lemma scale_sum {x : Fin n → ℕ} {y : Fin n → ℝ}
    (he : ∀ i, (x i:ℝ) = (t:ℝ)*(y i - 1)) (s : Finset (Fin n)) :
    ((∑ i ∈ s, x i : ℕ) : ℝ) = (t:ℝ) * ∑ i ∈ s, (y i - 1) := by
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => he i

private lemma point_to_lattice (hb : Positive b) {x : Fin b.length → ℕ}
    (hg : Good (profile b) t x) : shift t x ∈ lattice b t := by
  by_cases ht : t = 0
  · subst t
    refine ⟨fun _ => 1,?_,?_⟩
    · rw [polytope_eq_region hb]
      exact ⟨fun i => le_rfl,fun s => by simp⟩
    · intro i
      have hx := hg.limit i
      simp at hx
      simp [shift,hx]
  have hp : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  let y (i : Fin b.length) : ℝ := 1 + (x i:ℝ) / t
  have he (i) : (x i:ℝ) = (t:ℝ)*(y i-1) := by
    simp [y,mul_div_cancel₀ _ hp.ne']
  refine ⟨y,?_,?_⟩
  · rw [polytope_eq_region hb]
    refine ⟨fun i => le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hp.le),?_⟩
    intro s
    apply le_of_mul_le_mul_left _ hp
    rw [←scale_sum he]
    exact_mod_cast hg s
  · intro i
    simp only [shift,Int.cast_add,Int.cast_natCast]
    linarith [he i]

private lemma lattice_to_point (hb : Positive b) {z : Fin b.length → ℤ}
    (hz : z ∈ lattice b t) :
    ∃ x : Fin b.length → ℕ, Good (profile b) t x ∧ shift t x = z := by
  obtain ⟨y,hy,hz⟩ := hz
  rw [polytope_eq_region hb] at hy
  let x (i) := (z i - (t:ℤ)).toNat
  have hs : shift t x = z := by
    ext i
    have hl : (t:ℤ) ≤ z i := by
      have he : (t:ℝ) ≤ z i := by
        rw [hz i]
        exact le_mul_of_one_le_right (Nat.cast_nonneg t) (hy.1 i)
      exact_mod_cast he
    unfold shift x;omega
  have he (i) : (x i:ℝ) = (t:ℝ)*(y i-1) := by
    have h := hz i
    rw [←hs,shift] at h
    push_cast at h
    linarith
  refine ⟨x,?_,hs⟩
  intro s
  have hh := mul_le_mul_of_nonneg_left (hy.2 s) (Nat.cast_nonneg t)
  rw [←scale_sum he] at hh
  exact_mod_cast hh

theorem lattice_eq (hb : Positive b) (t : ℕ) :
    lattice b t = shift t '' (↑(points (profile b) t (univ : Finset (Fin b.length))) :
        Set (Fin b.length → ℕ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hg,hs⟩ := lattice_to_point hb hz
    exact ⟨x,mem_points.mpr ⟨subset_univ _,hg⟩,hs⟩
  · rintro ⟨x,hx,rfl⟩
    exact point_to_lattice hb (mem_points.mp hx).2

theorem lattice_finite (hb : Positive b) (t : ℕ) : (lattice b t).Finite := by
  rw [lattice_eq hb]
  exact (finite_toSet _).image _

theorem count_eq (hb : Positive b) (t : ℕ) :
    count b t = (points (profile b) t (univ : Finset (Fin b.length))).card := by
  rw [count,lattice_eq hb,Set.ncard_image_of_injective _ (shift_injective _),Set.ncard_coe_finset]

end HLTV
