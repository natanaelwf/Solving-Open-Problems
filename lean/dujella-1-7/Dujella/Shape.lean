import Dujella.Blocks
import Dujella.Counting
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Homogeneous heights in the positive quadrant. Only monotonicity and a linear
bound on the number of lattice points are required. Regions may have cusps.
-/
noncomputable section
namespace D17

open Set
abbrev Cost := Vec → ℝ
abbrev Mask := Vec → Prop
def full : Mask := fun _ => True
def cop (P : Mask) : Mask := fun p => P p ∧ content p = 1
def grid (f : Cost) (P : Mask) (x : ℝ) : Set Vec := {v | Pos v ∧ P v ∧ f v ≤ x}
def count (f : Cost) (P : Mask) (x : ℝ) : ℝ := size (grid f P x)
def residues (d : ℕ) (P : Mask) : Set Vec :=
  {r | box d r ∧ P (r.1+1,r.2+1)}

structure Shape (f : Cost) : Prop where
  one : ∀ {v}, Pos v → 1 ≤ f v
  mono : ∀ {u v : Vec}, Pos u → u.1 ≤ v.1 → u.2 ≤ v.2 → f u ≤ f v
  hom : ∀ (d : ℕ) (u : Vec), f (scale d u) = (d:ℝ)^2 * f u
  fin : ∀ x, (grid f full x).Finite
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → count f full x ≤ C*x

variable {f : Cost} {P R : Mask} {x y : ℝ} {d : ℕ}

theorem grid_sub (P : Mask) : grid f P x ⊆ grid f full x :=
  fun _ h => ⟨h.1,trivial,h.2.2⟩

theorem Shape.finite (h : Shape f) (P : Mask) (x : ℝ) :
    (grid f P x).Finite := (h.fin x).subset (grid_sub P)

theorem count_nn (f : Cost) (P : Mask) (x : ℝ) : 0 ≤ count f P x := size_nn _

theorem Shape.count_le (h : Shape f) (P : Mask) (hxy : x ≤ y) :
    count f P x ≤ count f full y :=
  size_le (h.fin _) (fun _ hv => ⟨hv.1,trivial,hv.2.2.trans hxy⟩)

theorem Shape.lt_one (h : Shape f) (P : Mask) (hx : x < 1) : count f P x = 0 := by
  have he : grid f P x = ∅ := Set.eq_empty_of_forall_not_mem
    (fun _ hv => (not_le.mpr hx) ((h.one hv.1).trans hv.2.2))
  rw [count,he,size_empty]

theorem res_fin (d : ℕ) (P : Mask) : (residues d P).Finite := by
  exact ((Set.finite_Iio d).prod (Set.finite_Iio d)).subset (fun _ h => h.1)

theorem res_full (d : ℕ) : size (residues d full) = (d:ℝ)^2 := by
  have he : residues d full = (Set.Iio d ×ˢ Set.Iio d) := by
    ext p; simp [residues,box,full]
  rw [he,size_prod,size_Iio,pow_two]

theorem res_total (d : ℕ) (P : Mask) :
    size (residues d P) + size (residues d (fun u => ¬ P u)) = (d:ℝ)^2 := by
  have he : residues d P ∪ residues d (fun u => ¬ P u) = residues d full := by
    ext r
    simp only [Set.mem_union,residues,Set.mem_setOf_eq,full]
    tauto
  rw [← size_union (res_fin d P) (res_fin d (fun u => ¬ P u))
    (Set.disjoint_left.mpr fun _ h k => k.2 h.2),he,res_full]

theorem count_total (h : Shape f) (P : Mask) (x : ℝ) :
    count f P x + count f (fun u => ¬ P u) x = count f full x := by
  have he : grid f P x ∪ grid f (fun u => ¬ P u) x = grid f full x := by
    ext r
    simp only [Set.mem_union,grid,Set.mem_setOf_eq,full]
    tauto
  unfold count
  rw [← size_union (h.finite P x) (h.finite (fun u => ¬ P u) x)
    (Set.disjoint_left.mpr fun _ h k => k.2.1 h.2.1),he]

theorem Shape.pack (h : Shape f) (hp : Period d P) (hxy : (d:ℝ)^2 * y ≤ x) :
    count f full y * size (residues d P) ≤ count f P x := by
  unfold count
  rw [← size_prod]
  refine size_inj (h.finite P x) (fun a => tile d a.1 a.2) ?_ ?_
  · rintro ⟨p,r⟩ ⟨⟨hv,_,hf⟩,hb,hpr⟩
    have hl := tile_le hv hb
    refine ⟨tile_pos _ _ _, (hp _ _ (rem_tile d p r)).mpr hpr,?_⟩
    refine (h.mono (tile_pos _ _ _) hl.1 hl.2).trans ?_
    rw [h.hom]
    exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans hxy
  · intro a ha b hb he
    have hi := tile_inj ha.1.1 hb.1.1 ha.2.1 hb.2.1 he
    exact Prod.ext hi.1 hi.2

theorem Shape.dilate (h : Shape f) (hxy : (d:ℝ)^2 * y ≤ x) :
    count f full y * (d:ℝ)^2 ≤ count f full x := by
  rw [← res_full]
  exact h.pack (fun _ _ _ => Iff.rfl) hxy

theorem Shape.scale_bij (h : Shape f) (P : Mask) (x : ℝ) (hd : 0 < d) :
    size {p ∈ grid f P x | d ∣ content p} =
      count f (fun p => P (scale d p)) (x/(d:ℝ)^2) := by
  have hd2 : 0 < (d:ℝ)^2 := by positivity
  symm
  refine size_bij (scale d) ?_ (fun _ _ _ _ he => scale_inj hd he) ?_
  · rintro p ⟨hp,hp',hf⟩
    refine ⟨⟨hp.scale_pos hd,hp',?_⟩,by rw [scale_content]; exact dvd_mul_right _ _⟩
    rw [h.hom,mul_comm]
    exact (le_div_iff₀ hd2).mp hf
  · rintro v ⟨⟨hv,hp,hf⟩,hdv⟩
    obtain ⟨w,hw,rfl⟩ := unscale hv hdv
    refine ⟨w,⟨hw,hp,(le_div_iff₀ hd2).mpr ?_⟩,rfl⟩
    rwa [h.hom,mul_comm] at hf

theorem Shape.gcd_bij (h : Shape f) (x : ℝ) (hd : 0 < d) :
    size {p ∈ grid f full x | content p = d} =
      count f (cop full) (x/(d:ℝ)^2) := by
  have hd2 : 0 < (d:ℝ)^2 := by positivity
  symm
  refine size_bij (scale d) ?_ (fun _ _ _ _ he => scale_inj hd he) ?_
  · rintro p ⟨hp,⟨_,hc⟩,hf⟩
    refine ⟨⟨hp.scale_pos hd,trivial,?_⟩,by rw [scale_content,hc,mul_one]⟩
    rw [h.hom,mul_comm]
    exact (le_div_iff₀ hd2).mp hf
  · rintro v ⟨⟨hv,_,hf⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := primitive_part hv
    refine ⟨w,⟨hw.1,⟨trivial,hw.2⟩,(le_div_iff₀ hd2).mpr ?_⟩,he⟩
    rw [mul_comm,← h.hom,he]
    exact hf

theorem Shape.content_bound (h : Shape f) {v} (hv : v ∈ grid f P x) :
    content v ∈ Finset.Icc 1 ⌊x⌋₊ := by
  obtain ⟨w,hw,he⟩ := primitive_part hv.1
  have h1 := hv.1.content_pos
  have h2 : (1:ℝ) ≤ content v := by exact_mod_cast h1
  refine Finset.mem_Icc.mpr ⟨h1,Nat.le_floor ?_⟩
  calc (content v:ℝ)
    _ ≤ (content v:ℝ)^2 * f w := by
      nlinarith [h.one hw.1, mul_le_mul_of_nonneg_left (h.one hw.1) (sq_nonneg (content v:ℝ))]
    _ = f v := by rw [← h.hom,he]
    _ ≤ x := hv.2.2

end D17
