import Estacionamento
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort

/-! From the convex hull to inequalities indexed by subsets. -/
noncomputable section
namespace HLTV
open Finset
variable {b : List ℕ} {n : ℕ}

def realVec (β : Fin n → ℕ) : Fin n → ℝ := fun i => (β i : ℝ)

def generators (b : List ℕ) := realVec '' {β | Parking b β}

def polytope (b : List ℕ) := convexHull ℝ (generators b)

def region (b : List ℕ) : Set (Fin b.length → ℝ) :=
  {y | (∀ i, 1 ≤ y i) ∧ ∀ s : Finset (Fin b.length),
    ∑ i ∈ s, (y i - 1) ≤ (cap (profile b) s.card : ℝ)}

lemma generators_finite (b : List ℕ) : (generators b).Finite := by
  apply Set.Finite.image
  refine (finite_toSet (Fintype.piFinset (fun _ : Fin b.length => range (b.sum+1)))).subset ?_
  rintro β ⟨_,σ,_,he⟩
  rw [mem_coe,Fintype.mem_piFinset]
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact mem_range.mpr (Nat.lt_succ_of_le ((he j).trans
    ((List.take_sublist _ b).sum_le_sum (fun _ _ => Nat.zero_le _))))

lemma region_convex (b : List ℕ) : Convex ℝ (region b) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ c d hc hd hcd
  constructor
  · intro i
    change 1 ≤ c*x i + d*y i
    simpa [hcd] using add_le_add (mul_le_mul_of_nonneg_left (hx i) hc)
      (mul_le_mul_of_nonneg_left (hy i) hd)
  · intro s
    have he (i : Fin b.length) :
        (c • x + d • y) i - 1 = c*(x i - 1) + d*(y i - 1) := by
      change c*x i + d*y i - 1 = _
      linarith
    simp_rw [he]
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hx' s) hc)
      (mul_le_mul_of_nonneg_left (hy' s) hd)).trans
    rw [←add_mul,hcd,one_mul]

theorem polytope_subset (hb : Positive b) : polytope b ⊆ region b := by
  apply convexHull_min _ (region_convex b)
  rintro _ ⟨β,hβ,rfl⟩
  change Parking b β at hβ
  constructor
  · intro i
    change 1 ≤ (β i:ℝ)
    exact_mod_cast hβ.1 i
  · intro s
    have h := Nat.cast_le (α:=ℝ) |>.mpr (parking_cap hb hβ s)
    rw [Nat.cast_sum] at h
    simpa only [Nat.cast_sub (hβ.1 _),Nat.cast_one,realVec] using h

/-- Finite Abel inequality for nonnegative decreasing weights. -/
lemma weighted_bound (p x y : Fin n → ℝ) (hp : Antitone p) (hn : ∀ i, 0 ≤ p i)
    (h : ∀ k (hk : k ≤ n),
      ∑ i : Fin k, x (Fin.castLE hk i) ≤ ∑ i : Fin k, y (Fin.castLE hk i)) :
    ∑ i, p i*x i ≤ ∑ i, p i*y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let q (i : Fin n) := p i.castSucc - p (Fin.last n)
    have hd (z : Fin (n+1) → ℝ) :
        ∑ i, p i * z i =
        ∑ i : Fin n, q i * z i.castSucc + p (Fin.last n) * ∑ i, z i := by
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc z,mul_add,mul_sum]
      simp only [q,sub_mul,sum_sub_distrib]
      ring
    rw [hd,hd]
    apply add_le_add
    · refine ih q (fun i => x i.castSucc) (fun i => y i.castSucc) ?_ ?_ ?_
      · exact fun i j hij => sub_le_sub (hp (Fin.castSucc_le_castSucc_iff.mpr hij)) le_rfl
      · exact fun i => sub_nonneg.mpr (hp (Fin.le_last _))
      · exact fun k hk => h k (Nat.le_succ_of_le hk)
    · exact mul_le_mul_of_nonneg_left (h (n+1) le_rfl) (hn _)

lemma prefix_bound {y : Fin b.length → ℝ} (hy : y ∈ region b)
    (σ : Equiv.Perm (Fin b.length)) (k : ℕ) (hk : k ≤ b.length) :
    ∑ i : Fin k, (y (σ (Fin.castLE hk i))-1) ≤
    ∑ i : Fin k, (profile b (Fin.castLE hk i) : ℝ) := by
  have h := hy.2 (univ.map ((Fin.castLEEmb hk).trans σ.toEmbedding))
  rw [sum_map,card_map,card_univ,Fintype.card_fin,cap,←Fin.sum_univ_eq_sum_range,Nat.cast_sum] at h
  exact h

end HLTV
