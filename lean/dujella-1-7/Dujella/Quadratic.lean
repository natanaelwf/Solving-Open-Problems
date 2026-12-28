import Dujella.Split
import Dujella.Area
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
namespace D17
open Set

def quadratic (p : Node) (v : Vec) : ℝ := p.form v
def triangle (v : Vec) : ℝ := (line v:ℝ)^2

theorem quadratic_eq (p : Node) (v : Vec) :
    quadratic p v = (p.a:ℝ)*(v.1:ℝ)^2 + 2*(p.r:ℝ)*v.1*v.2 + (p.b:ℝ)*(v.2:ℝ)^2 := by
  unfold quadratic Node.form
  push_cast
  rfl

theorem quadratic_shape {p : Node} (hp : 0 < p.a ∧ 0 < p.b ∧ 0 ≤ p.r) :
    Shape (quadratic p) := by
  have ha : (1:ℝ) ≤ p.a := by exact_mod_cast (show (1:ℤ) ≤ p.a from hp.1)
  have hb : (1:ℝ) ≤ p.b := by exact_mod_cast (show (1:ℤ) ≤ p.b from hp.2.1)
  have hr : (0:ℝ) ≤ p.r := by exact_mod_cast hp.2.2
  have ha' : (0:ℝ) ≤ p.a := zero_le_one.trans ha
  have hb' : (0:ℝ) ≤ p.b := zero_le_one.trans hb
  have hlow (v : Vec) : (v.1:ℝ)^2+(v.2:ℝ)^2 ≤ quadratic p v := by
    rw [quadratic_eq]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (v.1:ℝ)),
      mul_le_mul_of_nonneg_right hb (sq_nonneg (v.2:ℝ)),
      show 0 ≤ 2*(p.r:ℝ)*v.1*v.2 by positivity]
  have hsub (x : ℝ) : grid (quadratic p) full x ⊆
      (Icc 1 ⌊√x⌋₊ ×ˢ Icc 1 ⌊√x⌋₊) := by
    rintro v ⟨hv,_,hx⟩
    have hh := (hlow v).trans hx
    exact ⟨⟨hv.1,Nat.le_floor (Real.le_sqrt_of_sq_le (by nlinarith))⟩,
      ⟨hv.2,Nat.le_floor (Real.le_sqrt_of_sq_le (by nlinarith))⟩⟩
  refine ⟨?_,?_,?_,fun x => ((finite_Icc _ _).prod (finite_Icc _ _)).subset (hsub x),
    1,one_pos,?_⟩
  · intro v hv
    have h1 : 1 ≤ (v.1:ℝ) := by exact_mod_cast (show 1 ≤ v.1 from hv.1)
    exact le_trans (by nlinarith : (1:ℝ) ≤ (v.1:ℝ)^2+(v.2:ℝ)^2) (hlow v)
  · intro u v _ hu hv
    rw [quadratic_eq,quadratic_eq]
    gcongr
  · intro d v
    simp only [quadratic_eq,scale]
    push_cast
    ring
  · intro x hx
    refine (size_le ((finite_Icc _ _).prod (finite_Icc _ _)) (hsub x)).trans ?_
    rw [size_prod,size_Icc,one_mul,← pow_two]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
      (Real.sq_sqrt hx)

theorem triangle_shape : Shape triangle := by
  have he : triangle = quadratic ⟨1,1,1⟩ := by
    funext v
    rw [quadratic_eq]
    simp only [triangle,line]
    push_cast
    ring
  rw [he]
  exact quadratic_shape ⟨by decide,by decide,by decide⟩

theorem triangle_formula (m : ℕ) :
    size {p : Vec | Pos p ∧ line p ≤ m} * 2 = (m:ℝ) * ((m:ℝ)-1) := by
  have he : {p : Vec | Pos p ∧ line p ≤ m} =
      {p : Vec | p.1 ∈ Icc 1 m ∧ p.2 ∈ Icc 1 (m-p.1)} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_Icc,Pos,line]
    omega
  let hs := Set.finite_Icc 1 m
  have hsum : size {p : Vec | Pos p ∧ line p ≤ m} =
      ∑ i ∈ Finset.range m, (i:ℝ) := by
    rw [he,size_pair hs (fun a b => b ∈ Icc 1 (m-a)) (fun _ _ => finite_Icc _ _)]
    apply Finset.sum_bij (fun a _ => m-a)
    · intro a ha
      rw [Set.Finite.mem_toFinset,Set.mem_Icc] at ha
      rw [Finset.mem_range]
      omega
    · intro a ha b hb
      rw [Set.Finite.mem_toFinset,Set.mem_Icc] at ha hb
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨m-i,?_,by omega⟩
      rw [Set.Finite.mem_toFinset,Set.mem_Icc]
      omega
    · intro a _
      exact size_Icc _
  rw [hsum]
  by_cases hm : m = 0
  · simp [hm]
  have hh := congrArg (Nat.cast (R:=ℝ)) (Finset.sum_range_id_mul_two m)
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm)] at hh
  exact hh

theorem triangle_area : area triangle = 1/2 := by
  apply le_antisymm
  · refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    have he : grid triangle full x = {p : Vec | Pos p ∧ line p ≤ ⌊√x⌋₊} := by
      ext p
      simp only [grid,triangle,full,mem_setOf_eq,true_and]
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _),Real.le_sqrt (Nat.cast_nonneg _) hx.le]
    rw [count,he,div_le_iff₀ hx]
    linarith [triangle_formula ⌊√x⌋₊,Nat.cast_nonneg (α:=ℝ) ⌊√x⌋₊,
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg x)) 2).trans_eq
        (Real.sq_sqrt hx.le)]
  · by_contra! h
    have hp : 0 < 1-2*area triangle := by linarith
    obtain ⟨m,hm⟩ := exists_nat_gt (1/(1-2*area triangle))
    have hm0 : 0 < (m:ℝ) := lt_trans (by positivity) hm
    have he : grid triangle full ((m:ℝ)^2) = {p : Vec | Pos p ∧ line p ≤ m} := by
      ext p
      simp only [grid,triangle,full,mem_setOf_eq,true_and]
      rw [pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hm0.le (by decide),Nat.cast_le]
    have h1 := (div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)).mp (triangle_shape.area_bound (by positivity))
    rw [count,he] at h1
    linarith only [h1,triangle_formula m,mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hm) hm0]

end D17
