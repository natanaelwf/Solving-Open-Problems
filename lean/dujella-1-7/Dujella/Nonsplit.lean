import Dujella.Principal

noncomputable section
namespace D17
open Set Filter Topology Real

def coefficientB (n : ℤ) : ℝ :=
  (∑ r ∈ (Node.core_finite n).toFinset, primitiveArea (quadratic r)) / 2

theorem core_ne {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) : (Node.core n).Nonempty := by
  let r := |n|+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hp : (Node.mk 1 (r^2-n) r).good n := by
    refine ⟨one_pos,?_,hr.le,?_⟩
    · dsimp [r]
      nlinarith [abs_nonneg n,le_abs_self n]
    · dsimp; ring
  obtain ⟨p,hp',_⟩ := Node.origin _ hp
  exact ⟨p,Node.ns_core hn hp'⟩

theorem coefficientB_pos {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) : 0 < coefficientB n := by
  obtain ⟨p,hp⟩ := core_ne hn
  exact div_pos (Finset.sum_pos (fun r hr =>
    (quadratic_shape (((Node.core_finite n).mem_toFinset.mp hr).1.1.ab)).primitive_pos)
    ⟨p,(Node.core_finite n).mem_toFinset.mpr hp⟩) two_pos

def paths (p : Node) (x : ℝ) := {w : Word | quadratic p (row w) ≤ x}

theorem paths_fin {p : Node} {n : ℤ} (h : p.good n) (x : ℝ) :
    (paths p x).Finite :=
  fin_inj ((quadratic_shape h.ab).fin x) row
    (fun w hw => ⟨(row_prim w).1,trivial,hw⟩) (fun _ _ _ _ he => row_inj he)

theorem paths_card (p : Node) (x : ℝ) :
    size (paths p x) = count (quadratic p) (cop full) x := by
  refine size_bij row (fun w hw =>
    ⟨(row_prim w).1,⟨trivial,(row_prim w).2⟩,hw⟩)
    (fun _ _ _ _ he => row_inj he) ?_
  rintro v ⟨hp,hc,hx⟩
  obtain ⟨w,rfl⟩ := row_surj v ⟨hp,hc.2⟩
  exact ⟨w,hx,rfl⟩

theorem nonsplit_exact {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) (x : ℝ) :
    size (triplesBase n x) =
      ∑ p ∈ (Node.core_finite n).toFinset, count (quadratic p) (cop full) x := by
  simp_rw [← paths_card]
  have ht := size_pair (Node.core_finite n) (fun p w => w ∈ paths p x)
    (fun _ hp => paths_fin hp.1.1 x)
  change size _ = ∑ p ∈ (Node.core_finite n).toFinset, size (paths p x) at ht
  rw [← ht]
  symm
  refine size_bij (fun z => z.1.walk z.2) ?_ ?_ ?_
  · rintro ⟨p,w⟩ ⟨hp,hw⟩
    refine ⟨hp.1.1.walk_good _,?_⟩
    dsimp only
    rw [Node.walk_top]
    exact hw
  · intro z hz y hy he
    exact Prod.ext (Node.unique_origin hz.1.1 hy.1.1 he).1 (Node.unique_origin hz.1.1 hy.1.1 he).2
  · rintro p ⟨hp,hx⟩
    obtain ⟨p,hroot,w,rfl⟩ := Node.origin _ hp
    rw [Node.walk_top] at hx
    exact ⟨(p,w),⟨Node.ns_core hn hroot,hx⟩,rfl⟩

theorem nonsplit_principal {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) :
    LinearLimit (fun x => size (inc (triplesBase n x))) (coefficientB n) := by
  let S := (Node.core_finite n).toFinset
  have hn0 : n ≠ 0 := by intro he; exact hn 0 (by simp [he])
  have aux (p : Node) (hp : p ∈ S) : LinearLimit (count (quadratic p) (cop full))
      (primitiveArea (quadratic p)) :=
    (quadratic_shape (((Node.core_finite n).mem_toFinset.mp hp).1.1.ab)).primitive
  have hl : LinearLimit (fun x => size (triplesBase n x)) (2 * coefficientB n) := by
    unfold LinearLimit at *
    rw [coefficientB,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine (tendsto_finset_sum S aux).congr' (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [nonsplit_exact hn,Finset.sum_div]
  have hd : Tendsto (fun x : ℝ => (n.natAbs:ℝ)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold LinearLimit at *
  have ho := (hl.sub hd).div_const 2
  have hu := hl.div_const 2
  rw [sub_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ho
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ho hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he := Node.half_count (Node.fin_triples n x) (Node.symm_triples n x)
    have h := Node.diag_est (S:=triplesBase n x) hn0 (fun _ hp => hp.1)
    rw [← sub_div,div_right_comm]
    apply div_le_div_of_nonneg_right _ hx.le
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he := Node.half_count (Node.fin_triples n x) (Node.symm_triples n x)
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ hx.le
    linarith [size_nn {p ∈ triplesBase n x | p.a = p.b}]

end D17
