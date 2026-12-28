import Dujella.Limits
import Dujella.Unordered
import CheckFirst

/-! Dujella's Problem 1.7. Here D m n N counts unordered m-element sets.
The two positive constants in (b) and (c) are defined independently of N. -/
noncomputable section
namespace Dujella
open Filter Topology Real Asymptotics D17

theorem problem_1_7a (k : ℕ) (hk : 0 < k) :
    (fun N : ℕ => (D 3 ((k:ℤ)^2) N:ℝ)) ~[atTop]
      (fun N : ℕ => 3 / π^2 * (N:ℝ) * log N) := by
  simp_rw [D_three,mul_assoc]
  refine equivalent_of_limit (by positivity) ?_ (limitA hk)
  filter_upwards [eventually_gt_atTop 1] with N hn
  exact mul_pos (by positivity) (log_pos (by exact_mod_cast hn))

theorem problem_1_7b {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) :
    0 < coefficientB n ∧
    (fun N : ℕ => (D 3 n N:ℝ)) ~[atTop] (fun N : ℕ => coefficientB n * (N:ℝ)) := by
  simp_rw [D_three]
  refine ⟨coefficientB_pos hn,equivalent_of_limit (coefficientB_pos hn) ?_ (limitB hn)⟩
  filter_upwards [eventually_gt_atTop 0] with N hn'
  exact Nat.cast_pos.mpr hn'

theorem problem_1_7c (k : ℕ) (hk : 0 < k) :
    0 < coefficientC k ∧
    (fun N : ℕ => (D 4 ((k:ℤ)^2) N:ℝ)) ~[atTop]
      (fun N : ℕ => coefficientC k * (N:ℝ)^((1:ℝ)/3) * log N) := by
  simp_rw [D_four,mul_assoc]
  refine ⟨coefficientC_pos hk,equivalent_of_limit (coefficientC_pos hk) ?_ (limitC hk)⟩
  filter_upwards [eventually_gt_atTop 1] with N hn
  exact mul_pos (root3_pos (by positivity)) (log_pos (by exact_mod_cast hn))

theorem problem_1_7d_sets {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) :
    {s : Finset ℤ | IsTuple 4 n s}.Finite := by
  have h := Dn.First.finite (n:=n) (fun ⟨t,ht⟩ => hn t ht)
  exact (h.image asFour).subset (fun _ hs => realize_four hs)

theorem problem_1_7d_stabilizes {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, D 4 n N = {s : Finset ℤ | IsTuple 4 n s}.ncard := by
  let S := {s : Finset ℤ | IsTuple 4 n s}
  have hs : S.Finite := problem_1_7d_sets hn
  obtain ⟨M,hM⟩ := (hs.biUnion (fun s _ => s.finite_toSet)).bddAbove
  refine ⟨M.toNat,fun N hN => ?_⟩
  suffices h : tuples 4 n N = S by rw [D,h]
  refine Set.Subset.antisymm (fun _ h => h.1) ?_
  exact fun s h => ⟨h,fun x hx => le_trans (hM (Set.mem_biUnion h hx)) (Int.toNat_le.mp hN)⟩

end Dujella
