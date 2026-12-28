import Fermat82

/-!
# The original statement
The first identity uses the sets of equation (1.2). The second expands primitivity. Both use only Lean and Mathlib types.
-/
namespace Fermat82Original

theorem teorema_1_1 (x y z : ℤ) (h : x^4 + y^4 = 82*z^4) :
    ({|x|, |y|} : Set ℤ) = {|z|, 3*|z|} := by
  rcases (F82.fermat82 x y z).mp h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

theorem primitivas (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x^4 + y^4 = 82*z^4 ∧ Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1) ↔
    ((x,y,z) = (1,3,1) ∨ (x,y,z) = (3,1,1)) := by
  simpa only [F82.Primitive, Int.gcd_eq_natAbs] using F82.primitive_positive hx hy hz

end Fermat82Original

#check Fermat82Original.teorema_1_1
#check Fermat82Original.primitivas
#print axioms Fermat82Original.teorema_1_1
#print axioms Fermat82Original.primitivas
