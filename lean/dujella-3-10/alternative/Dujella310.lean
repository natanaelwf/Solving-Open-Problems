/-
An unconditional affirmative answer to Problem 3.10 of Andrej Dujella.
-/
module

public import Dujella310.Rank

public section
namespace Dujella310

/-- Dujella 3.10. Some rational Diophantine quadruple induces an elliptic
curve over ℚ whose Mordell-Weil group has rank strictly greater than ten. -/
theorem dujella_3_10 :
    ∃ a b c d : ℚ, DiophantineQuadruple a b c d ∧
      (induced a b c d).IsElliptic ∧
      10 < Module.rank ℤ (induced a b c d).toAffine.Point := by
  refine ⟨a, b, c, d, witness, induced_elliptic witness, ?_⟩
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show 10 < 11 by decide)) witness_rank

end Dujella310
