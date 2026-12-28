import Calculo

/-! The Lean kernel evaluates the integer recurrence. -/
namespace HLTV
open Triple
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def b19 : List ℕ :=
  [ 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2,
    1, 2, 1 ]

theorem length19 : b19.length = 19 := by decide +kernel
theorem positive19 : Positive b19 := by
  unfold Positive
  decide +kernel

theorem integers19 :
    calculate b19 = ⟨121645100408832000,
      47315891588449075200,
      -6122081731320949800960⟩ := by
  decide +kernel

end HLTV
