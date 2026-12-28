import Calculo

/-! The Lean kernel evaluates the integer recurrence. -/
namespace HLTV
open Triple
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def b14 : List ℕ :=
  [ 1, 1, 1, 1, 1, 321, 1, 1, 1, 321, 1, 1, 1, 1 ]

theorem length14 : b14.length = 14 := by decide +kernel
theorem positive14 : Positive b14 := by
  unfold Positive
  decide +kernel

theorem integers14 :
    calculate b14 = ⟨87178291200,
      643614423782400,
      -821950522099200⟩ := by
  decide +kernel

end HLTV
