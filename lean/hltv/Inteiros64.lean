import Calculo

/-! The Lean kernel evaluates the integer recurrence. -/
namespace HLTV
open Triple
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def b64 : List ℕ :=
  [ 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2,
    1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2,
    1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2,
    1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2 ]

theorem length64 : b64.length = 64 := by decide +kernel
theorem positive64 : Positive b64 := by
  unfold Positive
  decide +kernel

theorem integers64 :
    calculate b64 = ⟨126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000,
      577675428500413640360300094127616931607354493545801249612078196018264860444852224000000000000,
      -3831826016992695855172516257211911408218482749231759973661465133255048445671139025252670740904683388272640000000000⟩ := by
  decide +kernel

end HLTV
