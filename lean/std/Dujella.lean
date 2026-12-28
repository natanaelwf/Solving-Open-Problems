import Std

/- Natanael Wildner Fraga's certificates in Solving-Open-Problems. Pair order 12,13,14,15,23,24,25,34,35,45. -/
namespace Dujella

def SquarePair (q x y : Rat) : Prop := ∃ r : Rat, x * y + q = r * r

def PositiveD5 (q a b c d e : Rat) : Prop :=
  [a, b, c, d, e].Nodup ∧
  (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e) ∧
  SquarePair q a b ∧ SquarePair q a c ∧ SquarePair q a d ∧ SquarePair q a e ∧
  SquarePair q b c ∧ SquarePair q b d ∧ SquarePair q b e ∧
  SquarePair q c d ∧ SquarePair q c e ∧ SquarePair q d e

def Extends (k : Nat) (x : Rat) : Prop :=
  let t : Rat := k
  PositiveD5 1 (t - 1) (t + 1) (4 * t) (16 * t ^ 3 - 4 * t) x

theorem problem_1_2 :
    ∃ k : Nat, 2 ≤ k ∧ ∃ x y : Rat, x ≠ y ∧ Extends k x ∧ Extends k y := by
  refine ⟨19, by decide, 132 / 1849, 658806825550380 / 9003099140750557441,
    by decide +kernel, ?_, ?_⟩
  · unfold Extends PositiveD5
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    exact ⟨⟨19, by decide +kernel⟩,
           ⟨37, by decide +kernel⟩,
           ⟨1405, by decide +kernel⟩,
           ⟨65 / 43, by decide +kernel⟩,
           ⟨39, by decide +kernel⟩,
           ⟨1481, by decide +kernel⟩,
           ⟨67 / 43, by decide +kernel⟩,
           ⟨2887, by decide +kernel⟩,
           ⟨109 / 43, by decide +kernel⟩,
           ⟨3805 / 43, by decide +kernel⟩⟩
  · unfold Extends PositiveD5
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    exact ⟨⟨19, by decide +kernel⟩,
           ⟨37, by decide +kernel⟩,
           ⟨1405, by decide +kernel⟩,
           ⟨3002491909 / 3000516479, by decide +kernel⟩,
           ⟨39, by decide +kernel⟩,
           ⟨1481, by decide +kernel⟩,
           ⟨3002711321 / 3000516479, by decide +kernel⟩,
           ⟨2887, by decide +kernel⟩,
           ⟨3008848361 / 3000516479, by decide +kernel⟩,
           ⟨9014051591 / 3000516479, by decide +kernel⟩⟩

theorem problem_5_7 : ∃ a b c d e : Rat, PositiveD5 1579 a b c d e := by
  refine ⟨(33380942791732288394506781799035854633069 / 75538472952283763411940280933145492800),
          (3316773984203639702940775190709011433149 / 75538472952283763411940280933145492800),
          (1680187362199310518953 / 2166527099963404441),
          (1709389881871126103949 / 8716539127708085200),
          (304098096506285669837521104823424074474316654947563533621646791874211574337084128550071063420421 / 3796585212474857185303945281228856802407726697264409858869913827070599461019450129348655888733), ?_⟩
  unfold PositiveD5
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact ⟨⟨(10941979381013889381829963110539444558091 / 75538472952283763411940280933145492800), by decide +kernel⟩,
         ⟨(4017088434234597978410857 / 6846225635884358033560), by decide +kernel⟩,
         ⟨(5178555904308195200729 / 17433078255416170400), by decide +kernel⟩,
         ⟨(102975335922383217094373213569585155207608837697611616244212832060657 / 535526142577159816889616333805353727615742370117192125029526556680), by decide +kernel⟩,
         ⟨(1292303630315223261480623 / 6846225635884358033560), by decide +kernel⟩,
         ⟨(1759776140565942992831 / 17433078255416170400), by decide +kernel⟩,
         ⟨(38229089721239204948885403783805280683753830498101986082517043918823 / 535526142577159816889616333805353727615742370117192125029526556680), by decide +kernel⟩,
         ⟨(619363 / 1580), by decide +kernel⟩,
         ⟨(12249589944850017954842120528750482143693729496197070 / 48535966676397694976072411838960614105778186356711), by decide +kernel⟩,
         ⟨(16249682237233382941655944683967673323522084311163 / 123590917137894461206966714052895819029002712740), by decide +kernel⟩⟩

#print axioms problem_1_2
#print axioms problem_5_7
end Dujella
