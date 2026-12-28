import Dujella
import Boyer
import Pell
import Dujella312
import Dujella58e59

/- Type checks for the public statements. -/
example : ∃ k : Nat, 2 ≤ k ∧ ∃ x y : Rat, x ≠ y ∧
    Dujella.Extends k x ∧ Dujella.Extends k y := Dujella.problem_1_2

example : ∃ a b c d e : Rat, Dujella.PositiveD5 1579 a b c d e :=
  Dujella.problem_5_7

example (q : Rat) : ∃ F : Nat → List Rat,
    (∀ i, (F i).length = 5 ∧ (F i).Nodup ∧ 0 ∉ F i ∧
     ∀ x ∈ F i, ∀ y ∈ F i, x ≠ y → ∃ r : Rat, x*y+q=r^2) ∧
    (∀ i j, i ≠ j → ∀ x ∈ F i, x ∉ F j) := Dujella.audit_5_9 q

example (N : Nat) : ∃ a b p q e d : Int,
    (N:Int) < d ∧ b < a ∧ Pell.Quad a p q d ∧ Pell.Quad b a e d :=
  Pell.problem_4_3 N

example : ∃ F : Nat → List Rat,
    (∀ i, (F i).length = 6 ∧ (F i).Nodup ∧ 0 ∉ F i ∧
      (∀ t ∈ F i, ∃ d : Nat, t.den = d^2) ∧
      (∀ x ∈ F i, ∀ y ∈ F i, x ≠ y → ∃ r : Rat, x*y+1=r^2)) ∧
    (∀ i j, i ≠ j → ∃ x ∈ F i, x ∉ F j) ∧
    (∀ i j, i ≠ j → ∀ x : Rat,
      (x ∈ F i ∧ x ∈ F j) ↔ x ∈ [-526592/(345:Rat)^2,-12167/(132:Rat)^2,839673/(2530:Rat)^2]) :=
  Sext.problem_3_12

example : ∃ r : Fin 6 → Fin 6 → Nat, ∃ s : Nat,
    (∀ i j, 0 < r i j) ∧
    (List.ofFn (fun i => List.ofFn (fun j => r i j ^ 3))).flatten.Nodup ∧
    (∀ i, (List.ofFn (fun j => r i j ^ 3)).sum = s) ∧
    (∀ j, (List.ofFn (fun i => r i j ^ 3)).sum = s) ∧
    (List.ofFn (fun i => r i i ^ 3)).sum = s ∧
    (List.ofFn (fun i => r i i.rev ^ 3)).sum = s := Boyer.enigma_4b

#print axioms Dujella.problem_1_2
#print axioms Dujella.problem_5_7
#print axioms Dujella.audit_5_8
#print axioms Dujella.audit_5_9
#print axioms Sext.problem_3_12
#print axioms Sext.infinite_pairs
#print axioms Pell.problem_4_3
#print axioms Boyer.enigma_4b
