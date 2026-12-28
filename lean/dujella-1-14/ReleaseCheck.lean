import Dujella114

#check D114.problem_1_14
#print axioms D114.problem_1_14
#check D114.problem_1_14_cubic
#print axioms D114.problem_1_14_cubic
#check D114.estimateStrong
#print axioms D114.estimateStrong
#check D114.cubic99
#print axioms D114.cubic99
#check D114.high11
#print axioms D114.high11
#check D114.high13
#print axioms D114.high13
#check D114.midPaired
#print axioms D114.midPaired
#check D114.odd_estimate
#print axioms D114.odd_estimate
#check D114.theorem_1_2
#print axioms D114.theorem_1_2
#check D114.equation_1_3
#print axioms D114.equation_1_3
#check D114.corollary_1_3
#print axioms D114.corollary_1_3
#check D114.proposition_7_1
#print axioms D114.proposition_7_1
#check D114.degreeZeroStrong
#print axioms D114.degreeZeroStrong
#check D114.estimate
#print axioms D114.estimate
#check D114.cubic
#print axioms D114.cubic
#check D114.cubicTruncated
#print axioms D114.cubicTruncated
#check D114.Height.extension
#print axioms D114.Height.extension
#check D114.sequence_gap
#print axioms D114.sequence_gap
#print D114.DataSet
#print D114.ND
#print D114.strongBound
#print D114.PositiveIntegerBound
#print D114.Unrestricted

open D114
example : strongBound 0 = 12 ∧ strongBound 1 = 33 ∧ strongBound 2 = 75 ∧
    strongBound 3 = 183 ∧ strongBound 4 = 485 := by decide +kernel
