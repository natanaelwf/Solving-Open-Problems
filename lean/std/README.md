# Five Lean files using Std

Run `lake build` followed by `lake env lean ReleaseCheck.lean`. The project has no dependency on Mathlib. `Statements.lean` is an additional set of type checks.

* `Dujella.lean` contains `Dujella.problem_1_2` and `Dujella.problem_5_7`. The witnesses are visible in the proof terms. The two extensions are distinct and each is tested against the same four entries.
* `Dujella58e59.lean` contains `Dujella.problem_5_8` and `Dujella.problem_5_9`, including zero and negative parameters. `Dujella.audit_5_9` makes disjointness and the square condition explicit.
* `Dujella312.lean` contains `Sext.problem_3_12` and `Sext.infinite_pairs`. The denominators are the reduced denominators of Lean rationals. The proof selects a sequence by finite avoidance.
* `Pell.lean` contains `Pell.problem_4_3`. For every bound the common largest member exceeds that bound.
* `Boyer.lean` contains `Boyer.enigma_4b`. The cube table is checked directly. The discovery procedure is documented separately in the paper.
