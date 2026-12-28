import Dujella

/-! The default Lake target checks the transitive dependencies of the public theorems and every safe local declaration, rejecting local axioms, partial proofs and unexpected dependencies. -/

open Lean Elab Command

run_cmd
  let env ← getEnv
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`Dujella.problem_1_7a, `Dujella.problem_1_7b, `Dujella.problem_1_7c,
    `Dujella.problem_1_7d, `Dujella.problem_1_7d_sets, `Dujella.problem_1_7d_stabilizes,
    `Dujella.problem_1_7c_explicit, `Dujella.problem_1_7c_sharp, `Dujella.parameter_zero,
    `Dujella.delta_lower, `Dujella.delta_mul, `Dujella.parameter_cases, `Dujella.problem_1_7]
  for target in targets do
    let some (.thmInfo _) := env.toKernelEnv.find? target
      | throwError "Missing theorem {target}"
    let (_, deps) := ((CollectAxioms.collect target).run env).run {}
    for ax in deps.axioms do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    if target == `Dujella.problem_1_7 then
      for step in #[`Dujella.D_three, `Dujella.D_four, `D17.limitA, `D17.limitB, `D17.limitC,
          `D17.Large.quad_error, `D17.Large.triple_error, `Dn.First.finite] do
        unless deps.visited.contains step do
          throwError "Missing expected dependency {step}"
    if target == `Dujella.problem_1_7c_sharp then
      for step in #[`Dujella.coefficientC_formula, `D17.cusp_area,
          `D17.quad_remainder, `D17.Large.quad_error] do
        unless deps.visited.contains step do
          throwError "Missing expected dependency {step}"
    logInfo m!"PASS {target} {deps.axioms}"
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut thms := 0
  let mut safe := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`Dujella).isPrefixOf mod || #[`FirstProof, `ProofAudit, `CheckFirst].contains mod then
      modules := modules + 1
      for ci in md.constants do
        if let .thmInfo _ := ci then
          if ci.isUnsafe || ci.isPartial then
            throwError "Unsafe or partial theorem {ci.name}"
          thms := thms + 1
        unless ci.isUnsafe || ci.isPartial do
          if let .axiomInfo _ := ci then
            throwError "Local axiom {ci.name}"
          let (_, result) := ((CollectAxioms.collect ci.name).run env).run state
          for ax in result.axioms do
            unless permitted.contains ax do
              throwError "Unexpected axiom {ax} in {ci.name}"
          state := result
          safe := safe + 1
  logInfo m!"PASS {modules} modules, {safe} safe declarations, {thms} theorem entries. Axioms {state.axioms}."

#print axioms Dujella.problem_1_7
#print axioms Dujella.problem_1_7c_sharp
#check Dujella.problem_1_7
#check Dujella.problem_1_7c_sharp
#check Dujella.problem_1_7d_stabilizes
#check Dujella.parameter_zero
