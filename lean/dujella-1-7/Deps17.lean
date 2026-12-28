import Dujella
open Lean Elab Command

/- Independent attribution check, Lean 4.19.0. Run with lake env lean Deps17.lean
   in the prepared project for Problem 1.7. -/
run_cmd
  let env ← getEnv
  for target in #[`Dujella.problem_1_7a, `Dujella.problem_1_7b, `Dujella.problem_1_7c_sharp,
      `Dujella.problem_1_7d, `Dujella.problem_1_7d_sets, `Dujella.problem_1_7d_stabilizes] do
    let some (.thmInfo _) := env.toKernelEnv.find? target | throwError "Missing target"
    let (_, deps) := ((CollectAxioms.collect target).run env).run {}
    logInfo m!"TARGET {target}"
    for mod in env.header.moduleNames, md in env.header.moduleData do
      if #[`FirstProof, `ProofAudit, `CheckFirst].contains mod then
        let mut total := 0
        let mut thms := 0
        for ci in md.constants do
          if deps.visited.contains ci.name then
            total := total+1
            if let .thmInfo _ := ci then
              thms := thms+1
              if target == `Dujella.problem_1_7c_sharp || target == `Dujella.problem_1_7b then
                logInfo m!"THEOREM {mod} {ci.name}"
        logInfo m!"MODULE {mod} {total} (of which {thms} theorem entries)"
    logInfo m!"USES Dn.First.finite {deps.visited.contains `Dn.First.finite}"
    logInfo m!"USES Dn.First.finiteness_explicit {deps.visited.contains `Dn.First.finiteness_explicit}"
