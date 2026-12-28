import Lean
import Lean.Replay

/- Run in this project after "lake build" with
   lake env lean -j1 -s65536 --run Replay.lean
   The new base imports only the external dependencies of Dujella114. -/
open Lean

def main : IO Unit := do
  let modules := [`Dujella114]
  let goals := [`D114.problem_1_14,
    `D114.problem_1_14_cubic,
    `D114.estimateStrong,
    `D114.cubic99,
    `D114.high11,
    `D114.high13,
    `D114.midPaired,
    `D114.odd_estimate,
    `D114.theorem_1_2,
    `D114.equation_1_3,
    `D114.corollary_1_3,
    `D114.proposition_7_1,
    `D114.degreeZeroStrong,
    `D114.estimate,
    `D114.cubic,
    `D114.cubicTruncated,
    `D114.Height.extension,
    `D114.sequence_gap]
  let top := modules.head!
  initSearchPath (← findSysroot)
  let lib ← importModules #[{module := top}] {}
  let mut baseImports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut files := 0
  let mut proofs := 0
  for mn in lib.header.moduleNames, md in lib.header.moduleData do
    if modules.contains mn then
      files := files + 1
      for imp in md.imports do
        if !(modules.contains imp.module) && !(baseImports.any (·.module == imp.module)) then
          baseImports := baseImports.push imp
      for ci in md.constants do
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if let .thmInfo _ := ci then
          if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-safe theorem {ci.name}"
          proofs := proofs + 1
        if !ci.isUnsafe && !ci.isPartial then cs := cs.insert ci.name ci
  if files != modules.length then throw <| IO.userError "Not all requested modules are present"
  let base ← importModules baseImports {}
  for mn in base.header.moduleNames do
    if modules.contains mn then throw <| IO.userError s!"Local module {mn} appears in the base"
  IO.println s!"Lean {Lean.versionString} / {top} / modules {files}, {cs.size} safe entries, {proofs} theorems"
  let rebuilt ← base.replay cs
  let mut state : CollectAxioms.State := {}
  for (name, _) in cs do
    let (_, next) := ((CollectAxioms.collect name).run rebuilt).run state
    state := next
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax} in the development"
  IO.println s!"PASS all {cs.size} safe entries {state.axioms}"
  for t in goals do
    if (base.find? t).isSome then throw <| IO.userError s!"Target in base {t}"
    let some (.thmInfo _) := rebuilt.find? t | throw <| IO.userError s!"Missing theorem {t}"
    let (_, deps) := ((CollectAxioms.collect t).run rebuilt).run {}
    for ax in deps.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {t}"
    IO.println s!"PASS {t} {deps.axioms}"
  IO.println "PASS replay"
