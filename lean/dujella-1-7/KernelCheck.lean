import Lean
import Lean.Replay

/-! Kernel replay of the compiled terms. The base environment contains only the external imports. -/
open Lean

def localSource (n : Name) : Bool :=
  (`Dujella).isPrefixOf n || n == `FirstProof || n == `CheckFirst || n == `ProofAudit

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Dujella}] {}
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut modules := 0
  let mut checked := 0
  let mut thms := 0
  for mod in env.header.moduleNames, item in env.header.moduleData do
    if localSource mod then
      modules := modules + 1
      for imp in item.imports do
        unless localSource imp.module || imports.any (fun i => i.module == imp.module) do
          imports := imports.push imp
      for ci in item.constants do
        if let .thmInfo _ := ci then
          if ci.isUnsafe || ci.isPartial then
            throw <| IO.userError s!"Invalid theorem {ci.name}"
          thms := thms + 1
        if !ci.isUnsafe && !ci.isPartial then
          -- Run-time specializations use unsafe symbols.
          -- Only safe declarations can occur in proofs.
          if let .axiomInfo _ := ci then
            throw <| IO.userError s!"Local axiom in {mod} {ci.name}"
          checked := checked + 1
        data := data.insert ci.name ci
  let base ← importModules imports {}
  for mod in base.header.moduleNames do
    if localSource mod then
      throw <| IO.userError s!"Unexpected local import in base {mod}"
  IO.println s!"Kernel replay, Lean {Lean.versionString}. Local modules {modules}, safe entries {checked}, theorem entries {thms}."
  let result ← base.replay data
  for target in #[`Dujella.problem_1_7, `Dujella.problem_1_7c_sharp, `Dujella.problem_1_7d_sets,
      `Dujella.problem_1_7d_stabilizes, `Dujella.delta_mul, `Dujella.parameter_zero] do
    unless (base.find? target).isNone do
      throw <| IO.userError s!"Theorem already in base {target}"
    let some (.thmInfo _) := result.find? target
      | throw <| IO.userError s!"Missing theorem after replay {target}"
    let (_, audit) := ((CollectAxioms.collect target).run result).run {}
    for ax in audit.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {target}"
    IO.println s!"PASS {target} {audit.axioms}"
  IO.println "PASS Kernel replay."
