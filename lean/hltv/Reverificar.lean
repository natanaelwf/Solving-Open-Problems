import Lean.Replay
import Lean.Util.Path

/-! Replay the local modules in the Lean kernel, starting from the external imports. The dependency checks are separate from the proof. -/
open Lean

def endpoints : List Name := [
  `HLTV.direct_disproof,
  `HLTV.counterexample14,
  `HLTV.exact14,
  `HLTV.counterexample19,
  `HLTV.alternating19,
  `HLTV.exact19,
  `HLTV.original_count_and_coefficients,
  `HLTV.reduced64,
  `HLTV.exact64,
  `HLTV.thresholds,
  `HLTV.family_disproof,
  `HLTV.all_expansions,
  `HLTV.lattice_finite]

def auditRoots : List Name := endpoints ++ [
  `HLTV.not_conjecture81,
  `HLTV.manuscript,
  `HLTV.magic_exists,
  `HLTV.magic_unique,
  `HLTV.magic_fails,
  `HLTV.magic_mu,
  `HLTV.mu_two,
  `HLTV.ehrhart_count,
  `HLTV.ehrhart_unique,
  `HLTV.polytope_eq_region,
  `HLTV.maximize,
  `HLTV.lattice_eq,
  `HLTV.full_dimension,
  `HLTV.exact_degree,
  `HLTV.eval_scaled,
  `HLTV.eval_F,
  `HLTV.moment_boundary,
  `HLTV.moment_subsets,
  `HLTV.delta_low,
  `HLTV.delta_high,
  `HLTV.Triple.calculate_eq,
  `HLTV.Triple.row_spec,
  `HLTV.integers14,
  `HLTV.integers19,
  `HLTV.integers64,
  `HLTV.Regular.scaled_regular,
  `HLTV.family_certificate,
  `HLTV.family_formulas]

def report (cs : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut todo : List Name := endpoints
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := cs[n]? | continue
    seen := seen.insert n
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k && cs.contains k then todo := k :: todo
  IO.println s!"The final theorems use {seen.size} local declarations."
  for n in auditRoots do
    unless seen.contains n do
      throw <| IO.userError s!"Missing dependency {n}."
    IO.println s!"Verified dependency  {n}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut names : Std.HashSet Name := {}
  for line in (← IO.FS.lines "modulos.txt") do
    if !line.isEmpty then names := names.insert line.trimAscii.toString.toName
  let project ← importModules #[{module := `HLTV}] {}
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut imps : Array Import := #[]
  let mut count := 0
  for m in project.header.moduleNames, data in project.header.moduleData do
    if names.contains m then
      count := count + 1
      for imp in data.imports do
        if !names.contains imp.module && !(imps.any (fun i => i.module == imp.module)) then
          imps := imps.push {module := imp.module}
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Local axiom at {ci.name}."
        if !ci.isUnsafe && !ci.isPartial then
          extra := extra.insert ci.name ci
  unless names.size == count do
    throw <| IO.userError s!"Found {count} of {names.size} expected modules."
  IO.println s!"{count} project modules, {extra.size} safe declarations, no local axioms."
  report extra
  if args.contains "--listar" then return
  let base ← importModules imps {}
  for m in base.header.moduleNames do
    if names.contains m then throw <| IO.userError s!"Unexpected local import in the base at {m}."
  let mut already := 0
  for (n,ci) in extra.toList do
    if let some c := base.find? n then
      unless c.type == ci.type && c.levelParams == ci.levelParams &&
          (match c, ci with | .thmInfo _, .thmInfo _ => true | _, _ => false) do
        throw <| IO.userError s!"Import conflict at {n}."
      already := already + 1
      extra := extra.erase n
  IO.println s!"The base already contains {already} theorems of identical type."
  IO.println s!"Replaying {extra.size} declarations in the Lean kernel."
  (← IO.getStdout).flush
  let verified ← base.toKernelEnv.replay extra
  for n in auditRoots do
    unless (verified.find? n).isSome && !base.contains n && extra.contains n do
      throw <| IO.userError s!"Missing result after replay at {n}."
    IO.println s!"OK  {n}"
  IO.println "Kernel replay completed."
