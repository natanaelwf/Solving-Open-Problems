import Lean.Replay
import Lean.Util.Path

/-! Replay the local modules in the Lean kernel, starting from the external imports. The dependency checks are separate from the proof. -/
open Lean

def endpoints : List Name := [
  `Dujella.problem_1_13, `Dujella.uniform_degree, `Dujella.problem_1_12, `Dujella.corollary_1_2]

def auditRoots : List Name := endpoints ++ [
  `Dujella.bound_in_field, `Dujella.bound_in_integers, `Dujella.quadratic_bound,
  `Dujella.quadratic_constant, `D113.Tuple.uniform_bound, `D113.Tuple.levels,
  `D113.Tuple.layer_count, `D113.Trio.height_box, `D113.det_ne,
  `D113.Trio.Cover.vertical, `D113.Trio.Cover.certify, `D113.Selector.control,
  `D113.Point.height_bound, `Erdos364.Relative.uniform_of_primes]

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
  IO.println s!"The final theorems use {seen.size} local declarations, including the bundled libraries."
  for n in auditRoots do
    unless seen.contains n do
      throw <| IO.userError s!"Missing dependency {n}."
    IO.println s!"Verified dependency  {n}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut names : Std.HashSet Name := {}
  for line in (← IO.FS.lines "modulos113.txt") do
    if !line.isEmpty then names := names.insert line.trimAscii.toString.toName
  let project ← importModules #[{module := `Dujella112}] {}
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
