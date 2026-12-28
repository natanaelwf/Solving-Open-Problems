import Lean.Replay
import Lean.Util.Path

/-! Replay the local modules in the Lean kernel, starting from the external imports. The dependency checks are separate from the proof. -/
open Lean

def endpoints : List Name := [
  `F82.fermat82,
  `F82.primitive_positive,
  `F82.rational82]

def auditRoots : List Name := endpoints ++ [
  `F82.all_solutions,
  `F82.common_factor,
  `F82.noFourth,
  `F82.coprime_solution,
  `F82.oriented_solution,
  `F82.arith,
  `F82.conic,
  `F82.plus_case,
  `F82.exclude_n,
  `F82.div32,
  `F82.orient_u,
  `F82.lift_pair,
  `F82.square_b,
  `F82.square_s,
  `F82.lift_good_rat,
  `F82.no_cover,
  `F82.cover_ns,
  `F82.nearby,
  `F82.branches,
  `F82.delta_close,
  `F82.obstruct,
  `F82.same_sign,
  `F82.opposite,
  `F82.annihilate,
  `F82.ell128,
  `F82.certP,
  `F82.certQ,
  `F82.certR,
  `F82.validP,
  `F82.validQ,
  `F82.validR,
  `F82.stable,
  `F82.row_add,
  `F82.small_mult,
  `F82.small_two,
  `F82.small_add,
  `F82.chart_vieta,
  `F82.dup_integral,
  `F82.modTwo,
  `F82.mu_add,
  `F82.halve,
  `F82.pos_classes,
  `F82.cert16,
  `F82.class_after41,
  `F82.even_x,
  `F82.classesK,
  `F82.classesF,
  `F82.normClasses,
  `F82.good_curve,
  `F82.discreteK]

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
  let project ← importModules #[{module := `Fermat82}] {}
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
