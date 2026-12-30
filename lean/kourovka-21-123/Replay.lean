import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

/-!
Run with `lake env lean --run Replay.lean` after `lake build Flow21123`.

All declarations of the project are added through the kernel to an environment which contains only the
modules outside the project. Afterwards the axioms used by them are collected.
-/

/-- The six compiler-generated recursion implementations in Lean 4.24.
Their safe logical counterparts must be present in the replayed environment. -/
def generated : List Name :=
  [`Flow.adw, `Flow.nest, `Flow.Tree.poly, `Flow.Tree.Std, `Flow.Tree.word, `Flow.Obstruction.γ]

/-- The main theorems. -/
def required : List Name :=
  [`Flow.answer, `Flow.group_of_flows, `Flow.obstruction, `Flow.undefined, `Flow.threshold,
   `Flow.flowEquiv, `Flow.flowEquiv_spec, `Flow.flow_hom, `Flow.small_rank, `Flow.classification,
   `Flow.index_rule, `Flow.single_test, `Flow.prime_rigidity, `Flow.pseudobraces,
   `Flow.consecutive_failure, `Flow.nilpotency, `Flow.descent, `Flow.standard_bounds, `Flow.purity,
   `Flow.Defined.all_terms,
   `Flow.log_term,
   `Flow.log_sum,
   `Flow.log_series,
   `Flow.log_graph_iff,
   `Flow.inverse_failure,
   `Flow.inverse_threshold,
   `Flow.Obstruction.dual_fails,
   `Flow.Short.closed,
   `Flow.Defined.short_bounds,
   `Flow.Defined.lift_twice,
   `Flow.Defined.lift_free,
   `Flow.Obstruction.no_lift,
   `Flow.System.Room.sandwich,
   `Flow.rank_hom,
   `Flow.rank_domain,
   `Flow.System.Ends.divided,
   `Flow.size_capacity,
   `Flow.rank_size,
   `Flow.rank_two_extra,
   `Flow.Shift.no_term,
   `Flow.mixed_index,
   `Flow.nested_cut,
   `Flow.move_root,
   `Flow.Samples.teich,
   `Flow.Samples.project,
   `Flow.BraceSetup.factor_average,
   `Flow.BraceSetup.factor_law,
   `Flow.BraceSetup.factor_recovery,
   `Flow.BraceSetup.scaled_recovery_iff,
   `Flow.factor_index,
   `Flow.factor_difference,
   `Flow.Obstruction.order_formula,
   `Flow.Obstruction.order_seven, `Flow.Mixed.move_failure, `Flow.Defined.fixed_zero,
   `Flow.inverse_permutation, `Flow.Obstruction.log_permutation, `Flow.Obstruction.log_param,
   `Flow.Samples.root_exists,
   `Flow.BraceSetup.star_torsion,
   `Flow.BraceSetup.star_multiple,
   `Flow.BraceSetup.summand_roots,
   `Flow.BraceSetup.pulled_average,
   `Flow.BraceSetup.raw_pulls,
   `Flow.normalized_index,
   `Flow.Mixed.presentation,
   `Flow.Test.left_series,
   `Flow.power_presentation,
   `Flow.power_index,
   `Flow.power_rigidity,
   `Flow.Mixed.factor_failure,
   `Flow.NormalizedFactor.bounds,
   `Flow.test_as_factor,
   `Flow.factor_rigidity,
   `Flow.Defined.elementary,
   `Flow.Pairs.bounds,
   `Flow.Defined.improve,
   `Flow.orbit_bijective,
   `Flow.orbit_pseudo,
   `Flow.LogInput.power,
   `Flow.LogInput.delta,
   `Flow.LogInput.delta_word,
   `Flow.LogInput.paired_bounds,
   `Flow.LogInput.elementary,
   `Flow.LogInput.isometry,
   `Flow.translation_bijective]

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `Flow21123 }] {}
  -- collect the declarations of the project and the external imports
  let mut deps := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut mods := 0
  for m in src.header.modules, data in src.header.moduleData do
    if (`Flow21123).isPrefixOf m.module then
      mods := mods + 1
      for dep in data.imports do
        unless (`Flow21123).isPrefixOf dep.module || deps.contains dep do
          deps := deps.push dep
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"The project declares the axiom {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          unless ci.isPartial && !ci.isUnsafe &&
              generated.any (fun n => ci.name == .str n "_unsafe_rec") do
            throw <| IO.userError s!"Unexpected non-total declaration {ci.name}"
          IO.println s!"Compiler recursion implementation, omitted from logical count {ci.name}."
        decls := decls.insert ci.name ci
  let base ← importModules deps {}
  -- Lean may generate the same auxiliary theorem in a project module and in an external module.
  -- Such a theorem is not added again, but the two statements have to coincide.
  let mut shared := 0
  for (n,ci) in decls.toList do
    if let some old := base.find? n then
      match old, ci with
      | .thmInfo a, .thmInfo b =>
        unless a.type == b.type && a.levelParams == b.levelParams do
          throw <| IO.userError s!"Two different statements of {n}"
      | _, _ => throw <| IO.userError s!"{n} is declared in an external module"
      decls := decls.erase n
      IO.println s!"External auxiliary theorem with identical statement {n}."
      shared := shared + 1
  IO.println s!"Required declarations {required.length}."
  let out ← Lean.Environment.replay decls base
  let ker := out.toKernelEnv
  let mut audit : CollectAxioms.State := {}
  let mut checked := 0
  for (n,ci) in decls.toList do
    if !ci.isUnsafe && !ci.isPartial then
      if (ker.find? n).isNone then throw <| IO.userError s!"Missing declaration {n}"
      audit := (((CollectAxioms.collect n).run out).run audit).2
      checked := checked + 1
  for ax in audit.axioms do
    unless allowedAxioms.contains ax do throw <| IO.userError s!"The axiom {ax} is used"
  for n in required ++ generated do
    unless decls.contains n && (ker.find? n).isSome do throw <| IO.userError s!"{n} was not replayed"
  IO.println s!"Replayed {checked} declarations from {mods} modules."
  IO.println s!"Auxiliary theorems already present in the external modules: {shared}."
  IO.println s!"Axioms used: {audit.axioms}."
