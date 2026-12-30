import Flow21123.PowerFactor
import Flow21123.MixedFactor
import Flow21123.JointRank
import Flow21123.LogIsometry
import Flow21123.Weights
import Flow21123.Permutation
import Flow21123.FactorIndex
import Flow21123.Card

/-!
# The group of flows of a pre-Lie ring

See `Statements.lean` for the list of results. The commands below print the axioms used by them.
-/

#print axioms Flow.answer
#print axioms Flow.group_of_flows
#print axioms Flow.nilpotency
#print axioms Flow.consecutive_failure
#print axioms Flow.obstruction
#print axioms Flow.undefined
#print axioms Flow.pseudobraces
#print axioms Flow.threshold
#print axioms Flow.classification
#print axioms Flow.single_test
#print axioms Flow.index_rule
#print axioms Flow.flowEquiv
#print axioms Flow.flowEquiv_spec
#print axioms Flow.flow_hom
#print axioms Flow.small_rank
#print axioms Flow.descent
#print axioms Flow.standard_bounds
#print axioms Flow.purity
#print axioms Flow.Defined.all_terms
#print axioms Flow.log_term
#print axioms Flow.log_sum
#print axioms Flow.log_series
#print axioms Flow.log_graph_iff
#print axioms Flow.inverse_failure
#print axioms Flow.inverse_threshold
#print axioms Flow.Obstruction.dual_fails
#print axioms Flow.Short.closed
#print axioms Flow.Defined.short_bounds
#print axioms Flow.Defined.lift_twice
#print axioms Flow.Defined.lift_free
#print axioms Flow.Obstruction.no_lift
#print axioms Flow.System.Room.sandwich
#print axioms Flow.rank_hom
#print axioms Flow.rank_domain
#print axioms Flow.Shift.no_term
#print axioms Flow.mixed_index
#print axioms Flow.nested_cut
#print axioms Flow.move_root
#print axioms Flow.Samples.teich
#print axioms Flow.Samples.project
#print axioms Flow.BraceSetup.factor_average
#print axioms Flow.BraceSetup.factor_law
#print axioms Flow.BraceSetup.factor_recovery
#print axioms Flow.BraceSetup.scaled_recovery_iff
#print axioms Flow.factor_index
#print axioms Flow.factor_difference
#print axioms Flow.Obstruction.order_formula
#print axioms Flow.Obstruction.order_seven
#print axioms Flow.Mixed.move_failure
#print axioms Flow.Defined.fixed_zero
#print axioms Flow.inverse_permutation
#print axioms Flow.Obstruction.log_permutation
#print axioms Flow.Obstruction.log_param
#print axioms Flow.prime_rigidity
#print axioms Flow.Samples.root_exists
#print axioms Flow.BraceSetup.star_torsion
#print axioms Flow.BraceSetup.star_multiple
#print axioms Flow.BraceSetup.summand_roots
#print axioms Flow.BraceSetup.pulled_average
#print axioms Flow.BraceSetup.raw_pulls
#print axioms Flow.normalized_index
#print axioms Flow.NormalizedFactor.bounds
#print axioms Flow.test_as_factor
#print axioms Flow.factor_rigidity
#print axioms Flow.Defined.elementary
#print axioms Flow.Pairs.bounds
#print axioms Flow.Defined.improve
#print axioms Flow.orbit_bijective
#print axioms Flow.orbit_pseudo
#print axioms Flow.LogInput.power
#print axioms Flow.LogInput.delta
#print axioms Flow.LogInput.delta_word
#print axioms Flow.LogInput.paired_bounds
#print axioms Flow.LogInput.elementary
#print axioms Flow.LogInput.isometry
#print axioms Flow.translation_bijective
#print axioms Flow.System.Ends.divided
#print axioms Flow.size_capacity
#print axioms Flow.rank_size
#print axioms Flow.rank_two_extra
#print axioms Flow.Mixed.presentation
#print axioms Flow.Mixed.factor_failure
#print axioms Flow.Test.left_series
#print axioms Flow.power_presentation
#print axioms Flow.power_index
#print axioms Flow.power_rigidity
