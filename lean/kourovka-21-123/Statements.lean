import Flow21123

/-!
# Index of statements

`lake env lean Statements.lean` prints the definitions needed to read the main theorems, their
statements, and the types of the auxiliary results which the paper cites.
-/

/-! ## Definitions -/

#print Flow.Product
#print Flow.word
#print Flow.Bounds
#print Flow.Property3
#print Flow.val
#print Flow.Allowed
#print Flow.Flexible
#print Flow.law
#print Flow.IsBrace
#print Flow.IsBrace.star
#print Flow.Solution
#print Flow.IsBrace.braidMap
#print Flow.Conclusions
#print Flow.Universal

/- the formulas of the source -/
#print Flow.Domain
#print Flow.Pullback
#print Flow.Units
#print Flow.Calc
#print Flow.Term
#print Flow.initial
#print Flow.Terms
#print Flow.Literal

/- the correspondence -/
#print Flow.PreLieRings
#print Flow.Braces
#print Flow.AllowedLog
#print Flow.LeftNil

/- the number of divisions, pseudobraces, quotients -/
#print Flow.Test.idx
#print Flow.Test.act
#check @Flow.Test.L
#print Flow.PowerAt
#print Flow.PrimeTest
#print Flow.IsPseudobrace
#print Flow.multiples
#print Flow.torsion
#print Flow.Ideal

/-! ## Main theorems -/

/- Theorem A -/
#check @Flow.answer
/- Theorem B -/
#check @Flow.group_of_flows
#check @Flow.obstruction
#check @Flow.undefined
#check @Flow.threshold
/- Theorem C -/
#check @Flow.flowEquiv
#check @Flow.flowEquiv_spec
#check @Flow.flow_hom
/- Theorem D -/
#check @Flow.small_rank
/- Theorem E and Theorem 8.2 -/
#check @Flow.classification
#check @Flow.index_rule
#check @Flow.single_test
#check @Flow.prime_rigidity
/- Theorem 9.1 -/
#check @Flow.pseudobraces
#check @Flow.Defined.pseudobrace
#check @Flow.Pseudo.example_of_order_sq
/- Propositions -/
#check @Flow.consecutive_failure
#check @Flow.nilpotency
#check @Flow.descent
#check @Flow.standard_bounds
#check @Flow.purity

/-! ## Auxiliary results cited in the paper -/

/- Section 2 -/
#check @Flow.bounds_iff
#check @Flow.Defined.canonical
#check @Flow.Defined.block
#check @Flow.Defined.consecutive
#check @Flow.Domain.ambiguous
/- Section 3 -/
#check @Flow.System.product
#check @Flow.System.transfer
#check @Flow.System.Eval.cross
#check @Flow.System.Eval.subst
/- Section 4 -/
#check @Flow.Base.plus_log
#check @Flow.Base.log_plus
#check @Flow.Base.plus_eq_zero
#check @Flow.Base.term_value
#check @Flow.Tree.Std.leading
#check @Flow.std_bracket
#check @Flow.bch_formal
#check @Flow.com_formal
/- Section 5 -/
#check @Flow.System.sandwich
#check @Flow.Base.balance
#check @Flow.Base.lie_value
#check @Flow.Base.exp_closed
#check @Flow.Setup.W_inj
#check @Flow.Setup.W_surj
#check @Flow.Setup.brace
/- Section 6 -/
#check @Flow.GroupFamily.leading
#check @Flow.GroupFamily.divided
#check @Flow.GroupFamily.absorb
#check @Flow.GroupFamily.lg_add
#check @Flow.GroupFamily.lg_br
#check @Flow.BraceSetup.recover
#check @Flow.Setup.recover
#check @Flow.correspondence
#check @Flow.bounds_of_nil
#check @Flow.brace_nil
#check @Flow.Bounds.nil
/- Section 7 -/
#check @Flow.Obstruction.act_symm
#check @Flow.Obstruction.star_shift
#check @Flow.Obstruction.model
#check @Flow.Obstruction.lat_step
#check @Flow.Obstruction.tor_step
#check @Flow.Obstruction.W_bij
#check @Flow.Obstruction.not_associative
/- Section 8 -/
#check @Flow.Test.local_formulas
#check @Flow.Test.orbit_bij
#check @Flow.Test.F_mul
#check @Flow.Test.index_defect
#check @Flow.Test.index_exists
/- Section 10 -/
#check @Flow.Setup.powers
#check @Flow.Setup.same_order
#check @Flow.Setup.socle
#check @Flow.Setup.same_layers
#check @Flow.IsBrace.yang_baxter

/- Additional definitions and theorems in this version -/
#print Flow.LogGraph
#print Flow.LogTerms
#print Flow.InvertibleFlows
#print Flow.Capacity
#print Flow.RankTerms
#print Flow.Samples.Root
#print Flow.Samples.avg
#print Flow.Samples.weight
#print Flow.Samples.norm
#print Flow.Samples.points
#print Flow.BraceSetup.factor
#check @Flow.Defined.all_terms
#check @Flow.log_term
#check @Flow.log_sum
#check @Flow.log_series
#check @Flow.log_graph_iff
#check @Flow.inverse_failure
#check @Flow.inverse_threshold
#check @Flow.Obstruction.dual_fails
#check @Flow.Short.closed
#check @Flow.Defined.short_bounds
#check @Flow.Defined.lift_twice
#check @Flow.Defined.lift_free
#check @Flow.Obstruction.no_lift
#check @Flow.System.Room.sandwich
#check @Flow.rank_hom
#check @Flow.rank_domain
#check @Flow.Shift.no_term
#check @Flow.mixed_index
#check @Flow.nested_cut
#check @Flow.move_root
#check @Flow.Samples.teich
#check @Flow.Samples.project
#check @Flow.BraceSetup.factor_average
#check @Flow.BraceSetup.factor_law
#check @Flow.BraceSetup.factor_recovery
#check @Flow.BraceSetup.scaled_recovery_iff
#check @Flow.factor_index
#check @Flow.factor_difference
#check @Flow.Obstruction.order_formula
#check @Flow.Obstruction.order_seven
#check @Flow.Mixed.move_failure
#check @Flow.Defined.fixed_zero
#print Flow.translation
#check @Flow.inverse_permutation
#check @Flow.Obstruction.log_permutation
#check @Flow.Obstruction.log_param

#print Flow.NormalizedFactor
#print Flow.FactorUniversal
#check @Flow.Samples.root_exists
#check @Flow.BraceSetup.star_torsion
#check @Flow.BraceSetup.star_multiple
#check @Flow.BraceSetup.summand_roots
#check @Flow.BraceSetup.pulled_average
#check @Flow.BraceSetup.raw_pulls
#check @Flow.normalized_index
#check @Flow.NormalizedFactor.bounds
#check @Flow.test_as_factor
#check @Flow.factor_rigidity
#check @Flow.Defined.lifted_lie
#check @Flow.Obstruction.short_agrees
#check @Flow.Obstruction.stop
#check @Flow.Samples.linear_part
#check @Flow.bounds_and_kill
#check @Flow.rank_capacity

#print Flow.LogInput
#print Flow.pairs
#check @Flow.Defined.elementary
#check @Flow.Pairs.bounds
#check @Flow.Defined.improve
#check @Flow.orbit_bijective
#check @Flow.orbit_pseudo
#check @Flow.LogInput.power
#check @Flow.LogInput.delta
#check @Flow.LogInput.delta_word
#check @Flow.LogInput.paired_bounds
#check @Flow.LogInput.elementary
#check @Flow.LogInput.isometry
#check @Flow.translation_bijective
#check @Flow.Defined.isometry
#check @Flow.Defined.map_orbit
#check @Flow.Pairs.change_word
#check @Flow.LogInput.compatible
#check @Flow.LogInput.natural
#check @Flow.LogInput.quotient
#check @Flow.LogInput.scaled_power

/-! ## Rank with order bound -/

#print Flow.RealizesRank
#print Flow.System.Ends
#print Flow.System.Fits
#check @Flow.System.Ends.divided
#check @Flow.size_capacity
#check @Flow.rank_size
#check @Flow.rank_two_extra

/-! ## Iterates on normalized factors -/

#check @Flow.Mixed.presentation
#check @Flow.Mixed.factor_failure

/-! ## An extra nilpotency constraint on the source -/

#print Flow.PowerFactor
#check @Flow.Test.left_series
#check @Flow.power_presentation
#check @Flow.power_index
#check @Flow.power_rigidity
