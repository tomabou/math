import NR53

/-!
Inspect the public theorem and the assumptions of the key intermediate results.
Run `AllAxioms.lean` to check the complete declaration set, including private lemmas.
-/

#check @NR53.weighted_linear_matroid_parity
#check NR53.Examples.fast_example
#print NR53.logFactor
#print NR53.Flow.Returns
#print NR53.Paired.Statement
#print NR53.Flow.Target

/- Public results -/
#print axioms NR53.weighted_linear_matroid_parity
#print axioms NR53.weighted_parity_execution
#print axioms NR53.weighted_parity_layout
#print axioms NR53.weighted_linear_matroid_parity_target
#print axioms NR53.Examples.fast_example

/- The operational cost model -/
#print axioms NR53.terminates
#print axioms NR53.deterministic
#print axioms NR53.Flow.unique
#print axioms NR53.Flow.reserve_change
#print axioms NR53.Chip.realized
#print axioms NR53.Chip.metered_entry
#print axioms NR53.Paced.gross
#print axioms NR53.Scope.exact_scope
#print axioms NR53.Flow.core_trace
#print axioms NR53.ReadAudit.copy_eq
#print axioms NR53.ReadAudit.project_exact
#print axioms NR53.ReadRecipe.charged_correct
#print axioms NR53.ReadRecipe.Fits.covered
#print axioms NR53.ReadAudit.installed
#print axioms NR53.ReadAudit.local_read
#print axioms NR53.Flow.audit_run
#print axioms NR53.Flow.Returns.audited

/- Physical input and output -/
#print axioms NR53.Paired.pair_count
#print axioms NR53.Paired.rank_criterion
#print axioms NR53.Paired.data_matrix
#print axioms NR53.Paired.charged_arrange
#print axioms NR53.Flow.output_loop
#print axioms NR53.Flow.materialize_run
#print axioms NR53.Paired.explicit
#print axioms NR53.Paired.Statement.paper

/- Matrix operations, compression and reduction -/
#print axioms NR53.square_product
#print axioms NR53.thin_product
#print axioms NR53.fast_products
#print axioms NR53.Elim.paid_eliminate
#print axioms NR53.compress_free
#print axioms NR53.setup_complete
#print axioms NR53.paid_setup
#print axioms NR53.paid_high
#print axioms NR53.paid_truncated
#print axioms NR53.Feasible.final_minimum
#print axioms NR53.Snapshot.Prefix.w6

/- Restoring the suspended records -/
#print axioms NR53.Wedge.Spin.Deferred.Ledger.Archived.restore
#print axioms NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun.paid

/- Uniform implementation of the middle regime -/
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.run
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.Job.time_left
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.Job.boxed
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.realized
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.settle
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.printed_pc
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.solve_period
#print axioms NR53.Branched.Rescan.Outer.MiddleRun.Quiet.solved

/- Progress and cost over all digits -/
#print axioms NR53.Branched.Rescan.Outer.root_ge
#print axioms NR53.Branched.Rescan.Outer.pay_tick
#print axioms NR53.Branched.Rescan.Outer.Trip.receipt
#print axioms NR53.Branched.Rescan.Outer.Node.completed
#print axioms NR53.Branched.Rescan.Outer.at_finish
#print axioms NR53.Branched.Rescan.Outer.mask_best
#print axioms NR53.Branched.Rescan.Outer.recorded
#print axioms NR53.Branched.Rescan.Outer.correct
#print axioms NR53.Branched.Rescan.Outer.published
#print axioms NR53.Branched.Rescan.Outer.solver_printed
#print axioms NR53.Branched.Rescan.Outer.solve_explicit
