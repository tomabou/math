import FastLDMI
import Lean.Util.CollectAxioms

/-! Checks on the compiled theorem. This file is downstream from all proofs. -/
open Lean
#check FastLDMI.weighted_linear_delta_matroid_intersection
#check FastLDMI.explicit_D25W
#check FastLDMI.named_intersection
#check FastLDMI.executes_iff_evaluates
#print FastLDMI.CheckedTables.Installed
#print FastLDMI.CheckedTables.Family
#print FastLDMI.Audit.MatrixLoops.Checked
#print FastLDMI.CheckedTables.Tile
#print FastLDMI.CheckedTables.Grid
#print FastLDMI.Audit.Mass.fixed
#print FastLDMI.Audit.Mass.allowance
#print FastLDMI.Audit.Mass.digitsAt
#print FastLDMI.Audit.Mass.events
#check FastLDMI.Audit.Mass.fixed_by_time
#print FastLDMI.Roster.Ledger
#print FastLDMI.Roster.Certified
#print FastLDMI.Roster.Detailed
#print FastLDMI.Roster.Balance
#print FastLDMI.Roster.Calls
#print FastLDMI.Roster.Executes
#print FastLDMI.Roster.Word
#print FastLDMI.Roster.Fits
#check FastLDMI.Roster.ledger
#check FastLDMI.Roster.exact_action
#print FastLDMI.Saved.Evidence
#print FastLDMI.Saved.Instruction
#print FastLDMI.Saved.Line
#print FastLDMI.Saved.Attempt
#print FastLDMI.Saved.Contents
#print FastLDMI.Saved.Recipe
#print FastLDMI.Saved.Runs
#print FastLDMI.Saved.price
#check FastLDMI.Saved.active
#check FastLDMI.Saved.bounded
#print FastLDMI.Recording.Datum
#print FastLDMI.Recording.Detailed
#print FastLDMI.Recording.Bill
#print FastLDMI.Recording.Fee
#print FastLDMI.Recording.Records
#check FastLDMI.Recording.detail
#check FastLDMI.written_D25W
#check FastLDMI.replayed_D25W
#check FastLDMI.instructions_D25W
#check FastLDMI.unit_cost_D25W
#check FastLDMI.answered_D25W
#print FastLDMI.Recording.Executes
#print FastLDMI.Recording.load
#print FastLDMI.Console.Detailed
#print FastLDMI.Console.Native
#print FastLDMI.Console.Executes
#print FastLDMI.Console.Output
#print FastLDMI.Console.Routine
#print FastLDMI.Console.Gate
#check FastLDMI.Console.equivalent
#check FastLDMI.Console.body_ok
#check FastLDMI.Audit.Matoya.evaluation
#print FastLDMI.Wires.Driven
#print FastLDMI.Wires.Aligned
#print FastLDMI.Locals.Plan
#check FastLDMI.Locals.iff_expand
#print FastLDMI.Wires.Direct.Device
#check FastLDMI.Wires.Direct.service_exact
#print FastLDMI.Evaluates
#print FastLDMI.Global.Program.executes
#print FastLDMI.Global.Program.routed
#print FastLDMI.Operational.erase
#print FastLDMI.Global.Program.Transcript.operations
#print FastLDMI.Global.Program.Transcript.cost
#print FastLDMI.CallTree.duration
#print FastLDMI.CallTree.Piece.ticks
#print FastLDMI.CallTree.Framed
#check FastLDMI.CallTree.Framed.tally
#print FastLDMI.Global.Program.Transcript.Accounted
#print FastLDMI.Global.Program.Transcript.Expanded
#print FastLDMI.Global.Program.Transcript.Detailed
#check FastLDMI.executes_iff_operates
#print FastLDMI.Operates
#print FastLDMI.operationCount
#print FastLDMI.OperandRun
#print FastLDMI.Addressed
#print FastLDMI.Listing.Instruction
#print FastLDMI.Listing.Instruction.ticks
#print FastLDMI.Listing.Invoice
#print FastLDMI.Listing.Label
#print FastLDMI.Listing.Command
#print FastLDMI.Listing.compile
#print FastLDMI.Listing.Slot.Exec
#print FastLDMI.Instructions
#print FastLDMI.Subcalls.Realize
#print FastLDMI.Subcalls.Code
#print FastLDMI.Subcalls.Code.run
#print FastLDMI.Subcalls.Token
#print FastLDMI.Subcalls.Bill
#print FastLDMI.Subcalls.Token.ticks
#print FastLDMI.Boundary.Funded
#print FastLDMI.Boundary.Invoice
#check FastLDMI.Boundary.Expand.same
#check FastLDMI.Boundary.Replay.segment
#check FastLDMI.Boundary.compiled_productive
#print FastLDMI.Operational.Safe
#print FastLDMI.ReductionAudit.ceiling
#print FastLDMI.ReductionAudit.permitted
#check FastLDMI.ReductionAudit.inspected_iff
#check FastLDMI.integer_five_halves_traced
#check FastLDMI.executes_iff_runs
#check FastLDMI.integer_five_halves
#print FastLDMI.Runs
#print FastLDMI.Operational.run
#print FastLDMI.Operational.install
#print FastLDMI.Operational.Transcript.cost
#print FastLDMI.Whole.ticks
#print FastLDMI.Whole.Event.cost
#print FastLDMI.Scaling.DigitSteps.Block.cost
#print FastLDMI.IntegerAlgorithm
#print FastLDMI.Executes
#print FastLDMI.IntegerSpec
#print FastLDMI.Common
#print FastLDMI.IsSkew
#print FastLDMI.maxWeight
#print axioms FastLDMI.weighted_linear_delta_matroid_intersection

set_option maxHeartbeats 20000000 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let checks := #[``FastLDMI.weighted_linear_delta_matroid_intersection,
    ``FastLDMI.Audit.Mass.given,
    ``FastLDMI.Audit.Mass.completed,
    ``FastLDMI.Audit.Mass.fixed_of_bounded,
    ``FastLDMI.Audit.Mass.fixed_of_evaluates,
    ``FastLDMI.Audit.Mass.public_width,
    ``FastLDMI.Audit.Mass.fixed_by_time,
    ``FastLDMI.Movement.assess_eq,
    ``FastLDMI.Movement.launch_fits,
    ``FastLDMI.Movement.width_fits,
    ``FastLDMI.Movement.width_value,
    ``FastLDMI.Movement.select_implements,
    ``FastLDMI.Movement.seek_fits,
    ``FastLDMI.Movement.broadcast_exact,
    ``FastLDMI.Movement.quoteAll_fits,
    ``FastLDMI.Movement.raiseAll_fits,
    ``FastLDMI.Movement.high_eq,
    ``FastLDMI.Movement.coverage,
    ``FastLDMI.Movement.receipt,
    ``FastLDMI.Movement.bounded,
    ``FastLDMI.Movement.transfer,
    ``FastLDMI.Movement.harvest_action,
    ``FastLDMI.Roster.harvest_action,
    ``FastLDMI.Audit.HarvestTrace.run_exact,
    ``FastLDMI.replayed_D25W,
    ``FastLDMI.Audit.LiveMM.dispatch,
    ``FastLDMI.Audit.LiveMM.on_constants,
    ``FastLDMI.Audit.LiveMM.family,
    ``FastLDMI.Audit.LiveMM.solve_eq,
    ``FastLDMI.Audit.LiveTables.family,
    ``FastLDMI.Audit.LiveTables.installed,
    ``FastLDMI.Audit.LiveTables.installed_iff,
    ``FastLDMI.Audit.MarkedTrace.boot_exact,
    ``FastLDMI.Audit.MarkedTrace.watch_exact,
    ``FastLDMI.Audit.MarkedTrace.respond_exact,
    ``FastLDMI.Audit.DemandTrace.prepare_exact,
    ``FastLDMI.Audit.DemandTrace.solve_exact,
    ``FastLDMI.ServiceSteps.header_paid,
    ``FastLDMI.ServiceSteps.dispatch_paid,
    ``FastLDMI.ServiceSteps.exact_each,
    ``FastLDMI.ServiceSteps.exact_sum,
    ``FastLDMI.ServiceSteps.issued,
    ``FastLDMI.ServiceSteps.sublist_budget,
    ``FastLDMI.ServiceSteps.drop_cost,
    ``FastLDMI.ServiceSteps.marker_stream,
    ``FastLDMI.ServiceSteps.shaped,
    ``FastLDMI.ServiceSteps.books,
    ``FastLDMI.ServiceSteps.segments,
    ``FastLDMI.ServiceSteps.lower_exact,
    ``FastLDMI.ServiceSteps.enter_all,
    ``FastLDMI.ServiceSteps.integrated,
    ``FastLDMI.ServiceSteps.strict,
    ``FastLDMI.ServiceSteps.bounded,
    ``FastLDMI.ServiceSteps.transfer,
    ``FastLDMI.instructions_D25W,
    ``FastLDMI.Audit.DemandTrace.dispatch_paid,
    ``FastLDMI.Audit.DemandTrace.protect,
    ``FastLDMI.ServiceSteps.movement_pos,
    ``FastLDMI.ServiceSteps.preset_pos,
    ``FastLDMI.ServiceSteps.entry_pos,
    ``FastLDMI.ServiceSteps.marked_pos,
    ``FastLDMI.ServiceSteps.work_pos,
    ``FastLDMI.ServiceSteps.fee_pos,
    ``FastLDMI.ServiceSteps.ticks_pos,
    ``FastLDMI.ServiceSteps.length_le,
    ``FastLDMI.ServiceSteps.sublist_strict,
    ``FastLDMI.ServiceSteps.sublist_iff,
    ``FastLDMI.ServiceSteps.recover,
    ``FastLDMI.ServiceSteps.toFine_route,
    ``FastLDMI.ServiceSteps.route_toFine,
    ``FastLDMI.ServiceSteps.equal_rate,
    ``FastLDMI.ServiceSteps.named_positive,
    ``FastLDMI.ServiceSteps.charges,
    ``FastLDMI.ServiceSteps.method_pos,
    ``FastLDMI.ServiceSteps.single_flat,
    ``FastLDMI.ServiceSteps.faithful,
    ``FastLDMI.ServiceSteps.certify,
    ``FastLDMI.ServiceSteps.complete_transfer,
    ``FastLDMI.unit_cost_D25W,
    ``FastLDMI.Gate.View.verified,
    ``FastLDMI.Gate.View.Flow.send_paid,
    ``FastLDMI.Gate.Paid.form_word,
    ``FastLDMI.Gate.Paid.form_paid,
    ``FastLDMI.Gate.View.issue_clock,
    ``FastLDMI.Gate.Traces.run_iff,
    ``FastLDMI.Gate.Traces.trace,
    ``FastLDMI.Gate.Traces.call_list,
    ``FastLDMI.Gate.Built.iff,
    ``FastLDMI.Gate.built,
    ``FastLDMI.Gate.prepared,
    ``FastLDMI.Gate.rootCalls,
    ``FastLDMI.answered_D25W,
    ``FastLDMI.Gate.verified,
    ``FastLDMI.Gate.termination,
    ``FastLDMI.Gate.Route.forced,
    ``FastLDMI.Gate.Control.series,
    ``FastLDMI.Gate.batches,
    ``FastLDMI.Gate.serviceWords,
    ``FastLDMI.Gate.Paid.word,
    ``FastLDMI.Gate.authentic,
    ``FastLDMI.Gate.agreed,
    ``FastLDMI.Gate.replies,
    ``FastLDMI.Gate.processed,
    ``FastLDMI.Gate.result,
    ``FastLDMI.Gate.emitted,
    ``FastLDMI.Gate.finishes,
    ``FastLDMI.Gate.termination_flat,
    ``FastLDMI.Gate.readback,
    ``FastLDMI.Gate.fact,
    ``FastLDMI.Gate.guaranteed,
    ``FastLDMI.Gate.transfer,
    ``FastLDMI.ChargePairs.replay_exact,
    ``FastLDMI.ChargePairs.align,
    ``FastLDMI.ChargePairs.supplied,
    ``FastLDMI.ChargePairs.partial_bill,
    ``FastLDMI.Audit.Mass.transfer,
    ``FastLDMI.Recording.lossless,
    ``FastLDMI.Recording.visible_injective,
    ``FastLDMI.Recording.unique_fee,
    ``FastLDMI.Recording.priced,
    ``FastLDMI.Recording.bill_unique,
    ``FastLDMI.Recording.itemized,
    ``FastLDMI.Recording.realize,
    ``FastLDMI.Recording.drives,
    ``FastLDMI.Recording.clocks,
    ``FastLDMI.Recording.outcome,
    ``FastLDMI.Recording.amount,
    ``FastLDMI.Recording.cut,
    ``FastLDMI.Recording.join,
    ``FastLDMI.Recording.positive,
    ``FastLDMI.Recording.detail,
    ``FastLDMI.Recording.loaded,
    ``FastLDMI.Recording.recovered,
    ``FastLDMI.Recording.source_injective,
    ``FastLDMI.Recording.runs_iff,
    ``FastLDMI.Recording.answer,
    ``FastLDMI.Recording.match_log,
    ``FastLDMI.Recording.time,
    ``FastLDMI.written_D25W,
    ``FastLDMI.Saved.evidence,
    ``FastLDMI.Saved.certify,
    ``FastLDMI.Saved.active,
    ``FastLDMI.Saved.selected,
    ``FastLDMI.Saved.choose,
    ``FastLDMI.Saved.configured,
    ``FastLDMI.Saved.install,
    ``FastLDMI.Saved.mounted,
    ``FastLDMI.Saved.on_batch,
    ``FastLDMI.Saved.on_watch,
    ``FastLDMI.Saved.carried,
    ``FastLDMI.Saved.issues,
    ``FastLDMI.Saved.observable,
    ``FastLDMI.Saved.exact_cost,
    ``FastLDMI.Saved.same,
    ``FastLDMI.Saved.prices_unique,
    ``FastLDMI.Saved.bounded,
    ``FastLDMI.Saved.columns_affine,
    ``FastLDMI.Saved.slots_formula,
    ``FastLDMI.Roster.ledger,
    ``FastLDMI.Roster.balance,
    ``FastLDMI.Roster.itemized,
    ``FastLDMI.Roster.certified,
    ``FastLDMI.Roster.instructions,
    ``FastLDMI.Roster.detailed,
    ``FastLDMI.Roster.standard,
    ``FastLDMI.Roster.exact_action,
    ``FastLDMI.Roster.Matches.calls,
    ``FastLDMI.Roster.Matches.issued,
    ``FastLDMI.Roster.Matches.layout,
    ``FastLDMI.Console.detailed,
    ``FastLDMI.Console.native,
    ``FastLDMI.Console.single,
    ``FastLDMI.Console.equivalent,
    ``FastLDMI.Console.forward,
    ``FastLDMI.Console.backward,
    ``FastLDMI.Console.body_ok,
    ``FastLDMI.Console.issue_single,
    ``FastLDMI.Console.Routine.single,
    ``FastLDMI.Console.Series.single,
    ``FastLDMI.Console.prefix_exact,
    ``FastLDMI.Console.output_single,
    ``FastLDMI.Console.output_forward,
    ``FastLDMI.Console.output_backward,
    ``FastLDMI.Audit.Matoya.evaluation,
    ``FastLDMI.Audit.Matoya.execution,
    ``FastLDMI.Wires.driven, ``FastLDMI.Wires.Aligned.unique,
    ``FastLDMI.Wires.aligned_iff,
    ``FastLDMI.Wires.Direct.service_exact,
    ``FastLDMI.Wires.Direct.exact_scalar,
    ``FastLDMI.Locals.Plan.terminates,
    ``FastLDMI.Locals.installed,
    ``FastLDMI.Locals.Stored.expand,
    ``FastLDMI.Locals.written_mask,
    ``FastLDMI.Locals.iff_expand,
    ``FastLDMI.Subcalls.Code.unique, ``FastLDMI.Subcalls.recorded,
    ``FastLDMI.Listing.covers, ``FastLDMI.Listing.Executes.invoice,
    ``FastLDMI.executes_iff_operates, ``FastLDMI.Instructions.each_step,
    ``FastLDMI.Subcalls.Realize.bill, ``FastLDMI.instructions_exist,
    ``FastLDMI.executes_iff_evaluates, ``FastLDMI.explicit_D25W, ``FastLDMI.named_intersection,
    ``FastLDMI.ReductionAudit.inspected_iff, ``FastLDMI.ReductionAudit.stages,
    ``FastLDMI.Operational.expanded, ``FastLDMI.Boundary.Replay.invoice,
    ``FastLDMI.Boundary.Expand.same, ``FastLDMI.Boundary.compiled_productive,
    ``FastLDMI.Operational.surface, ``FastLDMI.CallTree.digit_permitted,
    ``FastLDMI.CallTree.Framed.individual, ``FastLDMI.ServiceTime.compiled_certified,
    ``FastLDMI.CallTree.Framed.lower, ``FastLDMI.Global.Program.framed,
    ``FastLDMI.Operational.accounted, ``FastLDMI.Operational.transfer, ``FastLDMI.Runs.safe,
    ``FastLDMI.CheckedTables.rectangular, ``FastLDMI.CheckedTables.family,
    ``FastLDMI.CheckedTables.grid_exact, ``FastLDMI.CheckedTables.grid_ok,
    ``FastLDMI.CheckedTables.tile, ``FastLDMI.CheckedTables.package, ``FastLDMI.CheckedTables.search,
    ``FastLDMI.CheckedTables.installed, ``FastLDMI.CheckedTables.scheme,
    ``FastLDMI.CheckedTables.choose, ``FastLDMI.CheckedTables.transfer,
    ``FastLDMI.integer_five_halves_traced,
    ``FastLDMI.integer_five_halves,
    ``FastLDMI.Executes,
    ``FastLDMI.MM.matrix_kernels,
    ``FastLDMI.MM.Realizes.report,
    ``FastLDMI.MM.Realizes.pivot,
    ``FastLDMI.Blocking.Tree.BandInput.Swift.direct_builds,
    ``FastLDMI.Blocking.Tree.BandInput.Swift.physicalReader_ok,
    ``FastLDMI.TS2.Plant.valid,
    ``FastLDMI.integer_five_halves_concrete]
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  for nm in checks do
    unless (env.checked.get.find? nm).isSome do throwError "Missing declaration {nm}"
    let (_,found) := ((CollectAxioms.collect nm).run env).run state
    for a in found.axioms do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {nm}"
    state := found
    logInfo m!"Checked {nm}"
  logInfo m!"Cumulative transitive axioms {state.axioms}"
