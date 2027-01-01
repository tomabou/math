import FastLDMI.Audit.Outside.Trial
import FastLDMI.Audit.Outside.Invoice
import FastLDMI.Audit.Outside.Jobs
import FastLDMI.Audit.Outside.Switch
import FastLDMI.Audit.Outside.Init
import FastLDMI.Audit.Outside.Period

/-!
# Sharing the charged result across dependent steps in blocking

The following refinements address uses of a value outside the constructor
that records its charge. These imports are downstream of the programs.

* `Tree.Tier.Payments` supplies `choose_exact`, `start_iff`, and `update_exact`.
  The paid tests select a single continuation. `Tree.Tier.Work.Sharing.replay_iff`
  reuses the matrix patch and the concatenated list in the next job.
* `Scalar.Lite.Hardware.Once` issues a joint numerical and CPU result.
  `dispatch_exact` and `numeric_exact` check the two projections, including
  the seed of the numerical service. `Pull.Execute.unique` and `Pull.delivered`
  express the trial as a deterministic pull of requests and responses.
  `Tree.BandInput.Swift.Wrapper.Visit.once` applies this to an installed
  reader. It preserves data and table charges and permits a smaller CPU bill.
* `Scalar.Tokens` consumes raw strokes and replies in order, with a unique
  parse. `Scalar.EpochAudit.Demand.same` and `complete` use this to refine
  a period under the stated rates and admission hypotheses.

Here `Tree` is short for `FastLDMI.Blocking.Tree`, and `Scalar` is short for
`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar`. The statements concern
the specific definitions they import. They do not assume a general syntactic
test for arbitrary unmetered Lean expressions.
-/
