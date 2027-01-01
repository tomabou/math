import FastLDMI.Execution.Directory.Public

/-!
# Directory charges, measured against primitive operation lists

In namespace `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct`:

* `query_exact` uses only forward list visits and direct reads.
* `step_balance` relates the three physical operations to the posted amounts.
* `minimal` proves each amount is determined by the actual execution
  and the incoming and outgoing credits.
* `fresh` bounds all physical events, with no initial credit requirement.
-/

