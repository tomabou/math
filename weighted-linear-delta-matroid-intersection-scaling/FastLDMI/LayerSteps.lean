import FastLDMI.Audit.LayerSteps.Direction
import FastLDMI.Audit.LayerSteps.Reject

/-!
# Running the orientation layers with an explicit depth counter

In `FastLDMI.Audit.LayerSteps`, `run_exact` identifies the returned board and
the cost of the executed instructions with those of `ClosedCapsule.build`.
The initial phase is `enter`. A positive counter is decremented before scanning
the pending list. An empty scan transfers to the next layer. The proof uses
the length of the pending list only for termination. The `reject` lemma shows
that a bad pending node returns after 17 primitive operations at any depth.

The eight types of component calls and their actual arguments appear in
`Call`. Each charge comes from the indicated subroutine in `perform`.
The `direction` and `orient` theorems include input loading and final dispatch.
-/
