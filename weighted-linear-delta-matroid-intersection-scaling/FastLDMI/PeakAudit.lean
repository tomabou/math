import FastLDMI.Audit.Peak.Wake
import FastLDMI.Audit.Peak.Walk
import FastLDMI.Audit.Peak.Load
import FastLDMI.Audit.Peak.Flat
import FastLDMI.Audit.Peak.Answer
import FastLDMI.Audit.Peak.Look

/-!
# Sparse peak observations in the physical reader

The declarations live in
`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit`.

* `train_ok`, `address_ok` and `reset_bound` supply the actual lists of
  numeric row addresses and the per-slot quotient and remainder.
* `materialize_ok` and `clear_ok` implement writes on those lists from
  arbitrary contents. The mask outside a list is a specification of the
  view. In particular these proofs require no zeroing pass over its
  complement.
* `last_ok` and `different_ok` cover the two uses of `Lite.inspectAt`.
  Their programs have no predicate or price parameter. `descend_ok`
  includes the preceding pending-address test.
* `flat_ok`, `answer_ok`, `rank_ok`, `residue_ok`, `visible` and
  `look_bound` handle the pivot scan for the cache, the terminal source
  pair, and the front sensor. A division at zero is implemented by a
  guarded literal. The streamed difference never needs its own array.
  The front sensor uses the selected index to run the next pass.

All scalar traces are compared by inequality with the published allowances.
The array values in `Input` refer to already supplied arrays, page handles
or a matrix row. These are local refinements for the installed readers,
not a cost theorem for arbitrary predicate arguments of `Lite.inspectAt`.
-/
