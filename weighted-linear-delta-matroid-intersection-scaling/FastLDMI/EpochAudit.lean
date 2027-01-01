import FastLDMI.Audit.Epoch.Complete

/-!
# Adaptive column delivery on the epoch branch

The namespace is
`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit`.

* `adaptive`, `beginTrial`, `bisect`, and `online` compute the search and
  the numerical deliveries together. The public answers, request
  streams, tables and both clock components agree exactly with those
  used by the original period.
* `render` interprets the same stage code on a table and diagonal data.
  `physicalPump_eq` checks the issued controller calls against that table.
  Within a pump a new column request cannot authorize a read. Only the
  child and the resumed parent receive the newly supplied table.
* `ReplayOn` uses the last trial's table, with its log and clock derived
  from physical poll and read calls. `ReplayMarks.ReadBack` also uses
  that table to recover packet marks. `Evaluate.unique` checks uniqueness
  independently of the prior correctness argument.
* `exact_period` is an iff for every admissible period at the actual
  numerical rates. Equality includes the result and the exact cost.
  `complete_period` packages existence, correctness and the unchanged
  amortized bound. The other side of the size test uses the separate
  wide controller in `Blocking.Pipe.Tier.LitePhysicalPath`.
-/
