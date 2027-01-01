import FastLDMI.Audit.QueryTrace.Total

/-!
# Scalar and call-level implementation of an ordinary root query

The namespace is `FastLDMI.Audit.QueryTrace`.

* `feed` prepares the physical matrix and the argument of the
  installed ordinary solver. Its actual output is supplied to
  `settle` to reconstruct the physical masks and gain.
* `extract_sites` and `settle_sites` identify all support operations
  in order, one per selected point. Each is priced using the handle
  and the bitmap passed to the corresponding operation.
* `fixed_operations` counts the remaining projections, argument pair
  constructions and jumps. It derives 38 from their event lists.
* `performs_iff` and `routine_iff` relate the new execution precisely
  to `Global.Finder.Batch.task` and `Platter.routine`.
* `run_iff` and `total` connect these executions to the demand handler.
  Only the final two modules need the demand interface.
-/

