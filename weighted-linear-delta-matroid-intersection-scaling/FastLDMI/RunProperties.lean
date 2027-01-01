import FastLDMI.Execution.Signed

/-!
# Checks on the execution in the public theorem

* `Runs.setup` gives both numerical programs, all transfers and the body.
* `Runs.order` derives the sequence of digit calls and exact divisions.
* `Runs.invoice` partitions the observed cost into the disjoint charges
  for numeric setup, reduction primitives, scaling primitives, initial
  computation and the list of digit refinements.
* `Runs.exact_division` proves positivity, the magnitude bound and exactness
  of every division by two used in the signed scaling loop.
-/

