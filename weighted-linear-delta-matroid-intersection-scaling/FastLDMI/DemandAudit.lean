import FastLDMI.Audit.DemandTrace.Branches
import FastLDMI.Audit.DemandTrace.Domain

/-!
# Exposing a compressed root and entering the search

The namespace is `FastLDMI.Audit.DemandTrace`. The setup supplies
`make r d tt ii u width` where `r` is the cache rig. The two paths are
`prepare c x` and `solve c y`. Theorems `prepare_exact` and `solve_exact`
match both returns and clocks for every input.

* `absent`, `mismatch` and `ready` distinguish the three cache branches.
  On success, the only compound call is the installed allocation plan.
  All readout work, including matrix tabulation and collecting sizes,
  is recorded in single instructions. Theorem `addressable` bounds the
  resulting lookup addresses, even for an arbitrary parent array.
* `solve_calls` gives both compound invocations with their arguments and
  `solve_count` gives the exact remaining scalar cost. The first call
  constructs the state which is used in the second.
* The totalized denotation of a deterministic call outside its domain
  is only for specifying the argument expressions. For the search
  domain, `search_paid` proves finite execution. Theorem `solve_iff`
  relates both return and time directly to such a finite execution.
  `solve_domain` adds the finite execution witnesses for all unskipped
  desk calls dispatched while constructing the input to that query.
-/
