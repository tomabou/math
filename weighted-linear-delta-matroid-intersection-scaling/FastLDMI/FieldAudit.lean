import FastLDMI.Audit.Field.Affine
import FastLDMI.Audit.Field.Clip
import FastLDMI.Audit.Field.Compact
import FastLDMI.Audit.Field.Discrete
import FastLDMI.Audit.Field.Grid
import FastLDMI.Audit.Field.Installed
import FastLDMI.Audit.Field.Matched

/-!
# Scalar operations in the reductions and the matrix kernels

All results live in `FastLDMI.Audit.FieldCheck`. These are refinement
lemmas for the original executions, with their original cost observations.

* `directly_iff` installs the supplied unary test in both outer splices.
  `fixed`, `affine`, `matched` and `stages` check the four control trees,
  their loop dimensions, sum dispatches and primitive arithmetic.
* `Address.table` and `Address.stale` realize each tabulation by a series
  of consecutive writes. `Offset.dispatch_ok` and `checked_exact`
  account for the comparison, branch and selected offset or cell.
* `full_ok`, `report_installed` and `pivot_installed` locate all required
  sizes in fixed literals, input headers and precomputed frames.
  `stack_limit`, `table_sizes` and `grid_sizes` bound the integer powers.
* `eliminate_exact`, `principal_exact` and `Counter.run_exact` give the same
  outputs and costs using only the supplied unary field test. In the
  compact pivot the mask is traversed by a decreasing scalar counter.

See Field.md for scope and MatrixAudit for the stack, coefficient and
single-write interpretations of the same product and elimination code.
-/
