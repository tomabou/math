import FastLDMI.Execution.Candidates.Mounted
import FastLDMI.Execution.Candidates.Normalize
import FastLDMI.Execution.Candidates.Installed
import FastLDMI.Execution.Candidates.Threshold

/-! # Pivot candidates, clip arithmetic and local guards

* `Candidates.scan_eq` gives a decreasing counter implementation of
  `Adapt.pick`. `preferred_eq` treats the one-element priority prefix in
  `Prefer.choose`, while `mounted_eq` retains the older pivot policy.
* `normalize_eq` composes the counter, the four explicit cell
  expressions and the mask countdown. `normalize_valid` identifies
  the nonzero divisor, the output price vector and the exact cost.
* `scope`, `emit` and `items` use the stored length from the forward
  vector copy. `assess_eq` exposes the factor-128 arithmetic.
-/
