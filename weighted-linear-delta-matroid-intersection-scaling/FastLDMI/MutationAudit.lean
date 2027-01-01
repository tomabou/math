import FastLDMI.Audit.Mutation.Egret
import FastLDMI.Audit.Mutation.Shear

/-! # In-place execution checks

* `FastLDMI.Audit.Mutation.Rows.run_eq` reorders the recursive shear so no
  stack frame retains an old matrix directory.
* `FastLDMI.Audit.Mutation.Scratch.evaluate_time` and
  `FastLDMI.Audit.Mutation.Scratch.evaluate_ok` remove dependence on
  automatic initialization of the heavy-search output table.

The scope of the check is documented in `Updates.md`.
-/
