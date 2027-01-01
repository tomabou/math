import FastLDMI.Audit.Signed.OneSource
import FastLDMI.Audit.Signed.Blocking
import FastLDMI.Audit.Signed.Printed
import FastLDMI.Audit.Signed.Entry
import FastLDMI.Audit.Signed.Mount
import FastLDMI.Audit.Signed.Queries
import FastLDMI.Audit.Signed.Offers
import FastLDMI.Audit.Signed.Ruler

/-!
# Signed arithmetic of the optimization subroutines

All lemmas live in `FastLDMI.Audit.Signed`. This file adds local size
certificates for the original programs. It does not strengthen their
input requirements or add any run-time maximum, permutation or vector
comparison.

* `first`, `carry` and `build` follow the paid initializations. The
  largest restored magnitude is bounded by the incoming fee magnitude
  plus one old price bound and one edge length bound. `threshold`
  bounds the sum defining the width-search cutoff.
* `update` reduces the variable factor in the signed product to a sign.
  `displacement` matches all prices across a walk to old labels with
  displacement bounded by its duration. The permutation exists by a
  nonzero determinant term and serves only as a proof witness.
* `oneSource` retains the launch cost and certificate and bounds the
  returned outer prices by `12*n*B+2` for dimension `n` and actual maximum
  stored active price magnitude `B`. `limits`, `tape_read` and
  `score_range` identify both accumulation streams and the four additions.
  `charge_offer` also bounds the natural scores of unsuccessful or padded
  candidates before clipping, for bounded recursive input weights.
* `blocking` uses the actual search run, including prices on unused
  auxiliary slots. For distance `d` at most the number of real pairs,
  every cut subtotal lies in `[0,d]`. The physical price sheet has
  magnitude at most `3*d+3`. `printed` bounds every metadata grade by
  `2*d+1`, with at most 22 ticks on the same reader.

These are local arithmetic size bounds. They do not impose a word length
or assert a global bit-complexity bound.
-/
