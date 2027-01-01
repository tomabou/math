import FastLDMI.Audit.Dual.Bounds

/-!
# Integer price bounds along the actual scaling execution

The public results here are in `FastLDMI.Audit.Dual`.

* `replay` preserves the output and the exact duration of the complete
  integer optimizer in both directions. `optimizer` packages this with
  termination, determinacy, optimality and the original cost estimate.
  It uses the legal storage interface, with the same cache conditions
  as `Numeric.Entry.StorageOps.Licensed.optimize`.
* `annotated` keeps the original scaling script. Each of its two callbacks
  records the actual entry and `Post`, including the numerical `DigitRun`
  on the same physical state and clock. Only proof annotations change.
* `Frame` bounds prices, fees, marks and edge length. Both kinds of raise
  record `Shift`. Theorems `Shift.operands` and `Shift.carry` bound the
  actual operands and results and every entry of the issued width table.
  `Frame.gap` and `Frame.threshold` give corresponding bounds on differences
  of subtotals and on the metered width-search cutoff at such a node.

Writing J for the mark quota and B for the incoming prefix magnitude,
each fee is bounded in absolute value by U = 4 (B + base J + J).
If the initial terminal magnitudes are bounded by P and the initial
total edge length is L, every terminal magnitude is bounded by
2 n U + 2 P + L. Each movement is at most that amount plus P.
The proof includes deleted slots, which may still be overwritten.
The spread is controlled by literal edge shortening, never by multiplying
a running price by the magnitude of another running price.

For the sign call, P = 2 (1 + base J) and L = 0. For a warm start, P is
the sum of L and the old canopy's maximum stored price magnitude Q. The
checked scaling pass bounds B by `Driver.Shield.width n W` on every warm
start. The bound is local in the *incoming* canopy Q and L. It does not
assert an input-only bit bound on all internal forest prices.
-/
