import GMP.Near.Scale.Sizes
import GMP.Near.Scale.Compute

/-!
# Parameters and estimates for the near regimes

`compute` uses the reduced order and the batch parameter b+2.
`tiny_initial`, `Parameters.state`, and `query` apply to the three
catalog prices. Under `Size` the batch allowance is at most a
constant times the number of pairs times the logarithmic width.
-/
