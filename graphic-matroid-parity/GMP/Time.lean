import GMP.Time.Input

/-!
# The U3 cost summation

The main statements are `GMP.Time.reduced_bound`, `GMP.Time.u3` and
`GMP.Time.u3_isBigO`. They combine the distance and progress fields of
`Trace`, the proved consequences of `GMP.Restart.Schedule`, and the local
implementation hypotheses in `Contracts`. In particular the contract for
the near-critical range is the explicit packed/unpacked case distinction,
with the additive powers and the ceiling logs retained.

These are conditional composition theorems. Constructing `Contracts` for
an implementation requires separate proofs of its schedules and costs.
-/
