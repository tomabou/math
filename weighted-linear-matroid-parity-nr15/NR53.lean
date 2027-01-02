import NR53.Main
import NR53.OperationAudit
import NR53.ReadReserve
import NR53.Worked
import NR53.RefCode

/-!
`NR53.Main` proves `NR53.weighted_linear_matroid_parity`.
`NR53.OperationAudit` checks the scalar programs that implement local lookups.
`NR53.ReadReserve` verifies the effect of a change in the initial read charge.
`NR53.Worked` specializes the theorem to the four-row example.
`NR53.RefCode` is imported only for the small, executable regression tests in
`Examples.lean`. The proof in `NR53.Main` does not import this reference solver.
-/
