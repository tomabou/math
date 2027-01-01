import FastLDMI.TierAudit
import FastLDMI.Blocking.Pipe.Tier.HandlePeriod

/-! Tagged column access in the compressed band reader.

`FastLDMI.Blocking.Tree.BandInput.Swift.tagged_exact` extends the scalar refinement through
the circuit builder and decoder. The builder works on tagged row pointers.
The decoder accesses a delayed row using the supplied buffer and aperture.
For a valid service the execution exists and is unique, with the complete
reader report and the same two clocks.

`FastLDMI.Blocking.Tree.BandInput.Swift.storage_exact` isolates the
interpretation of resident pointer tags in a representation predicate.
`FastLDMI.Blocking.Tree.Tier.Wide.served_iff` identifies this execution
with the period used in the enclosing search, including its total charge.
-/
