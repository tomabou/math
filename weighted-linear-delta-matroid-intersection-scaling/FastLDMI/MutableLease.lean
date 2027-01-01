import FastLDMI.Audit.MutableLease.Period
import FastLDMI.Audit.MutableLease.Incoming

/-!
# Exact event times for the full table copies inside cache edits

The inner event proof applies to arbitrary payload types. The outer
theorem `FastLDMI.Audit.MutableLease.parsed` supplies each call with
its realized input, output, and contribution to the total clock.
`FastLDMI.Audit.MutableLease.scan` supplies the paid empty mask to the
whole packet stream and splits both original clocks. The main local
result `FastLDMI.Audit.MutableLease.period_iff` decomposes the service
clock for a complete epoch period, with a unique ordered trace.
-/
