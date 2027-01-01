import FastLDMI.Audit.HalfAudit.Alarm
import FastLDMI.Audit.HalfAudit.Ship

/-! # Exact halving in the alarm, common-width and individual-width solvers

`FastLDMI.HalfAudit.search_local` confines every paid candidate comparison
and test to the chosen grid. `schedule_open` replaces division throughout
the alarm procedure. The separate `common_iff` and `individual_iff` replace
division on the returned doubled widths throughout their callers. All
statements preserve the exact returned values and execution costs.
-/
