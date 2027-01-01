import FastLDMI.Audit.StrictScalars.Alarm
import FastLDMI.Audit.StrictScalars.Vote
import FastLDMI.Audit.StrictScalars.Parse
import FastLDMI.Audit.StrictScalars.Tables
import FastLDMI.Audit.StrictScalars.Dual
import FastLDMI.Audit.StrictScalars.Patch
import FastLDMI.Audit.StrictScalars.Normalize

/-! Scalar comparisons, indexed cells, and explicit guards on divisors.
The refinements coincide with the original high-level calls on both
values and elapsed cost, including the zero case. See StrictScalars.md. -/
