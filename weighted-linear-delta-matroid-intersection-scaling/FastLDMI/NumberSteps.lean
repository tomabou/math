import FastLDMI.Execution.Number.Single
import FastLDMI.Execution.Number.Descending
import FastLDMI.Execution.Number.Trace
import FastLDMI.Execution.Number.Integer

/-!
# Execution of the numerical language

`FastLDMI.Steps.number_exact` verifies the computed result and primitive trace
length by induction on the code. `FastLDMI.Steps.preparation_trace` records the
handoff between sizing, parameter selection and the main controller.
`FastLDMI.Steps.number_five_halves` carries the integer-weight guarantee through
this operational preparation.
-/
