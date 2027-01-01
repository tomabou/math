import FastLDMI.Gate.Local.Installed
import FastLDMI.Gate.Local.Single
import FastLDMI.Gate.Local.Many
import FastLDMI.Gate.Local.Reef

/-! # Local finite executions for cached solvers

`exact_call` applies to every `Linked` proof here and to the unconditional
`Audit.Calls.dale_prepare`. For the latter, `dale` also covers arbitrary
initial lists at the dispatch point. The other procedures have explicit
local domains. No bound on the result's running time is an input.
-/
