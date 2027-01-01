import FastLDMI.Audit.Guards.Seek
import FastLDMI.Audit.Guards.Drive
import FastLDMI.Audit.Guards.Tripper
import FastLDMI.Audit.Guards.Discover
import FastLDMI.Audit.Guards.Flight
import FastLDMI.Audit.Guards.Chunks
import FastLDMI.Audit.Guards.Select
import FastLDMI.Audit.Guards.Box
import FastLDMI.Audit.Guards.Packet
import FastLDMI.Audit.Guards.Probe
import FastLDMI.Audit.Guards.Search
import FastLDMI.Audit.Guards.Doubled
import FastLDMI.Audit.Guards.Divide
import FastLDMI.Audit.CallTree.Decision

/-!
# Branches determined by metered computations

The guard computations, selected calls and their primitive operations
reconstruct the charge of each branch. The additional repetition test
at the numerical dispatcher is expanded by CallTree.decideNext_eq.
The role of these certificates is described in Branches.md.
-/
