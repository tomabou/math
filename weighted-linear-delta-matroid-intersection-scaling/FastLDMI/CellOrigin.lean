import FastLDMI.Audit.CellOrigin.Current
import FastLDMI.Audit.CellOrigin.Exposure
import FastLDMI.Audit.CellOrigin.Fired
import FastLDMI.Audit.CellOrigin.Install
import FastLDMI.Audit.CellOrigin.Packet
import FastLDMI.Audit.CellOrigin.Uses
import FastLDMI.Audit.CellOrigin.Visible

/-!
# Provenance of stored contacts and private replay scratch

See CellOrigin.md. The high-level exchange refinement is
`FastLDMI.Audit.CellOrigin.Isolated.exchange`. The later use of a captured
ticket is covered by `FastLDMI.Audit.CellOrigin.Covers.fetch` and
`FastLDMI.Audit.CellOrigin.Uses.actual`. The complete visible scan is
covered by `FastLDMI.Audit.CellOrigin.Counters.scan_fits`.
-/
