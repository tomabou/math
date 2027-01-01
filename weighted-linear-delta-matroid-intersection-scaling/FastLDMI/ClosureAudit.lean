import FastLDMI.Audit.Closures.Filters
import FastLDMI.Audit.Closures.Carry
import FastLDMI.Audit.Closures.Masked
import FastLDMI.Audit.Closures.Pass
import FastLDMI.Audit.Closures.Publish
import FastLDMI.Audit.Closures.Signal
import FastLDMI.Audit.Closures.Slots
import FastLDMI.Audit.Closures.Warmup
import FastLDMI.Audit.Closures.Ordered
import FastLDMI.Audit.Closures.Resume
import FastLDMI.Audit.Closures.Spots
import FastLDMI.Audit.Closures.Suffix
import FastLDMI.Audit.Closures.SweepCells

/-!
# Materialization checks for functional array results

The imported lemmas identify explicit scalar traversals computing both the
data and a matching or smaller charge. Some are intentionally local to a
caller (Relay.markAll) or to the addresses visible in a given frame (Tiles,
Shield, Lanes). Empty tag columns are initialized in the paid page pass.
The trie implementation starts from one or two flat roots.
Consecutive scans use scalar counters. Blocking search keeps one
offset per column, including the exhausted sentinel.

The extensional views are specifications of stored contents. They need
not be evaluated by another loop. These are refinements of the named
programs; the types of arbitrary higher-order functions are unrestricted.
-/
