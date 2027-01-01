import FastLDMI.Audit.Cells
import FastLDMI.Audit.Tabulate
import FastLDMI.Execution.Typed
import FastLDMI.Audit.Scan
import FastLDMI.Audit.Sites.Setup
import FastLDMI.Audit.Sites.Panel
import FastLDMI.Audit.Sites.Allow
import FastLDMI.Audit.Pair.Conclusion
import FastLDMI.Audit.Pair.Probe
import FastLDMI.Audit.Pair.Startup
import FastLDMI.Audit.Pair.PageLoad
import FastLDMI.Audit.Pair.Physical
import FastLDMI.Audit.Pair.Exact
import FastLDMI.Audit.Pair.Method
import FastLDMI.Audit.Pair.Moves

/-!
# Local computations with payments made outside a syntactic constructor

The table loops, initializers and service paths here explain the remaining
value projections checked by the separate PairAudit.lean diagnostic.
See Pairing.md for the relation between the modules and their use sites.
-/
