import FastLDMI.Execution.Headers.Rack
import FastLDMI.Execution.Headers.Chip
import FastLDMI.Execution.Headers.Slate
import FastLDMI.Execution.Headers.Feed

/-!
# Stored array extents

Exact program equalities at the five vector consumers. In each case the
charged copy advances its own counter. The executable continuation only
reads that header and handles to arrays, with no query of the input list's
length. The specification index is erased.
-/

