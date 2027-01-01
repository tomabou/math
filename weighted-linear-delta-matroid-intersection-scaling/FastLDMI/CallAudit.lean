import FastLDMI.Audit.Calls.Platter
import FastLDMI.Audit.Calls.Stitch
import FastLDMI.Audit.Calls.Tables
import FastLDMI.Audit.Calls.Cove
import FastLDMI.Audit.Calls.Reef
import FastLDMI.Audit.Calls.Dale
import FastLDMI.Audit.Calls.Dune
import FastLDMI.Audit.Calls.Brook

/-!
# Relational semantics of calls in the weighted intersection program

All eighteen caller definitions that reach `Pulse.call` directly have
a theorem in `FastLDMI.Audit.Calls` with conclusion `Linked`.

* `Linked.iff` writes the exact returned value and elapsed time using
  an execution of the invoked task and no fallback.
* `Linked.ensures` translates both the postcondition and time bound.
* `Linked.erase` and `Linked.fallback` prove independence of the
  totalization argument, also at the level of the paid pulse itself.

See `Calls.md` for the correspondence and input hypotheses.
-/
