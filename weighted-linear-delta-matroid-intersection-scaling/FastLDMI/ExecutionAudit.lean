import FastLDMI.Execution.Consequences
import FastLDMI.Execution.Typed
import FastLDMI.Execution.Guard
import FastLDMI.Execution.Included
import FastLDMI.Execution.Carry
import FastLDMI.Execution.Closure
import FastLDMI.Execution.ReadListing
import FastLDMI.CursorAudit
import FastLDMI.StackAudit

/-!
# Cross-checks on the public execution and its storage

The list parser recovers exactly the parameters fixed before any input
is seen. The assertions about examples in `Execution.Consequences` use
the unique pair returned in the main theorem.
-/

namespace FastLDMI

/-- The data in the finite description of the algorithm suffice to
recover every coefficient and control integer. -/
theorem listing_recovers (a : IntegerAlgorithm) :
    Global.Concrete.Listing.readParameters (listing a) = some a.val :=
  Global.Concrete.Listing.read_literal a

theorem listing_identifies (a b : IntegerAlgorithm) :
    Global.Concrete.Listing.readParameters (listing a) = some b.val ↔ a = b := by
  rw [listing_recovers,Option.some.injEq,Subtype.ext_iff]

end FastLDMI
