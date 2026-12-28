import GMP.Panels.Direction.Reviews
import GMP.Invoices.Declare

/-!
# The geometric certificate used by the short program
-/

namespace GMP.Records

open GMP.Panels

theorem directions : Directions := by
  intro n m k G s t a _ _ _ _ h _ _ L lib S stored
  exact ⟨FrozenChart.Bag.geometrical lib stored⟩

theorem short_program : Shelf.Conditional .short := short directions

end GMP.Records

