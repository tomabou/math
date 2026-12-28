import GMP.Sunrise.Finish
import GMP.Panels.Thick.NearDevice

/-!
# Both late batch procedures with their physical coordinate readers

The rank reader works on the current history and is part of the checked
code. No sorting, rank or table service is supplied by the input.
-/

namespace GMP.Sunrise

open GMP.Panels

theorem supplies : Provides := by
  intro W ask c
  exact Thick.near_device ask c Tour.History.checkedCurrent FrozenChart.rankBudget 2

theorem plain_program : Shelf.Conditional .plain := plain supplies

theorem packed_program : Shelf.Conditional .packed := packed supplies

end GMP.Sunrise
