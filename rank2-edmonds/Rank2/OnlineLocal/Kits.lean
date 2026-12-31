import Rank2.OnlineLocal.Assemble
import Rank2.OnlineMerge.Many

/-! A cubic warm stage suffices to implement all compact tests. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border

theorem kits (w : ∃ f c a, Online.Warm f (1/2) ∧ Nonempty (Online.Executes f c a)) :
    ∃ f c a, Rated f ∧ Nonempty (Executes f c a) :=
  ready w (OnlineMerge.manySpeed (by norm_num))

end Rank2.OnlineLocal.Border
