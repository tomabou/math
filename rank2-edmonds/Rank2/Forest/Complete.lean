import Rank2.Forest.TariffComplete
import Rank2.Forest.Charged
import Rank2.Meso.Speed
import Rank2.Merge.Pair
import Rank2.Fast.Separation
import Rank2.Fast.AvoidBound

/-!
# The three modes of search

All non-internal operations are provided here by their certified
implementations. The scalar internal transfer computations have a
decision interface and a separate constructive interface.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Meso Internal

variable {ε : ℝ}

structure Transfers : Prop where
  build : ∀ η : ℝ, 0 < η → Internal.Speed η
  decide : ∀ η : ℝ, 0 < η → Internal.Decision.Speed η

namespace Transfers
variable (h : Transfers)

include h

theorem supply (η : ℝ) (he : 0 < η) : Epoch.Supplied η :=
  Epoch.supplied he (Delay.speed he) (Merge.pairs 2 3 he)
    (Fast.avoidance 2 he) (Fast.separation he) (h.build η he) (h.decide η he)

theorem stationary (ε : ℝ) (he : 0 < ε) : Station.Speed ε := by
  obtain ⟨η,hη,hv,ht⟩ := Tariffs.small_bound he
  exact Epoch.stationary (h.supply _ hη) hv ht

theorem small (ε : ℝ) (he : 0 < ε) : SmallPhase ε := by
  obtain ⟨η,hη,hv,ht⟩ := Tariffs.small_bound he
  exact Epoch.small (h.supply _ hη) hv ht

theorem medium (ε : ℝ) (he : 0 < ε) : MidPhase ε :=
  Epoch.medium h.supply (Tariffs.medium_bound he)

end Transfers
end Rank2.Forest

