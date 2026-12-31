import Rank2.OnlineInner.Dense
import Rank2.Internal.Radar

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Degree
open Internal.Star.Flash

theorem limit_eq : Flash.limit = 16 := by
  apply Nat.le_antisymm
  · unfold Flash.limit
    refine Finset.sup_le fun i _ => ?_
    change (mark i).bound ≤ 16
    rcases i with _ | i | j | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | b
    · exact (by decide : y.bound ≤ 16)
    · exact (by decide : (SquareF.det (side 0 0)).bound ≤ 16)
    · exact (by decide : (SquareF.det (side 0 0)).bound ≤ 16)
    · fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> fin_cases q <;> decide
    · cases b <;> decide
  · exact le_trans (by decide) (Flash.bound (.inr (.inr (.inr (.inr (.inr (.inr false)))))))

theorem radar_eq : Radar.degree = 18 := by rw [Radar.degree,limit_eq]

end Degree

end Rank2.OnlineInner
