import Rank2.OnlineAssets.Available
import Rank2.OnlineInner.Ready
import Rank2.OnlineExposure.Ready
import Rank2.OnlineSchedule.Fees

set_option autoImplicit false
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


/-- One choice of all numerical kernels for every instance size.
The slack is common to short calls and to both intermediate ranges. -/
theorem all_assets {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ Available η ∧ OnlineSchedule.Short ε η ∧
      OnlineSchedule.Range (49/100) (41/50) (17/25) ε η ∧
      OnlineSchedule.Range (17/25) (91/100) (18/25) ε η := by
  obtain ⟨η,hη,ht,h⟩ := OnlineSchedule.all_fees hε
  exact ⟨η,hη,ht,available hη (OnlineInner.ready hη (OnlineExposure.ready hη)),h⟩

end Rank2.OnlineAssets

