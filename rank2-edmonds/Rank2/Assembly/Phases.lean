import Rank2.Assembly.Station
import Rank2.Meso.Band

/-! It suffices to implement the three variants of one search in the
forest: stationary, exact and with a specified stopping gap. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem from_phases {ε : ℝ} (hε : 0 < ε)
    (st : ∀ δ : ℝ, 0 < δ → Forest.Station.Speed δ)
    (small : ∀ δ : ℝ, 0 < δ → Meso.SmallPhase δ)
    (middle : ∀ δ : ℝ, 0 < δ → Meso.MidPhase δ) : Target ε :=
  from_station hε st (Meso.middle (half_pos hε) (small _ (half_pos hε))
    (middle _ (half_pos (half_pos hε)))) fun _ h => Meso.warm h (small _ h)

end Rank2

