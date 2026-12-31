import Rank2.Assembly.Pivot
import Rank2.LocalSpeed.Speed

/-! The large-gap and local-gap algorithms are now consequences of
the two final schedules and stationary search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem from_station {ε : ℝ} (hε : 0 < ε)
    (st : ∀ δ : ℝ, 0 < δ → Forest.Station.Speed δ)
    (middle : Stage.Middle (ε/2)) (warm : ∀ δ : ℝ, 0 < δ → Stage.Warm δ) : Target ε :=
  from_improve hε (fun _ h => Local.Improve.speed h st (warm _ (by norm_num))) middle warm

end Rank2

