import Rank2.Forest.Complete
import Rank2.Assembly.Phases
import Rank2.Internal.NoCenter

/-! Assembly of the target bound from the sole remaining scalar
transfer interface on atoms with no universal vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem from_internal {ε : ℝ} (he : 0 < ε) (h : Forest.Transfers) : Target ε :=
  from_phases he h.stationary h.small h.medium

namespace Internal.Cut

theorem transfers (h : ∀ η : ℝ, 0 < η → ∀ flag : Bool,
    ResidualSpeed flag (Star.exponent flag η)) : Forest.Transfers :=
  ⟨fun η he => ResidualSpeed.speed (h η he true) he,
    fun η he => ResidualSpeed.decision (h η he false) he⟩

end Internal.Cut

theorem from_residual {ε : ℝ} (he : 0 < ε)
    (h : ∀ η : ℝ, 0 < η → ∀ flag : Bool,
      Internal.Cut.ResidualSpeed flag (Internal.Star.exponent flag η)) : Target ε :=
  from_internal he (Internal.Cut.transfers h)

end Rank2

