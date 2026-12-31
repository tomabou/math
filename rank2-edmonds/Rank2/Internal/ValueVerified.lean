import Rank2.Internal.ValueComplete
import Rank2.Prime.ExponentVerified
import Rank2.Integral

/-! The common recovery guarantee including the nonzero coefficient itself,
over the original field and with the canonical increasing row/column order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value

theorem determinants {ε : ℝ} (hε : 0 < ε) : Speed (9/4+ε) :=
  speed_of_square (by linarith) (MM.square hε)

theorem complete {ε : ℝ} (hε : 0 < ε) : Complete ε :=
  complete_of_speed hε (Primal.speed hε) (Rank2.edmonds hε) (determinants hε)

end Rank2.Value
