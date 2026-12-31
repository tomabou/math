import Rank2.Prime.ExponentSpeed
import Rank2.Forest.PrimalSpeed
import Rank2.Forest.Verified

/-!
# Rank, inclusion-minimal support, named minor, encoded point and a nonzero monomial

The second call operates on the ground-field input and the three Boolean masks
from the primal certificate. No decoding of a point is needed to extract
the actual exponents. Its addition does not change either exponent of the
cost bound for support recovery.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent

theorem speed {ε : ℝ} (hε : 0 < ε) : Speed ε :=
  combine_speed hε (Primal.speed hε) (Rank2.edmonds hε)

end Rank2.Exponent

