import Rank2.Compiled
import Rank2.OnFactors
import Rank2.Complete.Small
import Rank2.Device.Example
import Rank2.Internal.ReadBound
import Rank2.Device.Indices.All
import Rank2.OnlineBatch.SpaceFee
import Rank2.OnlineStrips.Receipt
import Rank2.OnlineDelay.Headers
import Rank2.OnlineCache.TerminalRead
import Rank2.UniformForest.Realized
import Rank2.UniformForest.Transit
import Rank2.Result
import Rank2.Internal.BankVerified
import Rank2.UniformExtension.EndToEnd
import Rank2.UniformExtension.Direct
import Rank2.Normal.Main
import Rank2.Prime.ParityLinear
import Rank2.Forest.GridComplete
import Rank2.Forest.QuickResult
import Rank2.Internal.TwoExample

/-!
# Deterministic rank-two Edmonds algorithms

The main theorem is `Rank2.compiled`, with the explicit corollaries
`Rank2.compiled_strict` and `Rank2.compiled_width`. Import
`Rank2.Compiled` directly for the main proof alone. This umbrella
module also includes input-access lower bounds, examples, and results
on the alternative size-specific programs.
-/
set_option autoImplicit false
namespace Rank2

theorem elimination {ε : ℝ} (hε : 0 < ε) : Elim.SpeedElim (9/4+ε) :=
  Elim.speed_of_square (by linarith) (MM.square hε)

theorem preprocessing {ε : ℝ} (hε : 0 < ε) : Pencil.PreSpeed (9/4+ε) :=
  Pencil.pre_speed (by linarith) (MM.square hε)

/-- Unconditional deterministic algorithm on every input. The second
summand in the time bound for this theorem is exponential in m. -/
theorem grid_complete {ε : ℝ} (hε : 0 < ε) : Grid.GridBound (9/4+ε) :=
  Grid.solver_of_square (by linarith) (MM.square hε)

end Rank2

