import Rank2.OnlineLoop.Post
import Rank2.UniformForest.Settlement

/-! Online phase simulation with all transition, update and settlement routines supplied. -/
set_option autoImplicit false
namespace Rank2.OnlineLoop

@[noinline,nospecialize] def passes (c t : ℕ) : Gives c t (factor c t) :=
  allPasses UniformForest.Interior.settlement c t

theorem complete : Given := passedAll UniformForest.Interior.settlement

theorem available : OnlinePhase.Provided := assembled UniformForest.Interior.settlement

end Rank2.OnlineLoop
