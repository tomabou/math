import Rank2.OnlineLoop.Pass
import Rank2.OnlineLoop.Verified
import Rank2.OnlineStart.Verified
import Rank2.OnlinePost.Verified

/-! The initial builder, live transitions and rank-update branch.
Only the structural reorganization after a move is still a parameter. -/
set_option autoImplicit false
namespace Rank2.OnlineLoop

@[noinline,nospecialize] def allPasses (s : Settles) (c t : ℕ) :
    Gives c t (factor c t) :=
  gives s OnlinePost.updates

theorem passedAll (s : Settles) : Given :=
  fun c t => ⟨factor c t,⟨allPasses s c t⟩⟩

@[noinline,nospecialize] def build (s : Settles) (c t : ℕ) :
    OnlinePhase.Provider c t (scale (factor c t)) :=
  provider OnlineStart.enter (allPasses s c t)

theorem assembled (s : Settles) : OnlinePhase.Provided :=
  fun c t => ⟨scale (factor c t),⟨build s c t⟩⟩

end Rank2.OnlineLoop
