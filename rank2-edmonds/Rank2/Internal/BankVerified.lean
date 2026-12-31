import Rank2.Internal.BankTheorem
import Rank2.Forest.Verified

/-! The rank and support solvers with immutable binary trees for
all tables. Board wiring remains fixed by the size parameters. -/
set_option autoImplicit false
namespace Rank2

theorem persistent {ε : ℝ} (hε : 0 < ε) : Bank.Persistent ε :=
  Bank.persistent hε (edmonds (half_pos hε))

end Rank2
