import Rank2.OnlineCache.Ledger

/-! The two uses of the current terminal cache share the same
computed map of the carried basis rows. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Forest.Epoch.Link

variable {s : Lane m p} {e : Departure s} {q u : Forest.Thin.Choice (Fin p)}

@[macro_inline] def topLookup (v : Source s.r)
    (q : Forest.Thin.Choice (Fin p)) {w : Code A (Top e q)}
    (y : EC w c b) (hc : b+3 ≤ c) (i : Line m) (k : First e q) :
    EC (Cup.lookup (entry e q) (.seq w .snd) i k) c 0 := by
  exact lookup (Sum.elim v.point q.2) (by intro a;rw [v.valid];rfl) (y.seq EC.snd) (by omega) i k

@[macro_inline] def endLookup (v : Source s.r)
    (q u : Forest.Thin.Choice (Fin p)) {w : Code A (Supply e q u)}
    (y : EC w c b) (hc : b+3 ≤ c) (i : Line m) (k : Second e q u) :
    EC (Cup.lookup (finalMap e q u) (.seq w .snd) i k) c 0 := by
  exact lookup (Sum.elim (Sum.elim v.point q.2) u.2)
    (by intro a;rw [v.valid];rfl) (y.seq EC.snd) (by omega) i k

end Rank2.OnlineCache
