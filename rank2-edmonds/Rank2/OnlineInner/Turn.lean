import Rank2.OnlineInner.View
import Rank2.OnlineInner.Chart

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge Internal.Bridge.Storage
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def chooseEC {q : Avoid d m} (e : EC q permit 512) (r : Fin m) :
    EC (choose (k:=k) q r) permit 576 := by
  emit_ec [e,@payloadEC,programEC]

def inspectEC (r : Fin m) : EC (inspect (d:=d) (k:=k) r) permit 8 := by
  emit_ec [@edgeEC,missedEC,@EC.scan]

def pushEC (i : Fin k) (r : Fin m) : EC (push (d:=d) i r) permit 128 := by
  emit_ec [@appendEC]

@[macro_inline] def refreshEC {F : Book.Rebuild m k} (e : EC F permit 0) :
    EC (refresh (d:=d) F) permit 256 := by
  emit_ec [e,@rebuildEC]

@[macro_inline] def reportEC {F : Book.Rebuild m k} (e : EC F permit 0) (r : Fin m) :
    EC (report (d:=d) F r) permit 128 := by
  emit_ec [e]


end Rank2.OnlineInner
