import Rank2.OnlineInner.Capture
import Rank2.OnlineInner.Focus

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Rotation
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Packets

def readyEC (S : Cluster) (hm : 5 ≤ m) (hd : 6 ≤ d) :
    EC (proceed hd (S.lib d m) (focus S d hm)) tariff 256 := by
  emit_ec [@recoverEC,editsEC,threeEC,takeEC,@focusEC]

def examineEC (S : Cluster) (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) :
    EC (Sack.examine hd o (S.lib d m) (focus S d hm)) tariff 1024 := by
  emit_ec [verifyEC,surveyEC,@locateEC,@readyEC]

def rootsEC (S : Cluster) (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) :
    EC (atRoots hm hd o (S.lib d m) (focus S d hm)) tariff 0 := by
  emit_ec [@ordinaryEC,@callEC,@classifyEC,@examineEC]

def newEC (d m : ℕ) : EC (newInput d m) permit 512 := by
  emit_ec [@Rotation.refreshEC]

def freshEC (S : Cluster) (hm : 5 ≤ m) (hd : 6 ≤ d) (o : Fin m) :
    EC (fresh hm hd o (S.lib d m) (focus S d hm)) tariff 0 := by
  have z : EC (newInput d m) tariff 512 := (newEC d m).mono (by decide) le_rfl
  emit_ec [z,@rootsEC]

def evaluateEC (S : Supply) (d m : ℕ) :
    EC (evaluate (S.kit d m (Bridge.frames m))) permit 512 := by
  change EC (Sack.evaluate (S.kit d m 0)) _ _
  unfold Sack.evaluate Supply.kit
  dsimp only
  emit_ec [@loadedEC,@Ordinal.mul,@Ordinal.gauss]

end Packets

end Rank2.OnlineInner
