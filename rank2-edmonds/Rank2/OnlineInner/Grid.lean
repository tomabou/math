import Rank2.OnlineInner.Probe
import Rank2.OnlineInner.Degree
import Rank2.OnlineFast.Separate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Pulse
open Internal.Star.Radar

def baseEC (i : Option Bool) : EC (Radar.base i) permit 8 := by
  unfold Radar.base
  rw [Degree.radar_eq]
  exact (rawEP i).vector 19 (by decide)

def probeEC (i : Flash.Mark) : EC (Radar.probe i) permit 8 := by
  unfold Radar.probe
  rw [Degree.radar_eq]
  exact (markEP i).vector 19 (by decide)

def avoidEC (S : Supply) (d m : ℕ) :
    EC (S.kit d m L).avoid permit 512 := by
  change EC (OnlineFast.avoidRows S.clear d (Radar.size m) Radar.degree) permit 512
  rw [Degree.radar_eq]
  exact OnlineFast.avoidRun S.min d (Radar.size m) 18 (by decide)

def guideEC : EC guide permit 16 := by emit_ec [@EC.totalOrd]

end Pulse

end Rank2.OnlineInner
