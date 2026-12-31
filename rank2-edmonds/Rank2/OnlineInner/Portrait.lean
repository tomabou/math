import Rank2.OnlineInner.Scenes
import Rank2.OnlineInner.Chart
import Rank2.OnlineInner.Verify

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


def raisedRateEC (i j : Ax 3) :
    EC (Sheet.raised (Sheet.view (.seq .snd .snd)) 0 (.seq .snd .fst) i j :
      Code RateIn Scalar) permit 0 := by
  emit_ec [@EC.totalOrd,@invEC]

def rateEC : EC Rate.compute permit 32 := by
  emit_ec [raisedRateEC,@detEC,@EC.totalOrd,@EC.allTests]

open Internal.Bridge.Scene

def raisedTintEC (i j : Ax 3) :
    EC (Sheet.raised (Sheet.view (.seq .snd .snd)) 0 (.seq .snd .fst) i j :
      Code Tone Scalar) permit 0 := by
  emit_ec [@EC.totalOrd,@invEC]

def tintEC : EC tint permit 16 := by
  unfold tint Code.matrix
  refine (EC.tab (a:=8) (fun i => (EC.tab (a:=8) (fun j => ?_)).up
    (by decide))).up (by decide)
  cases i <;> cases j <;> emit_ec [raisedTintEC]

def measureEC (d m : ℕ) : EC (measure (d:=d) m) permit 4 := by
  emit_ec [@sitesEC,@denseChartEC,rateEC]

def portraitEC (d m : ℕ) : EC (portrait (d:=d) m) permit 64 := by
  emit_ec [measureEC,tintEC,@sceneEC,@sitesEC,walkEC,@EC.allTests]

def launchEC (hd : trials m ≤ d) : EC (launch hd) permit 256 := by
  emit_ec [portraitEC,searchSix]

def sweepEC (d m : ℕ) : EC (sweep (d:=d) m) permit 128 := by
  emit_ec [rotatingEC,raisedEC,@siteCodeEC,@sitesEC,@denseChartEC]

end Rank2.OnlineInner
