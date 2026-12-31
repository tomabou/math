import Rank2.OnlineInner.Sample
import Rank2.Internal.Partition
import Rank2.Internal.Dispatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


def normalEC (i j : Fin m) (r t : Fin 2) :
    EC ((Tableau.extract (.arg : Code (Instance m) _)).normalF i j r t) permit 0 := by
  emit_ec [@EC.totalOrd]

def directionEC (i j r t : Fin m) :
    EC (Gate.direction (Tableau.extract (.arg : Code (Instance m) _)) i j r t) permit 0 := by
  emit_ec [@normalEC,@EC.allTests]

def probeEC : EC Gate.probe permit 0 := by emit_ec [@directionEC]

def accessTest (d m : ℕ) : EC (Gate.cross d m) permit 64 := by
  emit_ec [@dataEC,@fourEC,probeEC]

def edgesEC (d m : ℕ) : EC (Gate.matrix d m) permit 8 := by
  emit_ec [@dataEC,@twoEC,@normalEC]

def lowEC (d : ℕ) (hk : k ≤ m) : EC (smallInput d hk) permit 64 := by
  emit_ec [@dataEC]

def scatterBack (d : ℕ) (hk : k ≤ m) :
    EC (Read.scatter (returned d hk) (.seq .snd .snd)) permit 8 := by
  emit_ec [@scatterEC]

end Rank2.OnlineInner
