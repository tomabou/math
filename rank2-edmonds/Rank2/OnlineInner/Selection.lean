import Rank2.OnlineInner.Boxes
import Rank2.Internal.AtCenter

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.RootCell Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Origin

def centre (i j : Fin 2) : EC (rootF i j) permit 0 := by emit_ec [@EC.totalOrd]
def cell : EC build permit 0 := by emit_ec [centre]
def populateEC (d m : ℕ) : EC (populate d m) permit 128 := by emit_ec [BoxRuns.normEC]
def assembleEC (d m : ℕ) : EC (Board.assemble d m) permit 192 := by
  emit_ec [populateEC,cell]
def incidentEC (d : ℕ) (k : Fin m) :
    EC (Cut.wholeF d k) permit 0 := by emit_ec [@EC.allTests]

end Origin

end Rank2.OnlineInner
