import Rank2.Auto.Emit
import Rank2.Forest.BfsCost
import Rank2.Online.Descend

/-! The fixed local transitions of the sparse graph search,
including all branches and table accesses. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}

def initialBoard (m d : ℕ) :
    EC (Device.initialBoard (d:=d) m) 1024 32 := by emit_ec

def blank (m d : ℕ) [NeZero d] :
    EC (Device.blank m d) 1024 32 := by emit_ec

def install (m : ℕ) (i : Fin d) :
    EC (Device.install (m:=m) i) 1024 32 := by emit_ec

def pop (m : ℕ) :
    EC (Device.pop m) 1024 64 := by emit_ec

def startRoot (m : ℕ) [NeZero m] :
    EC (Device.startRoot m) 1024 64 := by emit_ec

def cross (m : ℕ) [NeZero m] :
    EC (Device.cross m) 1024 64 := by emit_ec

def tick (m d : ℕ) [NeZero m] :
    EC (Device.tick m d) 1024 64 := by emit_ec [pop,startRoot,cross]

end Rank2.UniformForest.Scan
