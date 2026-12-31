import Rank2.OnlinePrime.Vertex
import Rank2.OnlinePrime.Pulse

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

variable (s : Tools d m)

def issue4 (need : Bool) (a : Scan.Index m) (i j k : Fin m) :
    EC (address (vertex d a a.2.2.2.2.2)
      (fun l => .seq .fst (action need s.input i j k l)) s.o) budget 64 := by
  emit_ec [@EC.scan,@vertexEC,@actEC]

def issue3 (need : Bool) (a : Scan.Index m) (i j : Fin m) :
    EC (address (vertex d a a.2.2.2.2.1) (fun k =>
    address (vertex d a a.2.2.2.2.2)
      (fun l => .seq .fst (action need s.input i j k l)) s.o) s.o) budget 64 := by
  emit_ec [@EC.scan,@vertexEC,@issue4]

def issue2 (need : Bool) (a : Scan.Index m) (i : Fin m) :
    EC (address (vertex d a a.2.2.2.1) (fun j =>
    address (vertex d a a.2.2.2.2.1) (fun k =>
    address (vertex d a a.2.2.2.2.2)
      (fun l => .seq .fst (action need s.input i j k l)) s.o) s.o) s.o) budget 64 := by
  emit_ec [@EC.scan,@vertexEC,@issue3]

def applyEC (need : Bool) (a : Scan.Index m) :
    EC (applyIssue need s.input a) budget 64 := by
  let t := a.2.2
  change EC (address (vertex d a t.1) (fun i =>
    address (vertex d a t.2.1) (fun j =>
      address (vertex d a t.2.2.1) (fun k =>
        address (vertex d a t.2.2.2) (fun l => .seq .fst (action need s.input i j k l)) s.o)
        s.o) s.o) s.o) _ _
  emit_ec [@EC.scan,@vertexEC,@issue2]

def finalEC (need : Bool) : EC (finalScan need s.input) budget 32 := by
  emit_ec [@EC.scan,@issueEC,@applyEC,@Tools.signal]

end Rank2.OnlinePrime


