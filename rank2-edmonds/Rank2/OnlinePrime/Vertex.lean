import Rank2.OnlinePrime.Queue
import Rank2.Prime.PlateCheck
import Rank2.Forest.Balanced

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

def vertexEC (d : ℕ) (a : Scan.Index m) (u : Fin 4) :
    EC (vertex d a u) budget 16 := by
  refine Fin.cases ?_ (fun x => ?_) u
  · exact (EC.addr a.1).up (by decide)
  refine Fin.cases ?_ (fun x => ?_) x
  · exact (EC.addr a.2.1).up (by decide)
  refine Fin.cases ?_ (fun x => ?_) x
  · change EC (.atIdx (tree d m) a.1) _ _
    emit_ec
  refine Fin.cases ?_ (fun x => Fin.elim0 x) x
  change EC (.atIdx (tree d m) a.2.1) _ _
  emit_ec

def issueEC (d : ℕ) (a : Scan.Index m) :
    EC (testIssue d a) budget 32 := by
  emit_ec [@vertexEC]

def flatTest (d : ℕ) (a : Scan.Index m) :
    EC (Flat.test d a) budget 32 := by
  emit_ec [@vertexEC]

def flatRespond (d : ℕ) (o : Fin m) (a : Scan.Index m) :
    EC (Flat.respond (d:=d) o a) budget 64 := by
  emit_ec [@EC.scan,@vertexEC]

def flatPlay (d : ℕ) (o : Fin m) : EC (Flat.play (d:=d) o) budget 64 := by
  emit_ec [@EC.scan,@flatTest,@flatRespond]

end Rank2.OnlinePrime

