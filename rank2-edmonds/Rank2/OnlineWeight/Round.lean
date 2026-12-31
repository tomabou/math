import Rank2.OnlineWeight.Triple
import Rank2.OnlinePrime.GuardScan
import Rank2.Prime.WeightRound

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


variable (b : UniformMM.Config) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (o : Fin m) (r : Rule)
include hk

def stageEC : EC (Weight.stage o (OnlineBool.library b k d m) r) factor 512 :=
  sweepEC r (by emit_ec) (fun _ => by emit_ec) (fun _ => by emit_ec)
    (fun _ => by emit_ec) (fun _ => scanEC d r b hk o) (by decide)

def roundEC : EC (Weight.round o (OnlineBool.library b k d m) r) factor 1024 := by
  emit_ec [@EC.scanGuarded,@stageEC]

end Rank2.OnlineWeight

