import Rank2.OnlineWeight.Entries
import Rank2.Prime.WeightScan

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


variable (d : ℕ) (r : Rule) (q : Gate) (i j : Fin m)

def sourceEC : EC (q.sourceF d r i j) factor 4096 := by
  cases q <;> emit_ec [@normPair]

def targetEC : EC (q.targetF d r i j) factor 4096 := by
  cases q <;> emit_ec [@diffEC,@stepEC,@normPair,@normPivot]

def returnEC (m : ℕ) : EC (returnAt m q) factor 128 := by
  cases q <;> emit_ec

def selectEC (o : Fin m) : EC (choose o r) factor 64 := by
  emit_ec [@EC.scan,@returnEC]

variable (b : UniformMM.Config) {k : ℕ} (hk : 2 ≤ k) (o : Fin m)
include hk

def packEC : EC
    (Code.pair (Star.Scout.three (q.lhsF (m:=m) d) (q.midF d) (q.rhsF d))
      (.pair (Weight.grid d m) (Star.Scout.labels (q.sourceF d r) (q.targetF d r)))) factor 256 := by
  emit_ec [@lhsEC,@midEC,@rhsEC,@sourceEC,@targetEC]

def checkEC : EC (Gate.check o (OnlineBool.library b k d m) r q) factor 4608 := by
  exact ((packEC (m:=m) d r q).seq (libraryEC b hk d o)).up (by decide)

def scanEC : EC (Weight.scan o (OnlineBool.library b k d m) r) factor 512 := by
  emit_ec [@checkEC,@selectEC]

end Rank2.OnlineWeight

