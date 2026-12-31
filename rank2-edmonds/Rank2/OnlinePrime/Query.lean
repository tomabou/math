import Rank2.OnlinePrime.Walk
import Rank2.OnlinePrime.Slots
import Rank2.OnlinePrime.Dispatch
import Rank2.Prime.VoltQuery
import Rank2.Prime.VoltAround

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan _root_.Rank2.Prime.Scan.Voltage
variable {d m : ℕ} {A B : Wire}

def adaptedEC (d m n : ℕ) : EC (adapted d m n) budget 32 := by
  emit_ec [@EC.allTests]

variable (s : Tools d m)

def queryEC (n : ℕ) : EC (query s.input n) budget 8448 := by
  emit_ec [adaptedEC,@Tools.rule]

def checkQuery (n : ℕ) : EC (Voltage.check s.input n) budget 8704 := by
  emit_ec [@dispatchEC,@queryEC,@Tools.signal]

def aroundEC (d : ℕ) (o u : Fin m) : EC (around (d:=d) o u) budget 64 := by
  emit_ec [@EC.scanGuarded,@postEC]

def neighborEC (u : Fin m) : EC (around (d:=d) s.input.o u) budget 64 :=
  aroundEC d s.o u

end Rank2.OnlinePrime

