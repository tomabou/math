import Rank2.OnlinePrime.Move
import Rank2.OnlinePrime.Query
import Rank2.Prime.Marked

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

variable (s : Tools d m)

def pulse (i j k : Fin m) : EC (dispatchPulse s.input i j k) budget 128 := by
  change EC (address (.atIdx (non d m) k)
    (fun r => viaInput (triangle s.input i j k r)) s.o) _ _
  emit_ec [@EC.scan,@triangleEC]

def actEC (b : Bool) (i j k r : Fin m) :
    EC (action b s.input i j k r) budget 32 := by
  emit_ec [@pulse,@localEC,@stopEC]

def broken (i j k : Fin m) : EC (Voltage.brokenF (d:=d) i j k) budget 32 := by
  emit_ec

def response (i : Fin m) : EC (Voltage.respond s.input i) budget 32 := by
  emit_ec [@EC.scan,@broken,@pulse,@Tools.signal]

def affectedEC (i : Fin m) : EC (Voltage.affected s.input i) budget 128 := by
  change EC (address (.atIdx (Voltage.ord d m) i)
    (fun u => .seq .fst (.seq .fst (Prime.chain (Voltage.around s.o u)
      (Voltage.respond s.input u)))) s.o) _ _
  emit_ec [@EC.scan,@aroundEC,@response]

def blockEC (i : Fin m) : EC (Voltage.block s.input i) budget 9000 := by
  emit_ec [@checkQuery,@affectedEC]

def witnessLoop : EC (Voltage.inspect (Voltage.block s.input) (Voltage.check s.input m))
    budget 8704 :=
  inspectEC (blockEC s) (fun _ => checkQuery s m) (by decide)

def decisionLoop : EC (Voltage.inspect (d:=d) (fun _ => stop s.input.o) (pass s.input.o))
    budget 16 :=
  inspectEC (fun _ => stopEC s) (fun _ => s.signal) (by decide)

def witnessEC : EC (Voltage.witness s.input) budget 9000 :=
  ((walkEC d m).keep (witnessLoop s)).up (by decide)

def testEC : EC (Voltage.testOnly s.input) budget 80 :=
  ((walkEC d m).keep (decisionLoop s)).up (by decide)

def replyEC (i j k : Fin m) : EC (slopeReply s.input i j k) budget 48 := by
  emit_ec [@broken,@pulse]

def slopeEC : EC (slopeWitness s.input) budget 32 := by
  change EC (Frag.seek (fun a : Fin m × Fin m => tiltF a.1 a.2)
    (fun a => address (.atIdx (nbr d m) a.1) (slopeReply s.input a.1 a.2) s.o)
    (pass s.o)) _ _
  emit_ec [@EC.scan,@replyEC]

end Rank2.OnlinePrime


