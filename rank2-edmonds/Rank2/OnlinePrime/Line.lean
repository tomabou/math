import Rank2.OnlinePrime.Dispatch
import Rank2.Prime.PairScan

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

def duplicate (o : Fin m) : EC (BoolMM.choose o) budget 32 := by
  emit_ec [@EC.scan]

def edgeEC (i j : Fin m) : EC (edgeF (d:=d) i j) budget 16 := by emit_ec
def farEC (i j : Fin m) : EC (farF (d:=d) i j) budget 16 := by emit_ec
def singleEC (i j : Fin m) : EC (singleF (d:=d) i j) budget 32 := by
  emit_ec [@farEC]
def pieceEC (c : Bool) (i j : Fin m) : EC (pieceF (d:=d) c i j) budget 32 := by
  emit_ec

variable (s : Tools d m)

def searchEC : EC (BoolMM.find s.input.o s.input.lib.multiply) budget 4160 := by
  change EC (BoolMM.find s.o s.input.lib.multiply) _ _
  emit_ec [@Tools.mul,@duplicate]

def askEC : EC (s.input.lib.probe s.input.o) budget 4096 :=
  s.probe s.o

def angleEC : EC (probeAngles s.input) budget 4352 := by
  unfold probeAngles Star.Scout.seek
  refine (EC.seq (a:=32) ?_ (searchEC s)).up (a := 32+4160+1) (by decide)
  emit_ec [@edgeEC,@singleEC]

def lineEC (b : Bool) : EC (probeLine s.input b) budget 4352 := by
  unfold probeLine Star.Scout.probe
  refine (EC.seq (a:=48) ?_ (askEC s)).up (a := 48+4096+1) (by decide)
  emit_ec [@edgeEC,@farEC,@pieceEC]

def checkEC (b : Bool) : EC (lineCheck s.input b) budget 4608 := by
  emit_ec [@lineEC,@dispatchEC,@EC.scan,@Tools.signal]

def shapeEC : EC (shape s.input) budget 4864 := by
  emit_ec [@angleEC,@checkEC,@dispatchEC,@EC.scan,@Tools.signal]

def straightEC : EC (straight s.input) budget 4864 := by
  emit_ec [@checkEC]

def enrichEC : EC (enrich s.input) budget 5000 := by
  emit_ec [@straightEC,@Tools.rule,@dispatchEC,@EC.scan,@Tools.signal]

def pairsEC : EC (pairs s.input) budget 32 := by
  emit_ec [@dispatchEC,@EC.scan,@Tools.signal]

def intactEC : EC (intact s.input) budget 64 := by
  emit_ec [@pairsEC,@enrichEC]

end Rank2.OnlinePrime


