import Rank2.OnlinePrime.Line
import Rank2.OnlinePrime.GuardScan
import Rank2.Prime.HalfScan

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

variable (s : Tools d m)

def displacement : EC (Numeric.Flash.run s.input.choose) budget 1280 := by
  emit_ec [@Tools.pick,packEC,shiftEC]

def forkEC (k i j : Fin m) : EC (testFork (d:=d) k i j) budget 32 := by
  emit_ec [@edgeEC,@farEC]

def exploreEC (i j k l a b : Fin m) :
    EC (explore s.input i j k l a b) budget 1536 := by
  emit_ec [@displacement,@intactEC]

def diffEC (k i j : Fin m) : EC (differences s.input k i j) budget 1536 := by
  emit_ec [@displacement,@intactEC]

def inspectFork (i j k l : Fin m) : EC (inspect s.input i j k l) budget 32 := by
  emit_ec [@EC.scan,@exploreEC,@forkEC,@Tools.signal]

def alternateEC (i j k l : Fin m) : EC (alternate s.input i j k l) budget 8 := by
  emit_ec [@inspectFork]

def closedEC (i j k : Fin m) : EC (closed s.input i j k) budget 32 := by
  emit_ec [@EC.scan,@alternateEC,@stopEC,@edgeEC,@farEC]

def triangleEC (i j k r : Fin m) : EC (triangle s.input i j k r) budget 48 := by
  emit_ec [@EC.scan,@forkEC,@exploreEC,@closedEC]

def refsEC : EC (refs (d:=d) s.input.o) budget 32 := by
  change EC (refs (d:=d) s.o) _ _
  emit_ec [@EC.scanGuarded,@edgeEC,@farEC]

def spreadEC : EC (spread s.input) budget 32 := by
  unfold spread
  change EC (Frag.seek (fun t : Fin m × Fin m => breaksF t.1 t.2)
    (fun t => address (.atIdx (non d m) t.1) (fun j => viaInput (differences s.input t.1 t.2 j)) s.o)
    (pass s.o)) _ _
  emit_ec [@EC.scan,@diffEC]

def spreadOnlyEC : EC (spreadOnly s.input) budget 80 := by
  emit_ec [@refsEC,@spreadEC]

def challengeEC (i j k r : Fin m) : EC (challenge s.input i j k r) budget 64 := by
  emit_ec [@pairsEC,@shapeEC,@enrichEC,@spreadOnlyEC,@triangleEC]

def exposeEC (i j k r : Fin m) : EC (expose s.input i j k r) budget 1536 := by
  emit_ec [@displacement,@challengeEC]

def chooseExposure (i j k : Fin m) :
    EC (address (.atIdx (non d m) k)
      (fun r => viaInput (expose s.input i j k r)) s.input.o) budget 1600 := by
  change EC (address (.atIdx (non d m) k)
      (fun r => viaInput (expose s.input i j k r)) s.o) _ _
  emit_ec [@EC.scan,@exposeEC]

def localEC (i j k : Fin m) : EC (localOrMove s.input i j k) budget 16 := by
  emit_ec [@chooseExposure]

end Rank2.OnlinePrime

