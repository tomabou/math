import Rank2.OnlinePrime.Issue
import Rank2.OnlinePrime.Compare
import Rank2.Prime.Speed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

variable (s : Tools d m)

def activeEC (need : Bool) : EC (Scan.active need s.input) budget 5100 := by
  emit_ec [@shapeEC,@straightEC,@compareEC,@finalEC]

def balancedEC (need : Bool) : EC (balanced need s.input) budget 256 := by
  change EC (.keep (refs (d:=d) s.o)
    (.keep (Scan.order d s.o) (Flat.play s.o))) _ _
  emit_ec [@refsEC,@orderedEC,@flatPlay]

def initEC (d m : ℕ) : EC (Outer.init d m) budget 32 := by emit_ec

def transformEC (d m : ℕ) : EC (Outer.transform d m) budget 48 := by emit_ec

noncomputable def decision (need : Bool) (e : Supply d m) : Cut.PrimeSolver d m :=
  Outer.enter need e (Scan.active need e)

def canonicalEC (need : Bool) :
    EC (Outer.canonical s.input (Scan.active need s.input)) budget 5500 := by
  change EC (.keep (refs (d:=d) s.o) (.seq (Outer.transform d m)
    (.keep (Scan.order d s.o) (Scan.active need s.input)))) _ _
  emit_ec [@refsEC,@orderedEC,@activeEC,transformEC]

def splitEC (need : Bool) :
    EC (Outer.split need s.input (Scan.active need s.input)) budget 320 := by
  emit_ec [@EC.scan,@balancedEC,@canonicalEC]

def enterEC (need : Bool) : EC (decision need s.input) budget 512 :=
  ((initEC d m).seq (splitEC s need)).up (by decide)

end Rank2.OnlinePrime

