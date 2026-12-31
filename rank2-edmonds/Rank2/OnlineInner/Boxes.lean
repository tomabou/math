import Rank2.OnlineInner.Six
import Rank2.Internal.SolveBoard

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Boxes
variable {m d k L c a b : ℕ} {A B : Wire}


namespace BoxRuns
def normEC : EC norm permit 4 := by
  emit_ec [@invEC,@EC.totalOrd]
def alignedEC : EC aligned permit 0 := by emit_ec [@EC.totalOrd]
def properEC : EC proper permit 0 := by emit_ec [@EC.allTests]
def colorEC (u : Bool) : EC (color u) permit 4 := by emit_ec [@EC.allTests]
def sameEC : EC same permit 0 := by emit_ec [@EC.allTests]
def twinsEC : EC twins permit 0 := by emit_ec [sameEC,@EC.allTests]
def orbitEC : EC orbit permit 0 := by emit_ec [twinsEC,@EC.allTests]
def spectrumEC : EC spectrum permit 0 := by emit_ec [@detEC]

def inspectEC : ∀ e : Reads.Kind, EC (Reads.inspect e) permit 8
  | .inl u => (colorEC u).up (by decide)
  | .inr 0 => alignedEC.up (by decide)
  | .inr 1 => properEC.up (by decide)
  | .inr 2 => sameEC.up (by decide)
  | .inr 3 => twinsEC.up (by decide)
  | .inr 4 => orbitEC.up (by decide)
  | .inr 5 => spectrumEC.up (by decide)

@[macro_inline] def pending {F : Code A (Ledger m L)} {l : Code A (Layout m)}
    {i j : SiteAddr A m} {u v : ℕ} (p : EC F permit u) (e : EC l permit a)
    (f : EC i permit b) (g : EC j permit v) (h : u+a+b+v+64 ≤ permit) :
    EC (Radar.pending (Book.read F) l i j) permit 4 := by
  emit_ec [p,e,f,g,@readEC]

@[macro_inline] def leftEC {P : Code A (Board.Buffer d m L)}
    {i j : SiteAddr A m} {u : ℕ} (e : EC P permit u) (f : EC i permit a)
    (g : EC j permit b) (h : 2*u+a+b+128 ≤ permit) :
    EC (Board.left P i j) permit 4 := by
  emit_ec [e,f,g,@pending]

@[macro_inline] def rightEC {P : Code A (Board.Buffer d m L)}
    {i j : SiteAddr A m} {u : ℕ} (e : EC P permit u) (f : EC i permit a)
    (g : EC j permit b) (h : 2*u+a+b+128 ≤ permit) :
    EC (Board.right P i j) permit 4 := by
  emit_ec [e,f,g,@pending]

@[macro_inline] def readerEC {P : Code A (Board.Buffer d m L)}
    {i j : SiteAddr A m} {u : ℕ} (e : EC P permit u) (f : EC i permit a)
    (g : EC j permit b) (h : 3*u+a+b+256 ≤ permit) :
    EC (Board.reader P i j) permit 32 := by
  emit_ec [e,f,g,@leftEC,normEC]

end BoxRuns

end Rank2.OnlineInner
