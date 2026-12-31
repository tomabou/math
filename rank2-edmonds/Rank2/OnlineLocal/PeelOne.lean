import Rank2.OnlineLocal.Relay
import Rank2.Internal.PeelRoute
import Rank2.Auto.Emit

/-! One step of the orientation and cycle procedures. The sizes
and index arguments are ordinary runtime values. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.PeelRun
open Online Peel Peel.Machine
variable {n : ℕ}

@[macro_inline] private def increment {A : Wire} {p q : Code A Index} {a b : ℕ}
    (ep : EC p 512 a) (eq : EC q 512 b) (h : a+b+1 ≤ 512) :
    EC ((if true then @Code.plus A else @Code.minus A) p q) 512 0 :=
  EC.plus ep eq h

@[macro_inline] private def decrement {A : Wire} {p q : Code A Index} {a b : ℕ}
    (ep : EC p 512 a) (eq : EC q 512 b) (h : a+b+1 ≤ 512) :
    EC ((if false then @Code.plus A else @Code.minus A) p q) 512 0 :=
  EC.minus ep eq h

def update (n : ℕ) (i : Fin n) :
    EC (changeRow true (.fst : Code (Both (Network n) (Score n)) _) (.addr i) .snd) 512 0 := by
  emit_ec [@increment]

def moveAt (i : Fin n) : EC (move i) 512 8 := by emit_ec

def done (n : ℕ) : EC (finish n) 512 8 := by emit_ec

set_option maxHeartbeats 1500000 in
def advanceAt (i : Fin n) : EC (advance i) 512 0 := by emit_ec [@decrement]

end Rank2.OnlineLocal.PeelRun

