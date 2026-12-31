import Rank2.OnlineInner.Supply
import Rank2.OnlinePrime.Loops
import Rank2.Internal.Lead

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal
variable {m d k L c a b : ℕ} {A B : Wire}


abbrev permit := 1048576

def layoutEC (m : ℕ) : EC (Read.layout (A := A) m) permit 8 := by
  emit_ec

def loadEC (m : ℕ) : EC (Dense.load m) permit 16 := by
  unfold Dense.load Code.matrix
  refine (EC.tab (a:=8) (hc:=by apply of_decide_eq_true; rfl) (fun i => (EC.tab (a:=8) (hc:=by apply of_decide_eq_true; rfl) (fun j => ?_)).up
    (by apply of_decide_eq_true; rfl))).up (by apply of_decide_eq_true; rfl)
  cases i <;> cases j <;> emit_ec

def shiftEC (m : ℕ) : EC (Dense.shift m) permit 16 := by
  unfold Dense.shift Code.matrix
  refine (EC.tab (a:=8) (hc:=by apply of_decide_eq_true; rfl) (fun i => (EC.tab (a:=8) (hc:=by apply of_decide_eq_true; rfl) (fun j => ?_)).up
    (by apply of_decide_eq_true; rfl))).up (by apply of_decide_eq_true; rfl)
  cases i <;> emit_ec

@[macro_inline] def fullEC {f : Dense.Product m} {q : Dense.Inverter m}
    (mul : EC f permit 0) (inv : EC q permit 0) :
    EC (Dense.full f q) permit 128 := by
  emit_ec [@shiftEC,mul,inv]

@[macro_inline] def loadedEC {f : Dense.Product m} {q : Dense.Inverter m}
    (mul : EC f permit 0) (inv : EC q permit 0) :
    EC (Dense.loaded f q) permit 192 := by
  emit_ec [loadEC,@fullEC,mul,inv]

@[macro_inline] def rebuildEC {f : Book.Rebuild m k} (mul : EC f permit 0) :
    EC (Book.rebuild f) permit 64 := by
  emit_ec [mul]

def oneRowEC : EC Book.oneRow permit 8 := by
  emit_ec [@EC.totalOrd]

@[macro_inline] def readEC {u : ℕ} {f : Code A (Ledger m k)} {i j : RowAddr A m}
    (e : EC f permit u) (l : EC i permit a) (r : EC j permit b)
    (hu : u+a+b+32 ≤ permit) :
    EC (Book.read f i j) permit 0 := by
  emit_ec [e,l,r,@EC.totalOrd]

@[macro_inline] def appendEC {f : Code A (Ledger m k)} {z : Code A Scalar}
    (e : EC f permit a) (i : Fin k) (r : Fin m) (u : EC z permit b)
    (hu : a+b+128 ≤ permit) :
    EC (Book.append f i r z) permit (a+8) := by
  emit_ec [e,u,@oneRowEC,@EC.totalOrd]


end Rank2.OnlineInner
