import Rank2.Auto.Emit
import Rank2.Online.Descend
import Rank2.Fast.Resize
import Rank2.OnlineMatrix.Gauss

/-! The recursions are over natural indices. The logical expression
for an unvisited branch is an erased index of its implementation. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast
variable {d k m n : ℕ} {A : Wire}

@[macro_inline] def exponent {p : Code A Scalar} {c a : ℕ}
    (e : EC p c a) (j : ℕ) (hc : a+1 ≤ c) : EC (Fast.pow p j) c 0 :=
  descend (P:=fun i => EC (Fast.pow p i) c 0)
    (fun _ => by rw [Fast.pow];exact EC.lit true (by omega))
    (fun i ih => by rw [Fast.pow];exact e.mul (ih ()) (by omega)) j

def first (k : ℕ) : EC (leaf k) 128 8 := by emit_ec

@[macro_inline] def node {p : MulProc k n} (x : EC p 128 8) :
    EC (layer p) 128 8 := by
  emit_ec [@exponent,x]

@[macro_inline] def flex {q : Inv k} {p : MulProc k m} (hd : 2*k ≤ d)
    (x : EC q 128 0) (y : EC p 128 8) (n : ℕ) : EC (extend hd q p n) 128 48 := by
  emit_ec [@exponent,x,y]

end Rank2.OnlineFast

