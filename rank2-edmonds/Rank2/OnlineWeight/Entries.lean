import Rank2.OnlineWeight.Gate
import Rank2.Prime.WeightSlate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


abbrev factor := 65536
variable (d : ℕ) (r : Rule) (q : Gate) (i j : Fin m)

def lhsEC : EC (q.lhsF d i j) factor 256 := by cases q <;> emit_ec

def midEC : EC (q.midF d i j) factor 256 := by cases q <;> emit_ec

def rhsEC : EC (q.rhsF d i j) factor 256 := by cases q <;> emit_ec

def diffEC {x y : Code A Scalar} {a b : ℕ} (p : EC x factor a) (p' : EC y factor b)
    (h : a+b+1 ≤ factor) :
    EC (Expr.diffF r x y) factor 0 := by
  cases r
  · exact p.divide p' h
  · exact p.sub p' h
  · exact p.sub p' h

def stepEC : EC (A:=A) (Expr.stepF r) factor 32 := by cases r <;> emit_ec

def normEC {i j : Cut.SelectV (Slate d m) m}
    (a : EC i factor 4) (b : EC j factor 4) :
    EC (Expr.normX (cells d m) r (pivot d m) i j) factor 2048 := by
  cases r <;> emit_ec [a,b]

def normPair : EC (Expr.normX (cells d m) r (pivot d m) (.addr i) (.addr j)) factor 2048 :=
  normEC d r (by emit_ec) (by emit_ec)

def normPivot : EC (Expr.normX (cells d m) r (pivot d m) (pivot d m) (.addr j)) factor 2048 :=
  normEC d r (by emit_ec) (by emit_ec)

end Rank2.OnlineWeight

