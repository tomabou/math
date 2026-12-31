import Rank2.OnlineInner.Six
import Rank2.Internal.Launch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge.Scene Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def threeEC {p q z : Code A B} {u : ℕ}
    (r : EC p permit a) (s : EC q permit b) (t : EC z permit u)
    (i : Fin 3) : EC (![p,q,z] i) permit (a+b+u) := by
  refine Fin.cases (r.up (by omega)) (fun x => ?_) i
  refine Fin.cases (s.up (by omega)) (fun y => ?_) x
  exact Fin.cases (t.up (by omega)) (fun x => Fin.elim0 x) y

@[macro_inline] def replaceEC {p : Code A (Point 3)} {q : Code A Scalar}
    (r : EC p permit a) (s : EC q permit b) (h : a+b+4 ≤ permit) :
    EC (replaceF p q) permit 2 :=
  EC.tab (threeEC s (r.read (EC.addr 1 (by decide)) (by omega))
    (r.read (EC.addr 2 (by decide)) (by omega))) (by change b+0+0+1+1 ≤ permit;omega)

@[macro_inline] def reduceEC {p : Code A (Point 3)} {q : Code A Scalar}
    (r : EC p permit a) (s : EC q permit b) (h : a+b+4 ≤ permit) :
    EC (reduceF p q) permit 2 :=
  EC.tab (threeEC ((r.read (EC.addr 0 (by decide)) (by omega)).sub s (by omega))
    (r.read (EC.addr 1 (by decide)) (by omega))
    (r.read (EC.addr 2 (by decide)) (by omega))) (by decide)

def rotatingEC : EC rotating permit 2 := by
  unfold rotating rotateF
  exact EC.tab (threeEC (EC.fst.read (EC.addr 1)) (EC.fst.read (EC.addr 2))
    ((EC.fst.read (EC.addr 0)).sub EC.snd))

def verifyRaise (i j : Ax 3) :
    EC (Sheet.raised (Sheet.view .fst) 0 (.seq (.seq .snd .snd) .fst) i j :
      Code Verify Scalar) permit 0 := by
  emit_ec [@EC.totalOrd,@invEC]

def verifyEC : EC verify permit 16 := by
  emit_ec [verifyRaise,@replaceEC,@reduceEC,@detEC,@invEC,@EC.totalOrd,@EC.allTests]

def passesEC : EC passes permit 8 := by
  emit_ec [@EC.totalOrd,@EC.allTests]

end Rank2.OnlineInner
