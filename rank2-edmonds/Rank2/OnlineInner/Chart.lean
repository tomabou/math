import Rank2.OnlineInner.Dense
import Rank2.Auto.Polynomial

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.ChartPoly
variable {m d k L c a b : ℕ} {A B : Wire}


def divisorEP (i j : Fin 2) : EP (divisor i j) := by emit_ep
def detEP : EP detF := by emit_ep [divisorEP]
def numEP (i j : Ax 3) : EP (numerator i j) := by
  emit_ep [divisorEP,detEP]
def edgeEP (i j : Fin 3) : EP (edgeF i j) := by
  emit_ep [numEP]

def markEP (i : Mark) : EP (mark i) := by
  rcases i with _|_|k|b
  · exact detEP
  · exact numEP none none
  · exact numEP _ _
  · cases b <;> exact edgeEP _ _

def programEC (i : Mark) : EC (program i) permit 8 :=
  (markEP i).vector 7 (by decide)

def raisedEC (i j : Ax 3) :
    EC (Frag.Sheet.raised (Frag.Sheet.view .snd) 0 .fst i j :
      Code Payload Scalar) permit 4 := by
  emit_ec [@EC.totalOrd]

def missedEC : EC Bridge.View.missed permit 8 := by
  emit_ec [@raisedEC,@EC.totalOrd]

end Rank2.OnlineInner
