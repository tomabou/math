import Rank2.OnlineInner.Boxes
import Rank2.OnlinePrime.Line

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def sevenEC {p q r s t v w : Code A B} {u x y z h : ℕ}
    (e : EC p permit a) (f : EC q permit b) (g : EC r permit u)
    (l : EC s permit x) (j : EC t permit y) (k : EC v permit z) (o : EC w permit h)
    (i : Fin 7) : EC (![p,q,r,s,t,v,w] i) permit (a+b+u+x+y+z+h) := by
  refine Fin.cases (e.up (by omega)) (fun x => ?_) i
  refine Fin.cases (f.up (by omega)) (fun y => ?_) x
  refine Fin.cases (g.up (by omega)) (fun z => ?_) y
  refine Fin.cases (l.up (by omega)) (fun u => ?_) z
  refine Fin.cases (j.up (by omega)) (fun y => ?_) u
  refine Fin.cases (k.up (by omega)) (fun z => ?_) y
  exact Fin.cases (o.up (by omega)) (fun x => Fin.elim0 x) z

namespace Tickets

def findEC (S : Supply) (o : Fin m) :
    EC (BoolMM.find o (OnlineBool.multiply S.bit m)) permit 128 := by
  emit_ec [@OnlinePrime.duplicate,@OnlineBool.productEC]

def askEC (S : Supply) (d : ℕ) (o : Fin m) :
    EC ((OnlineBool.library S.bit S.radix d m).probe o) permit 4096 :=
  OnlineBool.probeEC S.bit S.valid d o (by decide)

def doneEC (o : Fin m) : EC (Panel.done (D:=A) o) permit 8 := by
  emit_ec [@sevenEC]

def stopEC (i j : Fin m) : EC (Panel.abort (D:=A) i j) permit 8 := by
  emit_ec [@sevenEC]

def badEC (d : ℕ) (i j : Fin m) :
    EC (Panel.bad (.arg : Code (Panel.Data d m) _) i j) permit 0 := by
  emit_ec [BoxRuns.inspectEC]

@[macro_inline] def tintEC {p : Code A (Panel.Data d m)} (e : EC p permit a)
    (u : Bool) (o : Fin m) (h : a+32 ≤ permit) :
    EC (Panel.seekTint p u o) permit 32 := by
  emit_ec [e,@EC.scan,BoxRuns.inspectEC]

end Tickets

end Rank2.OnlineInner
