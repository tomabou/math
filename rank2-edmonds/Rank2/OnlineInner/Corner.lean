import Rank2.OnlineInner.Ticket
import Rank2.OnlineInner.Charge
import Rank2.OnlineInner.Visit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Tickets

def localEC (u : Bool) :
    EC (Reads.inspect (.inl u)) 65536 4 := by
  change EC (Boxes.color u) 65536 4
  emit_ec [@EC.allTests]

@[macro_inline] def improveECRaw (d : ℕ) (i : Fin m) :
    EC (Code.cond (Panel.improve (.fst : Code (Both (Panel.Data d m) (Cut.AddrV m)) _)
      .snd i) (.addr i) .snd) 65536 0 := by
  emit_ec [@EC.allTests,localEC]

@[noinline,nospecialize] def improveECEval (d : ℕ) (i : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Both (Panel.Data d m) (Cut.AddrV m)) K) :=
  (improveECRaw d i).run h x

@[noinline,nospecialize] def improveEC (d : ℕ) (i : Fin m) :
    EC (Code.cond (Panel.improve (.fst : Code (Both (Panel.Data d m) (Cut.AddrV m)) _)
      .snd i) (.addr i) .snd) 65536 0 where
  run h x := improveECEval d i h x
  ok := fun h _ _ hx => (improveECRaw d i).ok h hx
  same := fun h z x => (improveECRaw d i).same h z x

def maximalEC (d : ℕ) (o : Fin m) : EC (Panel.maximal d o) permit 16 :=
  OnlineLocal.rangeLoop m
    (P:=fun l => EC (Panel.best d o l) permit 16)
    (fun _ => by rw [Panel.best];emit_ec [@EC.scan,BoxRuns.inspectEC])
    (fun i _ ih => by
      rw [Panel.best]
      exact keepStep (ih ()) (improveEC d i) test_floor)

def rectangleEC (d : ℕ) (o : Fin m) :
    EC (Panel.rectangle d o) permit 32 := by
  emit_ec [@maximalEC,@EC.scan,@fourEC,BoxRuns.inspectEC]

end Tickets

end Rank2.OnlineInner
