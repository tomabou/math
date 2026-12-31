import Rank2.OnlineInner.Ride
import Rank2.OnlineInner.Grow
import Rank2.OnlineInner.Finish
import Rank2.OnlineInner.Selection

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Names

@[macro_inline] def developECRaw (S : Supply) (d : ℕ) (hL : 0 < L) (o : Fin m) :
    EC (Board.develop (S.kit d m L) hL o) permit 32768 := by
  exact ((Route.beginEC d m L).seq
    (growEC S d m L hL (fun _ => Tickets.closeEC S d L o) (2*m) le_rfl)).up (by decide)

@[noinline,nospecialize] def developECEval (S : Supply) (d : ℕ) (hL : 0 < L) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Decided d m) K) :=
  (developECRaw S d hL o).run h x

@[noinline,nospecialize] def developEC (S : Supply) (d : ℕ) (hL : 0 < L) (o : Fin m) :
    EC (Board.develop (S.kit d m L) hL o) permit 32768 where
  run h x := developECEval S d hL o h x
  ok := fun h _ _ hx => (developECRaw S d hL o).ok h hx
  same := fun h z x => (developECRaw S d hL o).same h z x

def respondEC (S : Supply) (d : ℕ) (hL : 0 < L) (o : Fin m) :
    EC (Board.respond (S.kit d m L) hL o) permit 0 := by
  emit_ec [@developEC,@fourEC]

def winEC (S : Supply) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d) :
    EC (Board.win (S.kit d m L) hL o hd) permit 1024 := by
  emit_ec [@respondEC,@Rebase.translateEC]

def preEC (S : Supply) (d L : ℕ) (o : Fin m) :
    EC (Board.pretest o (S.kit d m L).library) permit 512 := by
  change EC (Board.pretest o (OnlineBool.library S.bit S.radix d m)) _ _
  emit_ec [@Tickets.initialEC]

def solveEC (need : Bool) (S : Supply) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d) :
    EC (Board.solve need (S.kit d m L) hL o hd) permit 1024 := by
  emit_ec [@winEC,@preEC]

def centerEC (need : Bool) (S : Supply) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d)
    (k : Fin m) :
    EC (Cut.atCenter need (S.kit d m L) hL o hd k) permit 2048 := by
  emit_ec [@solveEC,Origin.assembleEC]

end Names

end Rank2.OnlineInner
