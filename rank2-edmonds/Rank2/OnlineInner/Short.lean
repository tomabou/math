import Rank2.OnlineInner.Boxes
import Rank2.OnlineInner.Address

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rebase
def localEC (d m : ℕ) (i : Fin 5) : EC (localSites m d i) permit 32 := by
  emit_ec [@fiveEC]

def translateEC (S : Supply) (L : ℕ) (hd : 6 ≤ d) :
    EC (translate (S.kit d m L) hd) permit 512 := by
  unfold translate Short.recover Supply.kit
  dsimp only
  emit_ec [localEC,@layoutEC,@loadedEC,@Ordinal.mul,@Ordinal.gauss,
    @sampleEC,@scatterEC,searchSix]

@[macro_inline] def screenEC {p : Code A (MatrixW m)} (e : EC p permit a)
    (ha : a+32 ≤ permit) : EC (screen p) permit 8 := by
  unfold screen Code.matrix
  refine (EC.tab (a:=8) (hc:=by apply of_decide_eq_true;rfl) (fun i =>
    (EC.tab (a:=8) (hc:=by apply of_decide_eq_true;rfl) (fun j => ?_)).up
      (by apply of_decide_eq_true;rfl))).up (by apply of_decide_eq_true;rfl)
  cases i <;> cases j <;> emit_ec [e]

end Rebase

end Rank2.OnlineInner
