import Rank2.OnlineWeight.Labels
import Rank2.Prime.WeightTriple

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


variable {Y : Code A (Star.TableW m)} {x y z : Cut.SelectV A m}

def badEC (r : Rule) (v : EC Y factor 16) (i : EC x factor 16)
    (j : EC y factor 16) (t : EC z factor 16) :
    EC (Atomic.bad Y x y z r) factor 1024 := by
  cases r <;> emit_ec [v,i,j,t]

@[macro_inline] def sweepEC {I : Type} [Numbered I] [Fintype I] {a b c : I → Cut.SelectV A m}
    {p : Code A (Result m)} {u : ℕ} (r : Rule) (v : EC Y factor 16)
    (i : ∀ e, EC (a e) factor 16) (j : ∀ e, EC (b e) factor 16)
    (t : ∀ e, EC (c e) factor 16) (f : Unit → EC p factor u) (hu : u ≤ 8192) :
    EC (sweep Y a b c r p) factor u :=
  EC.scan (fun e => badEC r v (i e) (j e) (t e))
    (fun e => ((EC.flag true).pair ((i e).pair ((j e).pair (t e))))) f
    (by unfold factor; omega)

end Rank2.OnlineWeight

