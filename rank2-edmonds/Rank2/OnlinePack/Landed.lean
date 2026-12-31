import Rank2.OnlinePack.Station
import Rank2.Forest.Landed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}

namespace Station

@[macro_inline] def refresh (e : Station q c t) (hc : t+64 ≤ c)
    (k : Key m (Channel p) T) : EC (q.refresh k) c (t+2) := by
  have h := e.east
  have j := e.base
  cases k <;> emit_ec [h,j]

@[macro_inline] def landed (e : Station q c t) (hc : t+64 ≤ c) :
    Station q.landed c (t+4) := by
  refine ⟨?_,fun k => (e.refresh hc k).up (by omega),?_,?_⟩
  · emit_ec
  · intro i j;emit_ec
  · intro i j;emit_ec

end Station

end Rank2.OnlinePack

