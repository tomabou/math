import Rank2.OnlinePack.Station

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
@[macro_inline] def shift (e : Station q c t) (σ : Fin s → Fin m) (y : EC f c b)
    (hc : t+b+32 ≤ c) : EC (q.shift σ f) c 16 := by
  emit_ec [e.center,y]

@[macro_inline] def coreM (e : Station q c t) (σ : Fin s → Fin m)
    (hc : t+16 ≤ c) : EC (.matrix (q.core σ)) c 16 := by
  have hz := e.core σ
  emit_ec [hz]

@[macro_inline] def solve (e : Station q c t) (σ : Fin s → Fin m)
    (y : EC f c b) (u : Tools Y c) (hc : t+b+1024 ≤ c) : EC (q.solve σ f Y) c 1024 := by
  emit_ec [e.shift σ y (by omega),e.coreM σ (by omega),u.sq,u.inv]

@[macro_inline] def westM (e : Station q c t) (hc : t+16 ≤ c) :
    EC (.matrix q.west) c 16 := by
  have hz := e.west
  emit_ec [hz]

@[macro_inline] def eastM (e : Station q c t) (hc : t+32 ≤ c) :
    EC (.matrix q.east) c 16 := by
  have hz := e.east
  emit_ec [hz]
end Station

end Rank2.OnlinePack

