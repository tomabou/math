import Rank2.OnlinePack.Station
import Rank2.OnlinePack.Wrap
import Rank2.Forest.AlignCode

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
variable {U : Type} {q' : Desk A m (Channel p) U s}

@[macro_inline] def align (e : Station q c t) (j : Station q' c t)
    (y : EC Z c b) (v : Runner E c) (u : ℕ) (σ : Fin s ↪ Fin m)
    (l : List (Test (Key m (Channel p) T))) (r : List (Test (Key m (Channel p) U)))
    (hc : t+128 ≤ c) :
    EC (Desk.align E Z u σ q l q' r) (c+1) (b+264) := by
  exact (EC.seq (EC.pair (y.mono (Nat.le_succ _) le_rfl) (EC.pair
    ((e.access σ (by omega)).compile l u (by omega))
    ((j.access σ (by omega)).compile r u (by omega))))
    ((v.merge s u).mono (Nat.le_succ _) le_rfl)).up (by omega)

theorem align_cost (E : Engine d m (Channel p)) (Z : Code A (Point d)) (u : ℕ)
    (σ : Fin s ↪ Fin m) (q : Desk A m (Channel p) T s)
    (l : List (Test (Key m (Channel p) T))) (q' : Desk A m (Channel p) U s)
    (r : List (Test (Key m (Channel p) U))) :
    AtLeast (Desk.align E Z u σ q l q' r) u := by
  exact AtLeast.weaken (AtLeast.seq (AtLeast.pair (AtLeast.none _)
    (AtLeast.pair (tally _ _ _) (AtLeast.none _))) (AtLeast.none _)) (by omega)

end Station

end Rank2.OnlinePack

