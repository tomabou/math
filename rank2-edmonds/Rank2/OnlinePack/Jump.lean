import Rank2.OnlinePack.Solve
import Rank2.Forest.Slide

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
@[macro_inline] def jump (e : Station q c t) (σ : Fin s ↪ Fin m) (y : EC f c b)
    (u : Tools Y c) (hc : 2*t+b+1024 ≤ c) :
    EC (q.jump σ f Y) c (8192+t) := by
  emit_ec [e.masked σ y (by omega),e.solve σ y u (by omega),e.westM (by omega),
    e.eastM (by omega),e.coreM σ (by omega),u.sq,u.tall,u.wide]

variable {g : Code A (Point m)}

@[macro_inline] def slide (e : Station q c t) (σ : Fin s ↪ Fin m) (y : EC g c b)
    (u : Tools Y c) (hc : 2*t+b+2048 ≤ c) :
    EC (q.slide σ g Y) c (8260+t) := by
  have he : EC (Code.tab fun i => Code.atIdx g (σ i)) c 2 :=
    EC.tab (fun i => y.atIdx (σ i) (by omega)) (show 0+(1+1) ≤ c by omega)
  exact (he.keep ((e.before (Point s)).jump σ EC.snd u (by omega))).up
    (show 2+(8192+(t+2))+1 ≤ 8260+t by omega)

theorem jump_cost (q : Desk A m (Channel p) T s) (σ : Fin s ↪ Fin m)
    (f : Code A (Point s)) (Y : Tool m s (Channel p)) :
    AtLeast (q.jump σ f Y) m := by
  unfold Desk.jump
  refine AtLeast.weaken (AtLeast.pair (AtLeast.none _) (AtLeast.pair
    (AtLeast.seq (AtLeast.pair (AtLeast.tab _) (AtLeast.none _)) (AtLeast.none _))
    (AtLeast.none _))) ?_
  simp only [Line,Fintype.card_prod,Fintype.card_fin];omega

theorem slide_cost (q : Desk A m (Channel p) T s) (σ : Fin s ↪ Fin m)
    (g : Code A (Point m)) (Y : Tool m s (Channel p)) :
    AtLeast (q.slide σ g Y) m := by
  exact AtLeast.weaken (AtLeast.keep (AtLeast.none _) (jump_cost _ _ _ _)) (by omega)
end Station

end Rank2.OnlinePack

