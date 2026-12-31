import Rank2.OnlineRetry.Finish

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


open UniformForest.Interior
open Travel (Rules Jobs Result)

@[noinline,nospecialize] def interface (z : Guard (Binder A m d p))
    (l : Layout z.spec.Y) (o : Interior.Report z.spec.Y) (hd : 15 ≤ d)
    (e : EC z.spec.Z c a) (x : OnlinePile.Accessor z.spec.q c a)
    (E : Guard (Engine d m (Channel p))) (g : Runner E.spec c)
    (t : Rules m p) (depth maxTests : ℕ) (hn : 0 < depth)
    (hb : Budget c (a+64+2+2+4) depth depth N) :
    Binder.Finish z o hd E.spec depth maxTests t c N (budget m depth (a+64) maxTests) :=
  finish z l o hd e x g t depth maxTests hn hb

end Rank2.OnlineRetry

