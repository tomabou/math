import Rank2.OnlineRetry.Ready
import Rank2.UniformForest.InteriorLaunch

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

abbrev Connect (hd : 15 ≤ d) (Y : Memory m p) (E : Engine d m (Channel p))
    (Z : Code A (Point d)) (D : Depot A m (Channel p) Unit) (l : Rules m p)
    (s n u c a N : ℕ) (W : Wire) :=
  ∀ j : Jobs (Both A W) m p c 34, Circuit.Job.volume (Jobs.view j) ≤ 25548*m →
  FF' (Retry.batch hd E Y.forest Board.live s n u (.seq .fst Z) (D.pull .fst) l (Jobs.view j))
    (Result.view (Y:=Y)) N (budget m n (a+64) u)

@[macro_inline] def join (hd : 15 ≤ d) (L : Layout Y)
    (e : EC Z c a) (x : OnlinePile.Accessor D c a) (g : Runner E c)
    (l : Rules m p) (s n u : ℕ) (hn : 0 < n)
    (hb : Budget c (a+64+2+2+4) n n N) (W : Wire) :
    Connect hd Y E Z D l s n u c a N W := by
  intro j hj
  have hc := hb.base
  exact ready hd g ((EC.fst.seq e).up (by omega)) ((x.before W (by omega)).mono
    le_rfl (by omega) (by omega)) L l s n u j hj le_rfl (by omega) hn hb

@[macro_inline] def finish (z : Guard (Binder A m d p)) (l : Layout z.spec.Y)
    (o : Interior.Report z.spec.Y) (hd : 15 ≤ d) (e : EC z.spec.Z c a)
    (x : OnlinePile.Accessor z.spec.q c a) (g : Runner E c)
    (t : Rules m p) (depth maxTests : ℕ) (hn : 0 < depth)
    (hb : Budget c (a+64+2+2+4) depth depth N) :
    Binder.Finish z o hd E depth maxTests t c N (budget m depth (a+64) maxTests) where
  run b W hw y := by
    have h : Circuit.Job.volume (Jobs.view y.jobs) ≤ 25548*m := by
      rw [y.listed];exact Items.cap b hd
    let a' := Eq.mp (congrArg (Connect hd z.spec.Y E z.spec.Z z.spec.q t
        y.scale depth maxTests c a N) hw)
      (join hd l e x g t y.scale depth maxTests hn hb W)
    exact (a' y.jobs h).relabel (by rw [y.multiplier,y.listed])

end Rank2.OnlineRetry

