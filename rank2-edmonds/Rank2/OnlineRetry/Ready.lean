import Rank2.OnlineRetry.Batch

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


open Travel (Rules Result Jobs)

abbrev budget (m n t u : ℕ) := total m n t u+(4100000*m+16)+1

@[macro_inline] def ready (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t)
    (e : OnlinePile.Accessor D c t) (v : Layout Y)
    (l : Rules m p) (s n u : ℕ) (j : Jobs A m p w b)
    (hj : Circuit.Job.volume (Jobs.view j) ≤ 25548*m)
    (hc : w ≤ c) (ht : b ≤ t) (hn : 0<n) (hb : Budget c (t+2+2+4) n n N) :
    FF' (Retry.batch hd E Y.forest Board.live s n u Z D l (Jobs.view j))
      (Result.view (Y:=Y)) N (budget m n t u) := by
  have hu := resize_ok hc ht j hj
  let q := resize hc ht j
  exact (FF'.charge (.step () q.work) (b:=4100000*m+16) ⟨hu.2,rfl⟩
    (batchFF hd F g e v l s n u q.val hn hb)).relabel (by unfold q;rw [hu.1])

end Rank2.OnlineRetry

