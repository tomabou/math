import Rank2.OnlineRetry.Checking
import Rank2.OnlineRetry.Moving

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


variable {f : Log m} {x : Frame m} {X : Code A (Point m)}
   {z : History Y k} {q : Desk A m (Channel p) Unit (count (node Y f s z.view.scope).area)}

open Travel (Rules)

abbrev turning (m k t u : ℕ) := 650000*(m+1+k*m)+16*u+9*t

@[macro_inline] def turn (hd : 15 ≤ d)
    (F : Runner E c) (g : EC Z c t) (y : EC X c t)
    (z : History Y k) (e : OnlinePile.Accessor D c t) (L : Layout Y)
    (l : Rules m p) (n u s : ℕ) (hl : l.length ≤ 2*u)
    (ht : 8 ≤ t) (hb : Budget c (t+2+4) n n N) :
    FF' (Retry.round hd Y.forest Board.live E n u s Z D z.view l X)
      (Step.view (Y:=Y) (k:=k)) N (turning m k t u) := by
  have hc := hb.base
  have hN := hb.stages
  let v := sweep F e L y z ht (by omega)
  refine ((v.mono (by omega : c ≤ N) le_rfl).bind
    (b':=2000*(m+1)+1+trying m k t u+1) ?_).pad (by unfold trying turning;omega)
  intro f
  refine (pick L f s z.data.scope).play.bind ?_
  intro a
  unfold Ticket.view
  by_cases hu : a.found = true
  · rw [ite_eq_left hu]
    have ha : Target Y f s z.view.scope a.data := by
      rw [← show z.data.scope = z.view.scope from z.data.correct]
      exact a.ok
    exact update hd F g y z e ha l n u hl hb
  rw [ite_eq_right hu]
  exact (FF'.send (view:=Step.view (k:=k) (Y:=Y)) (V:=fun _ => Point m) (Step.done f) y).mono (by omega : c ≤ N) (by unfold trying;omega : t+1 ≤ trying m k t u)

end Rank2.OnlineRetry

