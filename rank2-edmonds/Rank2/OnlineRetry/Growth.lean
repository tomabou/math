import Rank2.OnlineRetry.Letters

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

abbrev growing (m k t u : ℕ) := 620000*(m+1+k*m)+16*u+6*t

@[macro_inline] def grow (hd : 15 ≤ d)
    (F : Runner E c) (g : EC Z c t) (y : EC X c t)
    (z : History Y k) (h : Target Y f s z.view.scope x)
    {q : Desk A m (Channel p) Unit (count (node Y f s z.view.scope).area)}
    (e : Station q c t) (l : Rules m p) (n u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+4) n n N) :
    FF' (Retry.grow hd Board.live E n u Z z.view l X (grouped Y f s) q)
      (History.view (Y:=Y) (k:=k+1)) N (growing m k t u) := by
  have hc := hb.base
  have hN := hb.stages
  let a := (e.before (Both (Point m) (Both (Mat (Line m) (Line (count (node Y f s z.view.scope).area)))
    (Both (Mat (Line m) (Line (count (node Y f s z.view.scope).area))) (Mat (Line (count (node Y f s z.view.scope).area)) (Palette.East m (Channel p))))))).mono le_rfl
    (show t+2 ≤ t+4 by omega)
  let b := landedAt e h.road (by omega)
  let w := solveFF (A:=Both A (Both (Point m) (Both (Mat (Line m) (Line (count (node Y f s z.view.scope).area)))
    (Both (Mat (Line m) (Line (count (node Y f s z.view.scope).area))) (Mat (Line (count (node Y f s z.view.scope).area)) (Palette.East m (Channel p))))))) hd F Board.live n n h ((EC.fst.seq g).up (by omega)) a b hb
  refine (FF'.keep ((e.moveAt h.road y F (by omega)).mono (by omega : c ≤ N) le_rfl)
    ((w.save EC.fst).bind (b':=costOf m k t u) ?_)).pad (by unfold growing costOf;omega)
  intro v
  exact (sendMore F g y z h e l u hl (by omega) v).mono (by omega) le_rfl

end Rank2.OnlineRetry

