import Rank2.OnlineRetry.Growth
import Rank2.OnlineRetry.Survey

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

inductive Step (Y : Memory m p) (k : ℕ)
  | done (f : Log m)
  | more (w : History Y (k+1))

noncomputable def Step.view : Step Y k → Retry.Trial m Y.nodes
  | .done f => .commit (record Y f).2
  | .more h => .again h.view

abbrev trying (m k t u : ℕ) := 621000*(m+1+k*m)+16*u+7*t

@[macro_inline] def proceed (hd : 15 ≤ d)
    (F : Runner E c) (g : EC Z c t) (y : EC X c t)
    (z : History Y k) (e : OnlinePile.Accessor D c t) (h : Target Y f s z.view.scope x)
    (l : Rules m p) (n u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+4) n n N) :
    FF' (let B := (node Y f s z.view.scope).area
      Flow.keep (D.showAt B)
        ((Retry.grow hd Board.live E n u (.seq .fst Z) z.view l (.seq .fst X)
          (grouped Y f s) (D.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y) (k:=k)) N (trying m k t u) := by
  have hc := hb.base
  have hN := hb.stages
  let d := e.openAt (node Y f s z.view.scope).area (by omega)
  refine (FF'.keep ((e.showAt.access h.road).mono (by omega : c ≤ N) le_rfl)
    ((grow (A:=Both A (Both (Mat (Line m) (Line (count (node Y f s z.view.scope).area))) (Mat (Line (count (node Y f s z.view.scope).area)) (Palette.East m (Channel p))))) hd F ((EC.fst.seq g).up (by omega)) ((EC.fst.seq y).up (by omega))
      z h d l n u hl hb).bind (b':=2) ?_)).pad (by unfold growing trying;omega)
  intro z'
  exact FF'.send (view:=Step.view (k:=k)) (V:=fun _ => Point m) (Step.more z') EC.arg

end Rank2.OnlineRetry

