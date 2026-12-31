import Rank2.OnlineRetry.History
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

@[noinline,nospecialize] def checkingEval (E₀ : Guard (Engine d m (Channel p))) (X₀ : Guard (Code A (Point m)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (F : Runner E₀.spec c)
    (e : OnlinePile.Accessor D₀.spec c t) (v : Layout Y₀.spec) (y : EC X₀.spec c t)
    (z : History Y₀.spec k) (ht : 8 ≤ t) (hc : 4100+4*t ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (surveyOne (H₀:=z.view) F e v y z.data.scope z.data.correct ht hc).run hh xx

@[noinline,nospecialize] def checking (E₀ : Guard (Engine d m (Channel p))) (X₀ : Guard (Code A (Point m)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (F : Runner E₀.spec c)
    (e : OnlinePile.Accessor D₀.spec c t) (v : Layout Y₀.spec) (y : EC X₀.spec c t)
    (z : History Y₀.spec k) (ht : 8 ≤ t) (hc : 4100+4*t ≤ c) :
    FF' (Retry.survey Y₀.spec.forest Board.live E₀.spec D₀.spec z.view X₀.spec) (record Y₀.spec) c (20000*(m+1)+2*t) where
  run hh xx := checkingEval E₀ X₀ D₀ Y₀ F e v y z ht hc hh xx
  ok := fun hh _ _ hrep => (surveyOne (H₀:=z.view) F e v y z.data.scope z.data.correct ht hc).ok hh hrep
  same := fun hh ll xx => (surveyOne (H₀:=z.view) F e v y z.data.scope z.data.correct ht hc).same hh ll xx

@[macro_inline] def sweep (F : Runner E c) (e : OnlinePile.Accessor D c t) (v : Layout Y)
    (y : EC X c t) (z : History Y k) (ht : 8 ≤ t) (hc : 4100+4*t ≤ c) :
    FF' (Retry.survey Y.forest Board.live E D z.view X) (record Y) c (20000*(m+1)+2*t) :=
  Guard.call (P:=fun E => (Runner E c) → FF' (Retry.survey Y.forest Board.live E D z.view X) (record Y) c (20000*(m+1)+2*t))
    (fun E₀ F => Guard.call (P:=fun X => (EC X c t) → FF' (Retry.survey Y.forest Board.live E₀.spec D z.view X) (record Y) c (20000*(m+1)+2*t))
    (fun X₀ y => Guard.call (P:=fun D => (OnlinePile.Accessor D c t) → FF' (Retry.survey Y.forest Board.live E₀.spec D z.view X₀.spec) (record Y) c (20000*(m+1)+2*t))
    (fun D₀ e => Guard.call (P:=fun Y => (Layout Y) → ∀ (z : History Y k), FF' (Retry.survey Y.forest Board.live E₀.spec D₀.spec z.view X₀.spec) (record Y) c (20000*(m+1)+2*t))
    (fun Y₀ v z => checking E₀ X₀ D₀ Y₀ F e v y z ht hc) Y v z) D e) X y) E F

end Rank2.OnlineRetry

