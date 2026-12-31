import Rank2.OnlineRetry.Turn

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


@[noinline,nospecialize] def physicalEval (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (X₀ : Guard (Code A (Point m)))
    (hd : 15 ≤ d) (F : Runner E₀.spec c) (g : EC Z₀.spec c t) (y : EC X₀.spec c t)
    (z : History Y₀.spec k) (e : OnlinePile.Accessor D₀.spec c t) (v : Layout Y₀.spec) (l : Rules m p)
    (n : ℕ) (u : ℕ) (s : ℕ) (hl : l.length ≤ 2*u) (ht : 8 ≤ t) (hb : Budget c (t+2+4) n n N)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (turn hd F g y z e v l n u s hl ht hb).run hh xx

@[noinline,nospecialize] def physical (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (X₀ : Guard (Code A (Point m)))
    (hd : 15 ≤ d) (F : Runner E₀.spec c) (g : EC Z₀.spec c t) (y : EC X₀.spec c t)
    (z : History Y₀.spec k) (e : OnlinePile.Accessor D₀.spec c t) (v : Layout Y₀.spec) (l : Rules m p)
    (n : ℕ) (u : ℕ) (s : ℕ) (hl : l.length ≤ 2*u) (ht : 8 ≤ t) (hb : Budget c (t+2+4) n n N) :
    FF' (Retry.round hd Y₀.spec.forest Board.live E₀.spec n u s Z₀.spec D₀.spec z.view l X₀.spec) (Step.view (Y:=Y₀.spec) (k:=k)) N (turning m k t u) where
  run hh xx := physicalEval E₀ Z₀ D₀ Y₀ X₀ hd F g y z e v l n u s hl ht hb hh xx
  ok := fun hh _ _ hrep => (turn hd F g y z e v l n u s hl ht hb).ok hh hrep
  same := fun hh ll xx => (turn hd F g y z e v l n u s hl ht hb).same hh ll xx

@[macro_inline] def trial (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t) (y : EC X c t)
    (z : History Y k) (e : OnlinePile.Accessor D c t) (v : Layout Y) (l : Rules m p) (n : ℕ) (u : ℕ)
    (s : ℕ) (hl : l.length ≤ 2*u) (ht : 8 ≤ t) (hb : Budget c (t+2+4) n n N) :
    FF' (Retry.round hd Y.forest Board.live E n u s Z D z.view l X) (Step.view (Y:=Y) (k:=k)) N (turning m k t u) :=
  Guard.call (P:=fun E => (Runner E c) → FF' (Retry.round hd Y.forest Board.live E n u s Z D z.view l X) (Step.view (Y:=Y) (k:=k)) N (turning m k t u))
    (fun E₀ F => Guard.call (P:=fun Z => (EC Z c t) → FF' (Retry.round hd Y.forest Board.live E₀.spec n u s Z D z.view l X) (Step.view (Y:=Y) (k:=k)) N (turning m k t u))
    (fun Z₀ g => Guard.call (P:=fun D => (OnlinePile.Accessor D c t) → FF' (Retry.round hd Y.forest Board.live E₀.spec n u s Z₀.spec D z.view l X) (Step.view (Y:=Y) (k:=k)) N (turning m k t u))
    (fun D₀ e => Guard.call (P:=fun Y => ∀ (z : History Y k), (Layout Y) → FF' (Retry.round hd Y.forest Board.live E₀.spec n u s Z₀.spec D₀.spec z.view l X) (Step.view (Y:=Y) (k:=k)) N (turning m k t u))
    (fun Y₀ z v => Guard.call (P:=fun X => (EC X c t) → FF' (Retry.round hd Y₀.spec.forest Board.live E₀.spec n u s Z₀.spec D₀.spec z.view l X) (Step.view (Y:=Y₀.spec) (k:=k)) N (turning m k t u))
    (fun X₀ y => physical E₀ Z₀ D₀ Y₀ X₀ hd F g y z e v l n u s hl ht hb) X y) Y z v) D e) Z g) E F

end Rank2.OnlineRetry

