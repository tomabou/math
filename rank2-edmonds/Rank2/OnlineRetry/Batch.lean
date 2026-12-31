import Rank2.OnlineRetry.Rounds
import Rank2.OnlineRetry.Resize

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

open Travel (Rules Result)

@[macro_inline] def cycles (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t)
    (e : OnlinePile.Accessor D c t) (v : Layout Y) (n u : ℕ)
    (hb : Budget c (t+2+2+4) n n N) :
    OnlinePile.Cycles hd Y E Z D n u N (grant m n t u (n+2)) := by
  intro l hl s V
  let f := allRounds hd F g e v l n u hl hb (n+2) 0 (by omega) s (start Y V)
  exact f.relabel (by rw [start_eq])

abbrev total (m n t u : ℕ) := 20008+7*t+grant m n t u (n+2)

@[macro_inline] def paired (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t)
    (e : OnlinePile.Accessor D c t) (v : Layout Y)
    (l : Rules m p) (s n u : ℕ) (j : Travel.Jobs A m p c t)
    (hn : 0<n) (hb : Budget c (t+2+2+4) n n N) :
    FF' (Retry.batch hd E Y.forest Board.live s n u Z D l (Travel.Jobs.view j))
      (Result.view (Y:=Y)) N (total m n t u) := by
  refine OnlinePile.coupled (cycles hd F g e v n u hb) F g e l s j hn ?_ ?_
  · have := hb.base;omega
  unfold OnlinePile.charge
  have := hb.stages;omega

@[noinline,nospecialize] def completeEval (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (hd : 15 ≤ d)
    (F : Runner E₀.spec c) (g : EC Z₀.spec c t) (e : OnlinePile.Accessor D₀.spec c t)
    (v : Layout Y₀.spec) (l : Rules m p) (s : ℕ) (n : ℕ) (u : ℕ) (j : Travel.Jobs A m p c t) (hn : 0<n)
    (hb : Budget c (t+2+2+4) n n N)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (paired hd F g e v l s n u j hn hb).run hh xx

@[noinline,nospecialize] def complete (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (hd : 15 ≤ d)
    (F : Runner E₀.spec c) (g : EC Z₀.spec c t) (e : OnlinePile.Accessor D₀.spec c t)
    (v : Layout Y₀.spec) (l : Rules m p) (s : ℕ) (n : ℕ) (u : ℕ) (j : Travel.Jobs A m p c t) (hn : 0<n)
    (hb : Budget c (t+2+2+4) n n N) :
    FF' (Retry.batch hd E₀.spec Y₀.spec.forest Board.live s n u Z₀.spec D₀.spec l (Travel.Jobs.view j)) (Result.view (Y:=Y₀.spec)) N (total m n t u) where
  run hh xx := completeEval E₀ Z₀ D₀ Y₀ hd F g e v l s n u j hn hb hh xx
  ok := fun hh _ _ hrep => (paired hd F g e v l s n u j hn hb).ok hh hrep
  same := fun hh ll xx => (paired hd F g e v l s n u j hn hb).same hh ll xx

@[macro_inline] def batchFF (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t)
    (e : OnlinePile.Accessor D c t) (v : Layout Y) (l : Rules m p) (s : ℕ) (n : ℕ) (u : ℕ)
    (j : Travel.Jobs A m p c t) (hn : 0<n) (hb : Budget c (t+2+2+4) n n N) :
    FF' (Retry.batch hd E Y.forest Board.live s n u Z D l (Travel.Jobs.view j)) (Result.view (Y:=Y)) N (total m n t u) :=
  Guard.call (P:=fun E => (Runner E c) → FF' (Retry.batch hd E Y.forest Board.live s n u Z D l (Travel.Jobs.view j)) (Result.view (Y:=Y)) N (total m n t u))
    (fun E₀ F => Guard.call (P:=fun Z => (EC Z c t) → FF' (Retry.batch hd E₀.spec Y.forest Board.live s n u Z D l (Travel.Jobs.view j)) (Result.view (Y:=Y)) N (total m n t u))
    (fun Z₀ g => Guard.call (P:=fun D => (OnlinePile.Accessor D c t) → FF' (Retry.batch hd E₀.spec Y.forest Board.live s n u Z₀.spec D l (Travel.Jobs.view j)) (Result.view (Y:=Y)) N (total m n t u))
    (fun D₀ e => Guard.call (P:=fun Y => (Layout Y) → FF' (Retry.batch hd E₀.spec Y.forest Board.live s n u Z₀.spec D₀.spec l (Travel.Jobs.view j)) (Result.view (Y:=Y)) N (total m n t u))
    (fun Y₀ v => complete E₀ Z₀ D₀ Y₀ hd F g e v l s n u j hn hb) Y v) D e) Z g) E F

end Rank2.OnlineRetry

