import Rank2.OnlineRetry.Proceed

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

@[noinline,nospecialize] def movingEval (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (X₀ : Guard (Code A (Point m)))
    (hd : 15 ≤ d) (F : Runner E₀.spec c) (g : EC Z₀.spec c t) (y : EC X₀.spec c t)
    (z : History Y₀.spec k) (e : OnlinePile.Accessor D₀.spec c t)
    (h : Target Y₀.spec f s z.view.scope x) (l : Rules m p) (n : ℕ) (u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+4) n n N)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (proceed hd F g y z e h l n u hl hb).run hh xx

@[noinline,nospecialize] def moving (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (D₀ : Guard (Depot A m (Channel p) Unit)) (Y₀ : Guard (Memory m p)) (X₀ : Guard (Code A (Point m)))
    (hd : 15 ≤ d) (F : Runner E₀.spec c) (g : EC Z₀.spec c t) (y : EC X₀.spec c t)
    (z : History Y₀.spec k) (e : OnlinePile.Accessor D₀.spec c t)
    (h : Target Y₀.spec f s z.view.scope x) (l : Rules m p) (n : ℕ) (u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+4) n n N) :
    FF' (let B := (node Y₀.spec f s z.view.scope).area
      Flow.keep (D₀.spec.showAt B)
        ((Retry.grow hd Board.live E₀.spec n u (.seq .fst Z₀.spec) z.view l (.seq .fst X₀.spec)
          (grouped Y₀.spec f s) (D₀.spec.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y₀.spec.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y₀.spec) (k:=k)) N (trying m k t u) where
  run hh xx := movingEval E₀ Z₀ D₀ Y₀ X₀ hd F g y z e h l n u hl hb hh xx
  ok := fun hh _ _ hrep => (proceed hd F g y z e h l n u hl hb).ok hh hrep
  same := fun hh ll xx => (proceed hd F g y z e h l n u hl hb).same hh ll xx

@[macro_inline] def update (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t) (y : EC X c t)
    (z : History Y k) (e : OnlinePile.Accessor D c t) (h : Target Y f s z.view.scope x) (l : Rules m p)
    (n : ℕ) (u : ℕ) (hl : l.length ≤ 2*u) (hb : Budget c (t+2+4) n n N) :
    FF' (let B := (node Y f s z.view.scope).area
      Flow.keep (D.showAt B)
        ((Retry.grow hd Board.live E n u (.seq .fst Z) z.view l (.seq .fst X)
          (grouped Y f s) (D.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y) (k:=k)) N (trying m k t u) :=
  Guard.call (P:=fun E => (Runner E c) → FF' (let B := (node Y f s z.view.scope).area
      Flow.keep (D.showAt B)
        ((Retry.grow hd Board.live E n u (.seq .fst Z) z.view l (.seq .fst X)
          (grouped Y f s) (D.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y) (k:=k)) N (trying m k t u))
    (fun E₀ F => Guard.call (P:=fun Z => (EC Z c t) → FF' (let B := (node Y f s z.view.scope).area
      Flow.keep (D.showAt B)
        ((Retry.grow hd Board.live E₀.spec n u (.seq .fst Z) z.view l (.seq .fst X)
          (grouped Y f s) (D.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y) (k:=k)) N (trying m k t u))
    (fun Z₀ g => Guard.call (P:=fun D => (OnlinePile.Accessor D c t) → FF' (let B := (node Y f s z.view.scope).area
      Flow.keep (D.showAt B)
        ((Retry.grow hd Board.live E₀.spec n u (.seq .fst Z₀.spec) z.view l (.seq .fst X)
          (grouped Y f s) (D.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y) (k:=k)) N (trying m k t u))
    (fun D₀ e => Guard.call (P:=fun Y => ∀ (z : History Y k), (Target Y f s z.view.scope x) → FF' (let B := (node Y f s z.view.scope).area
      Flow.keep (D₀.spec.showAt B)
        ((Retry.grow hd Board.live E₀.spec n u (.seq .fst Z₀.spec) z.view l (.seq .fst X)
          (grouped Y f s) (D₀.spec.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y) (k:=k)) N (trying m k t u))
    (fun Y₀ z h => Guard.call (P:=fun X => (EC X c t) → FF' (let B := (node Y₀.spec f s z.view.scope).area
      Flow.keep (D₀.spec.showAt B)
        ((Retry.grow hd Board.live E₀.spec n u (.seq .fst Z₀.spec) z.view l (.seq .fst X)
          (grouped Y₀.spec f s) (D₀.spec.openAt B)).bind fun D' =>
           .send (V:=fun _ : Retry.Trial m Y₀.spec.nodes => Point m) (.again D') .arg))
      (Step.view (Y:=Y₀.spec) (k:=k)) N (trying m k t u))
    (fun X₀ y => moving E₀ Z₀ D₀ Y₀ X₀ hd F g y z e h l n u hl hb) X y) Y z h) D e) Z g) E F

end Rank2.OnlineRetry

