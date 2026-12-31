import Rank2.OnlinePile.Recur

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
open Circuit.Job
variable {m d c n : ℕ} {A : Wire}
variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}


@[noinline,nospecialize] def pileTaskEval (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (f : Runner E₀.spec c) (z : EC Z₀.spec c t) (hc : 5000+2*t ≤ c) (n : ℕ) (l : Jobs A m p c t)
    (x : UniformForest.Road m) (hx : x.Fits (footprint (Jobs.view l)))
    (q : Guard (DeskAt (Jobs.view l))) (e : Station q.spec c t)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (propose f z hc n l x hx q e).run hh xx

@[noinline,nospecialize] def pileTask (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (f : Runner E₀.spec c) (z : EC Z₀.spec c t) (hc : 5000+2*t ≤ c) (n : ℕ) (l : Jobs A m p c t)
    (x : UniformForest.Road m) (hx : x.Fits (footprint (Jobs.view l)))
    (q : Guard (DeskAt (Jobs.view l))) (e : Station q.spec c t) :
    EC (pile E₀.spec Z₀.spec n (Jobs.view l) q.spec) (charge c t n) (t+1) where
  run hh xx := pileTaskEval E₀ Z₀ f z hc n l x hx q e hh xx
  ok := fun hh _ _ hrep => (propose f z hc n l x hx q e).ok hh hrep
  same := fun hh ll xx => (propose f z hc n l x hx q e).same hh ll xx

@[macro_inline] def pileRun (f : Runner E c) (z : EC Z c t) (hc : 5000+2*t ≤ c) (n : ℕ)
    (l : Jobs A m p c t) (x : UniformForest.Road m) (hx : x.Fits (footprint (Jobs.view l)))
    (q : Guard (DeskAt (Jobs.view l))) (e : Station q.spec c t) :
    EC (pile E Z n (Jobs.view l) q.spec) (charge c t n) (t+1) :=
  Guard.call (P:=fun E => Runner E c → EC (pile E Z n (Jobs.view l) q.spec) (charge c t n) (t+1))
    (fun E₀ f => Guard.call (P:=fun Z => EC Z c t → EC (pile E₀.spec Z n (Jobs.view l) q.spec) (charge c t n) (t+1))
    (fun Z₀ z => pileTask E₀ Z₀ f z hc n l x hx q e) Z z) E f


end Rank2.OnlinePile

