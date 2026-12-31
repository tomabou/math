import Rank2.UniformForest.MovementPass
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineAssets OnlineSecant Inspect Meso Meso.Delay
namespace Movement
variable {N : ℕ} {o : Report s.Y} {e : Departure s} {Y₀ : Code A (Point m)}

open OnlineSchedule
variable (g : Guard (Survey A d m n p))
    (v : Protect.Files g.spec.lane)
    (program : Program g.spec.X c t)
    (plan : Blueprint g.spec.f g.spec.j c t)
    (x : Inspect.Files g.spec.files c a)
    (y : OnlineDelay.Access g.spec.handler c t)
    (b₀ : Background g.spec.lane)
    (keys : Keys g.spec.lane.I)
    (fresh : LookupFresh g.spec.files g.spec.j c w)
    (good : Enough m a t w c N)


set_option maxHeartbeats 660000 in
@[noinline,nospecialize] def run
    (h : K → ℕ) (u : Storage A K) :=
  (pass g v program plan x y b₀ keys fresh good).run h u

set_option maxHeartbeats 660000 in
@[noinline,nospecialize] def play :
    FF' (Outcome.pass g.spec.j g.spec.X g.spec.files g.spec.handler)
      Decision.view N (passFee m t a) where
  run h u := run g v program plan x y b₀ keys fresh good h u
  ok := (pass g v program plan x y b₀ keys fresh good).ok
  same := (pass g v program plan x y b₀ keys fresh good).same

end Movement
end Rank2.UniformForest.Interior
