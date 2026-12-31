import Rank2.UniformForest.InteriorTrial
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


open Inspect

structure Form (A : Wire) (d m n p : ℕ) where
  rates : Rates
  X : Assets rates d m p
  lane : Lane m p
  files : Registers A lane d n
  handler : Meso.Delay.Handler m n p lane.delay

namespace Form
variable (g : Guard (Form A d m n p))
    (v : OnlineAssets.Program g.spec.X c t)
    (x : Files g.spec.files c a)
    (e : OnlineDelay.Access g.spec.handler c t)
    (z : Queue.Layout g.spec.lane.Y) (i : Queue.Ref g.spec.lane.Y)
    (hc : Inspect.required t a+256 ≤ c)

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def run
    (h : K → ℕ) (y : Storage A K) :=
  (trial v x e z i hc).run h y

@[noinline,nospecialize] def check :
    EC (Inner.test g.spec.files.grid (g.spec.files.depot g.spec.handler).base
      (g.spec.lane.Y.forest.tree i.idx) (Component.points_cover _)
      (g.spec.files.square g.spec.handler (g.spec.lane.Y.forest.set i.idx))
      (g.spec.X.jobs _ (Charge.count_le _)).tell) c (trialCost m a t) where
  run h y := run g v x e z i hc h y
  ok := (trial v x e z i hc).ok
  same := (trial v x e z i hc).same
end Form
end Rank2.UniformForest.Interior
