import Rank2.UniformForest.MovementRoute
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

namespace Movement
open OnlineAssets OnlineSecant
variable {N : ℕ} (g : Guard (Survey A d m n p))
    (v : Protect.Files g.spec.lane)
    (program : Program g.spec.X c t)
    (e : EC g.spec.files.grid c a)
    (x : OnlinePile.Accessor (g.spec.files.depot g.spec.handler) c a)
    (o : Report g.spec.lane.Y)
    (demand : Lists v.known.layout o)
    (hb : Budget c (a+64+2+2+4) (Rates.fuel m) (Rates.fuel m) N)

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def boot
    (h : K → ℕ) (y : Storage A K) :=
  (depart (j:=g.spec.j) v program e x demand hb).run h y

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def control :
    FF' (Departure.depart g.spec.j g.spec.X g.spec.files g.spec.handler o.view)
      view N (departFee m t a) where
  run h y := boot g v program e x o demand hb h y
  ok := (depart v program e x demand hb).ok
  same := (depart v program e x demand hb).same

end Movement
end Rank2.UniformForest.Interior
