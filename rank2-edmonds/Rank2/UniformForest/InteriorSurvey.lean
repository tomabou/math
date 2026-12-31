import Rank2.UniformForest.InteriorWeigh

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

structure Survey (A : Wire) (d m n p : ℕ) where
  f : Rates
  j : Design m n p
  X : Assets f d m p
  lane : Lane m p
  files : Registers A lane d n
  handler : Meso.Delay.Handler m n p lane.delay

namespace Survey

variable (g : Guard (Survey A d m n p))
    (v : OnlineAssets.Program g.spec.X c t)
    (u : Settings g.spec.f g.spec.j)
    (x : Files g.spec.files c a)
    (e : OnlineDelay.Access g.spec.handler c t)
    (z : Queue.Located g.spec.lane.Y)
    (keys : Keys g.spec.lane.I)
    (b : Background g.spec.lane)
    (fresh : LookupFresh g.spec.files g.spec.j c w)
    (hc : 2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c)
    (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c)
    (hd : trialCost m a t+6 ≤ c)

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def run
    (h : K → ℕ) (y : Storage A K) :=
  (weigh v u x e z keys b fresh hc hh hk hd).run h y

@[noinline,nospecialize] def play :
    FF' (Inspection.weigh g.spec.j g.spec.X g.spec.files g.spec.handler)
      (answer g.spec.lane n) c (weighCost m t a) where
  run h y := run g v u x e z keys b fresh hc hh hk hd h y
  ok := (weigh v u x e z keys b fresh hc hh hk hd).ok
  same := (weigh v u x e z keys b fresh hc hh hk hd).same
end Survey

@[macro_inline] def survey (v : OnlineAssets.Program X c t) (u : Settings f j)
    (x : Files r₀ c a) (e : OnlineDelay.Access M c t)
    (z : Queue.Located s.Y) (keys : Keys s.I) (b : Background s)
    (fresh : LookupFresh r₀ j c w)
    (hc : 2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c)
    (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c)
    (hd : trialCost m a t+6 ≤ c) :
    FF' (Inspection.weigh j X r₀ M) (answer s n) c (weighCost m t a) :=
  Guard.call (P:=fun g : Survey A d m n p =>
    OnlineAssets.Program g.X c t → Settings g.f g.j → Files g.files c a →
    OnlineDelay.Access g.handler c t → Queue.Located g.lane.Y → Keys g.lane.I →
    Background g.lane → LookupFresh g.files g.j c w →
    2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c →
    2*limit m+8 ≤ c → 65536 ≤ c → trialCost m a t+6 ≤ c →
      FF' (Inspection.weigh g.j g.X g.files g.handler) (answer g.lane n) c (weighCost m t a))
    Survey.play ⟨f,j,X,s,r₀,M⟩ v u x e z keys b fresh hc hh hk hd

end Rank2.UniformForest.Interior
