import Rank2.UniformForest.InspectLink

set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}

namespace Subject

variable (g : Guard (Subject A d m n p))
    (u : Settings g.spec.rates g.spec.design)
    (keys : Keys g.spec.lane.I)
    (v : Background g.spec.lane) (z : Queue.Located g.spec.lane.Y)
    (x : Files g.spec.files c a) (e : OnlineDelay.Access g.spec.handler c t)
    (p : LookupFresh g.spec.files g.spec.design c w)
    (hc : 2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c)
    (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c)

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def scan
    (h : K → ℕ) (y : Storage A K) :=
  (examine u keys v z x e p hc hh hk).run h y

@[noinline,nospecialize] def play :
    FF' (Inspection.inspect g.spec.rates g.spec.design g.spec.files g.spec.handler)
      (answer g.spec.lane n) c (budget t a m) where
  run h y := scan g u keys v z x e p hc hh hk h y
  ok := (examine u keys v z x e p hc hh hk).ok
  same := (examine u keys v z x e p hc hh hk).same

end Subject
end Inspect
end Rank2.UniformForest

