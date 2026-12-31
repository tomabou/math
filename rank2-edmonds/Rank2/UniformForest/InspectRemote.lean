import Rank2.UniformForest.InspectSupply
import Rank2.OnlineBristle.Table

set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}


abbrev fee (t a : ℕ) := OnlineBristle.toll 4100 t a 512

@[macro_inline] def remote (v : Background s) (l : Live r c a)
    (z : Queue.Chart y c b) (P : Projected r y c w)
    (e : OnlineDelay.Access q c t) (k : ℕ)
    (d : Queue.Flags s.Y (Ballot.targets s.Y k))
    (g : FF' (Inspection.indexOn f j r (Ballot.targets s.Y k))
      (OnlineBristle.indices s.Y) c (4100*(m+1)))
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (OnlineShelf.pollOn q r.held y s.tracks s.book s.e (Code.get r.live)
      (Cup.projected s.Y s.e (.seq r.cache .snd) y.rows)
      (Inspection.indexOn f j r (Ballot.targets s.Y k)) (Ballot.targets s.Y k))
      (Queue.Vote.view s.Y) c (fee t a*(m+1)) :=
  Queue.remoteWith (fun _ => v.finite) v.depth v.held k s.tracks v.book z v.columns d
    l.live P.middle e l.held g hc hh

end Inspect
end Rank2.UniformForest

