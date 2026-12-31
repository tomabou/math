import Rank2.UniformForest.InspectKeys
import Rank2.Forest.Inspected

set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}


abbrev Question (n m p : ℕ) := (Fin n × Badge m p) ⊕ Queue.Vote m p

noncomputable def answer (s : Lane m p) (n : ℕ) : Question n m p → Inspection.Need n s :=
  Sum.map id (Queue.Vote.view s.Y)

abbrev extra (t a m : ℕ) := 24+(cost t a m+2+1)+1

@[macro_inline] def judge (u : Settings f j)
    (idx : FF' (Inspection.indexOn f j r (Ballot.targets s.Y u.limit))
      (OnlineBristle.indices s.Y) c (4100*(m+1)))
    (v : Background s) (l : Live r c a)
    (z : Queue.Chart y c b) (P : Projected r y c w)
    (e : OnlineDelay.Access q c t)
    (p₀ : j.single → Panels r y u.limit c w)
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (Inspection.judge f j r q y) (answer s n) c (extra t a m) := by
  unfold Inspection.judge
  refine (primary v l z P (by omega)).bind (b':=cost t a m+2+1) ?_
  intro i
  change Option (Fin n × Badge m p) at i
  cases i with
  | some t => exact (FF'.label (view:=answer s n) (.inl t)).pad (by omega)
  | none =>
    refine (read u idx v l z P e p₀ hc hh).bind (b':=2) ?_
    exact fun v => FF'.label (view:=answer s n) (.inr v)

structure Subject (A : Wire) (d m n p : ℕ) where
  rates : Rates
  design : Design m n p
  lane : Lane m p
  files : Registers A lane d n
  handler : Meso.Delay.Handler m n p lane.delay
  chart : Sight A lane.Y

namespace Subject

variable (g : Guard (Subject A d m n p))
    (u : Settings g.spec.rates g.spec.design)
    (idx : FF' (Inspection.indexOn g.spec.rates g.spec.design g.spec.files (Ballot.targets g.spec.lane.Y u.limit))
      (OnlineBristle.indices g.spec.lane.Y) c (4100*(m+1)))
    (v : Background g.spec.lane) (l : Live g.spec.files c a)
    (z : Queue.Chart g.spec.chart c b) (P : Projected g.spec.files g.spec.chart c w)
    (e : OnlineDelay.Access g.spec.handler c t)
    (p₀ : g.spec.design.single → Panels g.spec.files g.spec.chart u.limit c w)

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def execute
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c)
    (h : K → ℕ) (x : Storage A K) :=
  (judge u idx v l z P e p₀ hc hh).run h x

@[noinline,nospecialize] def job
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) :
    FF' (Inspection.judge g.spec.rates g.spec.design g.spec.files
      g.spec.handler g.spec.chart) (answer g.spec.lane n) c (extra t a m) where
  run h x := execute g u idx v l z P e p₀ hc hh h x
  ok := (judge u idx v l z P e p₀ hc hh).ok
  same := (judge u idx v l z P e p₀ hc hh).same

end Subject

@[macro_inline] def decision (u : Settings f j) (keys : Keys s.I)
    (v : Background s) (l : Live r c a)
    (z : Queue.Chart y c b) (P : Projected r y c w)
    (e : OnlineDelay.Access q c t)
    (p₀ : j.single → Panels r y u.limit c w)
    (hc : 2*b+a+w+540 ≤ c) (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c) :
    FF' (Inspection.judge f j r q y) (answer s n) c (extra t a m) :=
  Guard.call (P:=fun g : Subject A d m n p =>
    ∀ u : Settings g.rates g.design,
    FF' (Inspection.indexOn g.rates g.design g.files (Ballot.targets g.lane.Y u.limit))
      (OnlineBristle.indices g.lane.Y) c (4100*(m+1)) →
    Background g.lane → Live g.files c a →
    Queue.Chart g.chart c b → Projected g.files g.chart c w →
    OnlineDelay.Access g.handler c t →
    (g.design.single → Panels g.files g.chart u.limit c w) →
    2*b+a+w+540 ≤ c → 2*limit m+8 ≤ c →
    FF' (Inspection.judge g.rates g.design g.files g.handler g.chart)
      (answer g.lane n) c (extra t a m)) Subject.job
    ⟨f,j,s,r,q,y⟩ u (index (j:=j) keys u.kit u.same u.limit v l z.layout hk (by omega))
    v l z P e p₀ hc hh
end Inspect
end Rank2.UniformForest

