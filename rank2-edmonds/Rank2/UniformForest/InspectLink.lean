import Rank2.UniformForest.InspectJudge
import Rank2.UniformForest.InspectSource
import Rank2.UniformForest.Located

/-! The only two cached lookups needed by inspection. The identity
of the advice is irrelevant to the lookup kernels. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}

variable {R : Code A (Forecast.Rows m)}

structure Lookups (r : Registers A s d n) (R : Code A (Forecast.Rows m))
    (j : Design m n p) (c w : ℕ) where
  left : ∀ i k, EC (Cup.projected s.Y s.e (.seq r.cache .fst) R i k) c w
  middle : ∀ i k, EC (Cup.projected s.Y s.e (.seq r.cache .snd) R i k) c w
  canvas : j.single → Queue.Panels s.Y (Ballot.targets s.Y j.limit)
    (Canvas.shelves s.cover.panels (s.cover.view r.cloth) R) c w

abbrev required (t a : ℕ) := Files.size a t
abbrev charge (t a m : ℕ) := Queue.charge m+1+extra t (a+1) m+1

@[macro_inline] def start (u : Settings f j) (keys : Keys s.I)
    (v : Background s) (z : Queue.Located s.Y)
    (x : Files r c a) (e : OnlineDelay.Access q c t)
    (y : EC R c (required t a)) (p : Lookups r R j c w)
    (hc : 2*required t a+(a+1)+w+540 ≤ c)
    (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c) :
    FF' (Inspection.begin f j r q R) (answer s n) c (charge t a m) := by
  have hb := x.base e (by unfold required at hc;omega)
  refine (z.record hb y (by omega) (by omega)).play.bind ?_
  intro i
  exact decision u keys v (x.present v (by omega) (by omega))
    ⟨z.layout,i,rfl,hb,y⟩ ⟨p.left,p.middle⟩ e (by rw [← u.has]; exact p.canvas)
    hc hh hk

abbrev LookupFresh (r : Registers A s d n) (j : Design m n p) (c w : ℕ) :=
  Lookups (r.pull (Code.fst (B:=Forecast.Rows m))) .snd j c w

abbrev budget (t a m : ℕ) :=
  (1+(2*OnlineLocal.price m+20+1)+2)+(charge t (1+a+1) m+2+1)+1

@[macro_inline] def examine (u : Settings f j) (keys : Keys s.I)
    (v : Background s) (z : Queue.Located s.Y)
    (x : Files r c a) (e : OnlineDelay.Access q c t)
    (p : LookupFresh r j c w)
    (hc : 2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c)
    (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c) :
    FF' (Inspection.inspect f j r q) (answer s n) c (budget t a m) := by
  have hx := hc
  unfold required Files.size at hx
  have hb := x.base e (by unfold Files.size;omega)
  have hd := Navigation.forecast z.layout.valid hb (by unfold Files.size;omega)
  refine (FF'.fixed hd).retain.bind (b':=charge t (1+a+1) m+2+1) (fun _ => ?_)
  refine (start u keys v z (x.pull EC.fst) e
    (EC.snd.mono le_rfl (by unfold required Files.size;omega)) p hc hh hk).bind ?_
  exact fun z => FF'.send z EC.fst

end Inspect
end Rank2.UniformForest

