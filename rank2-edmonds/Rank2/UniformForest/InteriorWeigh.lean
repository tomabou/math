import Rank2.UniformForest.InteriorTest
import Rank2.UniformForest.InteriorCheck
import Rank2.Forest.Weights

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

abbrev Item (n : ℕ) (Y : Memory m p) :=
  (Fin n × Badge m p) ⊕ Report Y

noncomputable def answer (s : Lane m p) (n : ℕ) : Item n s.Y → Inspection.Mark n s :=
  Sum.map id Report.view

abbrev issueCost (m : ℕ) :=
  Queue.Layout.allowance m+1+(2+UniformDense.fillW m 32+1+(2:ℕ)+1)+1

@[macro_inline] def issue (v : OnlineAssets.Program X c t)
    (x : Files r₀ c a) (w : OnlineDelay.Access M c t)
    (l : Queue.Layout s.Y) (u : Settings f j)
    (g : Queue.Vote m p)
    (hc : Inspect.required t a+256 ≤ c)
    (hd : trialCost m a t+6 ≤ c) :
    FF' ((QueueOrder.plan (A:=A) (g.view s.Y) j.single j.limit).bind fun ls =>
      (Inner.orderedAsk j.single r₀.grid (r₀.depot M) X.jobs s.Y ls (r₀.square M)).bind fun r =>
        .label (Sum.inr (⟨g.view s.Y,r⟩ : Visit s.Y)))
      (answer s n) c (issueCost m) := by
  rw [u.has,←u.which]
  refine (l.take g u.limit u.single A c).play.bind ?_
  intro ls
  unfold Inner.orderedAsk
  refine (Guard.call (P:=fun z : Check A m p =>
    ∀ mode : Bool,
    (∀ i : Queue.Ref z.Y, EC (z.Q i.idx) c (trialCost m a t)) →
    trialCost m a t + 6 ≤ c →
    ∀ l : List (Queue.Ref z.Y), FF' (Forest.Screening.walk mode z.Q (l.map Queue.Ref.idx))
      Answer.view c (2+UniformDense.fillW m 32+1))
    Check.play ⟨s.Y,fun i : s.Y.nodes =>
    Inner.test r₀.grid (r₀.depot M).base (s.Y.forest.tree i)
      (Component.points_cover _) (r₀.square M (s.Y.forest.set i))
      (X.jobs _ (Charge.count_le _)).tell⟩ u.single (fun i => Guard.call (P:=fun h : Form A d m n p =>
      OnlineAssets.Program h.X c t → Files h.files c a →
      OnlineDelay.Access h.handler c t →
      Queue.Layout h.lane.Y → ∀ i : Queue.Ref h.lane.Y, Inspect.required t a+256 ≤ c →
      EC (Inner.test h.files.grid (h.files.depot h.handler).base
        (h.lane.Y.forest.tree i.idx) (Component.points_cover _)
        (h.files.square h.handler (h.lane.Y.forest.set i.idx))
        (h.X.jobs _ (Charge.count_le _)).tell) c (trialCost m a t)) Form.check
      ⟨f,X,s,r₀,M⟩ v x w l i hc) hd ls).bind (b':=2) ?_
  exact fun r => FF'.label (view:=answer s n) (.inr ⟨g,r⟩)

abbrev weighCost (m t a : ℕ) := budget t a m+issueCost m+1

@[macro_inline] def weigh (v : OnlineAssets.Program X c t) (u : Settings f j)
    (x : Files r₀ c a) (e : OnlineDelay.Access M c t)
    (z : Queue.Located s.Y) (keys : Keys s.I) (b : Background s)
    (fresh : LookupFresh r₀ j c w)
    (hc : 2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c)
    (hh : 2*limit m+8 ≤ c) (hk : 65536 ≤ c)
    (hd : trialCost m a t+6 ≤ c) :
    FF' (Inspection.weigh j X r₀ M) (answer s n) c (weighCost m t a) := by
  refine (Guard.call (P:=fun h : Subject A d m n p =>
    Settings h.rates h.design → Keys h.lane.I → Background h.lane →
    Queue.Located h.lane.Y → Files h.files c a → OnlineDelay.Access h.handler c t →
    LookupFresh h.files h.design c w →
    2*required t (1+a+1)+(1+a+1+1)+w+540 ≤ c → 2*limit m+8 ≤ c → 65536 ≤ c →
    FF' (Inspection.inspect h.rates h.design h.files h.handler)
      (Inspect.answer h.lane n) c (budget t a m)) Subject.play
    ⟨f,j,s,r₀,M,⟨(fun _ => none,Road.result s.Y.cover.parent),
      Forecast.compute s.Y (r₀.depot M).base,(r₀.depot M).base⟩⟩
    u keys b z x e fresh hc hh hk).bind (b':=issueCost m) ?_
  rintro (v₀|g)
  · exact (FF'.label (view:=answer s n) (.inl v₀)).pad
      (by unfold issueCost;omega)
  exact issue v x e z.layout u g (by unfold required Files.size at *;omega) hd

end Rank2.UniformForest.Interior
