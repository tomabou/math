import Rank2.UniformForest.MovementSplit
import Rank2.UniformForest.BySum
import Rank2.UniformForest.GainFast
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
    (o₀ : Report g.spec.lane.Y)
    (u : Lists v.known.layout o₀)
    (hb : Budget c (rate a t+64+2+2+4) (Rates.fuel m) (Rates.fuel m) N)

variable (keys : Keys g.spec.lane.I)
    (fresh : LookupFresh g.spec.files g.spec.j c w)
    (good : Enough m a t w c N)

abbrev pursueFee (m t a : ℕ) := Lists.fee m+16+1+(attemptFee m t a+a+1)+1
abbrev passFee (m t a : ℕ) := weighCost m t a+(pursueFee m t a+39)+1

@[macro_inline] def awardFast (x : Inspect.Files r₀ c a) (y : OnlineDelay.Access M c t)
    (hd : 15 ≤ d) (b : Background s) (i : Fin n) (e : Badge m p)
    (h : 65536+4*rate a t ≤ c) :
    FF' (Outcome.award hd r₀ M i e) Decision.view c (36+2+1) := by
  have ha : a+1 ≤ rate a t := by unfold rate Inspect.Files.size;omega
  refine (Gain.fast (L:=fun _ => r₀.first i) hd (x.grid.up (Nat.le_of_succ_le ha))
    (x.base y (by change rate a t+1 ≤ c;omega)) ?_ (x.point.up (Nat.le_of_succ_le ha)) e h).bind ?_
  · exact fun _ k => (Inspect.Files.liftLeft x.held b.depth b.held (by omega) i k).up ha
  exact fun _ => FF'.send (view:=Decision.view) .gain EC.arg

@[macro_inline] def pursue :
    FF' (V:=Outcome.wire n) ((Visit.Demand.check o₀.view g.spec.j.single g.spec.j.gap).bind fun k =>
      if k then Outcome.attempt g.spec.j g.spec.X g.spec.files g.spec.handler o₀.view
      else .send .rest g.spec.files.point)
      Decision.view N (pursueFee m t a) := by
  have hn := hb.stages
  have h : c ≤ N := by omega
  refine ((Lists.checkRun v.known.layout o₀ A N plan.single plan.gap).play.relabel
    (by rw [plan.hsingle,plan.hgap])).bind ?_
  intro a₀
  refine FF'.byBit (Lists.accept plan.single plan.gap a₀) Iff.rfl ?_ ?_
  · exact fun _ => (tryOne g v program x y b₀ o₀ a₀ hb).pad (by omega)
  exact fun _ => (FF'.send (view:=Decision.view) .done (x.point.mono h le_rfl)).pad (by omega)

@[macro_inline] def pass :
    FF' (Outcome.pass g.spec.j g.spec.X g.spec.files g.spec.handler)
      Decision.view N (passFee m t a) := by
  have hc := good.batch.localFee
  have hn := good.batch.stages
  have h : c ≤ N := by omega
  have ha : 65536+4*rate a t ≤ c := by omega
  refine ((Survey.play g program
    ⟨plan.single,plan.hsingle,plan.panelKit,plan.hpanelKit.symm,plan.limit,plan.hlimit.symm⟩
    x y v.known keys b₀ fresh good.scans good.tree (by omega) good.localFee).mono h le_rfl).bind ?_
  intro r
  refine FF'.bySum r ?_ ?_
  · rintro ⟨i,e⟩ h₀
    rw [h₀]
    exact (awardFast x y g.spec.X.hd b₀ i e ha).mono h (by omega)
  intro o h₀
  rw [h₀]
  exact (pursue g v program plan x y b₀ o good.batch).pad (by omega)

end Movement
end Rank2.UniformForest.Interior
