import FastLDMI.Blocking.Pipe.Series.PeriodSpec

/-! Scalar reader for a band with an up-to-date diagonal. The stream of actual data requests is returned for the numerical column service. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

structure Solution (d : Curve.Sizes) (D K : Type) where
  request : Decision (Index d) (Ticket D d.capacity)
  choice : Victory d D K
  color : Index d → Index d

structure Reader where
  run : {d : Curve.Sizes} → {V W D K : Type} → [Field K] → [DecidableEq K] →
    BandInput d V W D K → Prepared d D K → Result (Solution d D K) → Prop

structure Ready (z : BandInput d V W D K) (y : Prepared d D K) : Prop where
  room : z.Room
  guide : Guide z.raw z.sources y.live
  hue : Palette z.raw z.sources y.live (z.color y.live)
  labels : y.labels = z.asks
  ordinary : y.ordinary = y.live \ z.sources
  colors : y.color = z.color y.live
  diagonal : Scalar.accurate z.raw y.ordinary d.side 0 y.data

def charges (d : Curve.Sizes) (roots requests pending : ℕ) :=
  10^24 * searches d.capacity * d.capacity * (Fuel.demand d roots requests + pending)

structure Report (z : BandInput d V W D K) (live : SetOf d)
    (u : Result (Solution d D K)) (out : z.Log live) : Prop where
  solved : VerifiedPeriod z.raw z.sources live (z.color live) out
  ordered : out.ordered = z.asks ∧ out.size + out.unused.length = z.asks.length ∧
    (out.winner = none → out.unused = [])
  choice : RestorePlan.ExactResult z.raw z.sources live out u.value.choice
  colors : u.value.color = out.colors
  runs : u.value.request.record.length ≤ searches z.asks.length
  fresh : FreshFinal u.value.request
  volume : ∀ l ∈ u.value.request.record, Regulated d.levels d.trail (7*d.levels+3)
    (50000 * Fuel.units d (z.roots live out) out.size) l
  time : u.cost ≤ charges d (z.roots live out) out.size z.table.pending.length

structure Available (r : Reader) : Prop where
  unique : ∀ {d : Curve.Sizes} {V W D K : Type} [Field K] [DecidableEq K]
    {z : BandInput d V W D K} {y : Prepared d D K} {u v : Result (Solution d D K)},
    r.run z y u → r.run z y v → u = v
  complete : ∀ {d : Curve.Sizes} {V W D K : Type} [Field K] [DecidableEq K]
    {z : BandInput d V W D K} {y : Prepared d D K}, Curve.Balanced d →
    d.levels*d.levels ≤ d.side → Ready z y →
    ∃ u, r.run z y u ∧ ∃ out, Report z y.live u out

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

