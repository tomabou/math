import FastLDMI.Blocking.Pipe.Tier.LiteCompact
import FastLDMI.Blocking.Pipe.Tier.LiteRestoration

/-! A deterministic translation from the retained strip to a mask circuit and a selected plan. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

abbrev Label (d : Curve.Sizes) :=
  Bank.Label (Fintype.card (Index d)) (Fuel.store d.capacity)

abbrev Strip (d : Curve.Sizes) (K : Type) :=
  Lite.Compact (Index d) (Label d) K

def preparedZone (z : BandInput d V W D K) (y : Prepared d D K) :=
  zone (numericOrder d.capacity) z.raw z.sources y.live y.color (Fuel.store d.capacity) true

def blocks (y : Prepared d D K) :=
  Bank.rows y.ordinary d.side d.levels

structure Retained (z : BandInput d V W D K) (y : Prepared d D K)
    (u : Strip d K) (out : z.Log y.live) : Prop where
  strip : Lite.Obtained (preparedZone z y) (blocks y) y.labels u (reportEnding out)
  volume : u.volume ≤ 50000*Fuel.units d (z.roots y.live out) out.size

structure Builder where
  run : {d : Curve.Sizes} → {V W D K : Type} → [Field K] → [DecidableEq K] →
    BandInput d V W D K → Prepared d D K → Strip d K → Result (Plot d D K) → Prop

structure Builds (r : Builder) : Prop where
  unique : ∀ {d : Curve.Sizes} {V W D K : Type} [Field K] [DecidableEq K]
    {z : BandInput d V W D K} {y : Prepared d D K} {u : Strip d K}
    {b c : Result (Plot d D K)},
    r.run z y u b → r.run z y u c → b = c
  complete : ∀ {d : Curve.Sizes} {V W D K : Type} [Field K] [DecidableEq K]
    {z : BandInput d V W D K} {y : Prepared d D K} {u : Strip d K}
    {out : z.Log y.live}, Curve.Balanced d → d.levels*d.levels ≤ d.side → Ready z y →
    VerifiedPeriod z.raw z.sources y.live (z.color y.live) out → Retained z y u out →
    ∃ b, r.run z y u b ∧
      b.value.Encodes z.raw z.sources y.live (z.color y.live) out.colors out.winner ∧
      b.value.size ≤ 10^11*Fuel.units d (z.roots y.live out) out.size ∧
      b.cost ≤ 10^21*d.capacity*Fuel.demand d (z.roots y.live out) out.size

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

