import FastLDMI.Blocking.Pipe.Tier.LiteCircuit

/-! Restoring the physical answer from a compact mask circuit. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

open Scalar.Lite
abbrev Plot (d : Curve.Sizes) (D K : Type) :=
  Lite.Chart (Ticket D d.capacity) (Index d) K

structure Display (d : Curve.Sizes) (D K : Type) where
  choice : Victory d D K
  color : Index d → Index d

structure Decoder where
  run : {d : Curve.Sizes} → {V W D K : Type} → [Field K] → [DecidableEq K] →
    BandInput d V W D K → Prepared d D K → Plot d D K → Result (Display d D K) → Prop

def revised (z : BandInput d V W D K) (live : SetOf d) (out : z.Log live)
    (χ : Index d → Index d) : z.Log live := {out with colors := χ}

structure Restores (r : Decoder) : Prop where
  unique : ∀ {d : Curve.Sizes} {V W D K : Type} [Field K] [DecidableEq K]
    {z : BandInput d V W D K} {y : Prepared d D K} {b : Plot d D K}
    {u v : Result (Display d D K)},
    r.run z y b u → r.run z y b v → u = v
  complete : ∀ {d : Curve.Sizes} {V W D K : Type} [Field K] [DecidableEq K]
    {z : BandInput d V W D K} {y : Prepared d D K} {b : Plot d D K}
    {out : z.Log y.live}, Curve.Balanced d → d.levels*d.levels ≤ d.side → Ready z y →
    VerifiedPeriod z.raw z.sources y.live (z.color y.live) out →
    b.Encodes z.raw z.sources y.live (z.color y.live) out.colors out.winner →
    ∃ u, r.run z y b u ∧
      VerifiedPeriod z.raw z.sources y.live (z.color y.live)
        (revised z y.live out u.value.color) ∧
      RestorePlan.ExactResult z.raw z.sources y.live
        (revised z y.live out u.value.color) u.value.choice ∧
      u.cost ≤ 10^9*(d.side*b.size + d.capacity*(d.levels + z.table.pending.length))

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

