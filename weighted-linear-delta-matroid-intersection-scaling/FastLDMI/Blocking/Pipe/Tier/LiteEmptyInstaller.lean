import FastLDMI.Blocking.Pipe.Tier.LitePhysicalInput

/-! Initial physical slot images use a public zero row, so even dormant records contain no handle into the raw matrix. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}


def publicSetup (z : BandInput d V W D K) (y : Prepared d D K) :=
  Setup.compile (numericOrder d.capacity) (numericOrder_dense d.capacity)
    (fun _ _ => (0 : K)) z.sources y.live y.color d.side d.levels
    (Fuel.store d.capacity) true

theorem public_cost (z : BandInput d V W D K) (y : Prepared d D K) :
    (publicSetup z y).cost ≤
      (d.levels+1)*(800*memoryWidth d.capacity (Fuel.store d.capacity)) := by
  simpa only [Index,Fintype.card_fin] using
    (Setup.compile_cost (o:=numericOrder d.capacity) (A:=(fun _ _ => (0 : K))) (S:=z.sources)
      (L:=y.live) (φ:=y.color) (width:=d.side) (depth:=d.levels) (cap:=Fuel.store d.capacity)
      (mode:=true) (numericOrder_dense _))

theorem public_names (z : BandInput d V W D K) (y : Prepared d D K) :
    (publicSetup z y).value.names = (installation z y).value.names := by
  simp only [publicSetup,installation,Setup.compile]

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

