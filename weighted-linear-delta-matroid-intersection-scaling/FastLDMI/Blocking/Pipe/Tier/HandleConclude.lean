import FastLDMI.Blocking.Pipe.Tier.HandleSeed

/-! Choosing the first responding label, tracing live mask roots and returning the chart all commute with row interpretation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

namespace Translation

variable {f : Translation I U K} {s : Table q I U}

theorem inspect_ok (f : Translation I U K) (bs : List (Bid D I U)) (rs : List (Ack I U)) :
    inspect (bs.map f.bid) (rs.map f.ack) =
      project (Option.map f.finalPair) (inspect bs rs) := by
  induction bs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    cases rs with
    | nil => rfl
    | cons a rs =>
      cases a with
      | loss => simp only [List.map_cons,ack,inspect,ih,project]
      | win => rfl

theorem sweep_ok (f : Translation I U K) (p : LayoutPlan I U) (ns : List ℕ) :
    sweep (f.layout p) ns = sweep p ns := by
  induction p generalizing ns with
  | base => rfl
  | add _ _ ih | put _ _ _ _ ih => simp only [layout,sweep,ih]

theorem finish_ok (f : Translation I U K) (a : Panel I) (u : Pick D I U) :
    finish a (u.map f.finalPair) = project f.chart (finish a u) := by
  cases u with
  | none => rfl
  | some p =>
    obtain ⟨b,r⟩ := p
    simp only [Option.map_some,finalPair,finish,sweep_ok,chart,project]

theorem compile_ok (f : Translation I U K) (ds : List Bool)
    (bs : List (Bid D I U)) (r : Shipment I U) :
    Wire.compile ds (bs.map f.bid) (f.shipment r) = project f.chart (Wire.compile ds bs r) := by
  simp only [Wire.compile,conclude,shipment,fill_ok,project,inspect_ok,finish_ok]


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

