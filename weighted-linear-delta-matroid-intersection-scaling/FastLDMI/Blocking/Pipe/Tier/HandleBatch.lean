import FastLDMI.Blocking.Pipe.Tier.HandleFight

/-! Whole-panel interpreter equivalence before assembling the recursive parser. -/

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

variable [Fintype X] {ord : I → X} {ij : ℕ × ℕ}
   {u : Ack I U} {v : Option (LayoutPlan I U)} {w : Option (X × (I → U))}
   {p : Packet I X U} {k : ForkData I X U}

def turn (f : Translation I U K) : Turn I X U → Turn I X K
  | .skip j => .skip (f.packet j)
  | .play j d => .play (f.packet j) (f.fight d)

theorem turn_ok (f : Translation I U K) (A : I → I → U) (L : Finset I) (ord : I → X)
    (d : Turn I X U) (s : Table q I U) :
    f.Checks f.ack (d.run A L ord s)
      ((f.turn d).run (f.matrix A) L ord (f.table s)) := by
  cases d with
  | skip j =>
    simp only [turn,Turn.run]
    exact ((f.received j s).chain fun _ t => f.answer_ok j.b none t).parseNode
  | play j d =>
    simp only [turn,Turn.run]
    exact ((f.received j s).chain fun _ t => f.fight_ok A L ord d (0,0) t).parseNode

theorem more_ok (f : Translation I U K) (r : Ack I U) (ns : List ℕ) :
    more ns (f.ack r) = more ns r := by cases r <;> rfl

def stageState (f : Translation I U K) (z : Stage q I U) : Stage q I K :=
  ⟨f.table z.table,z.slots⟩

def stageOut (f : Translation I U K) (z : Result (Stage q I U × Ack I U)) :=
  MM.Result.mk (f.stageState z.value.1,f.ack z.value.2) z.cost

def shipment (f : Translation I U K) (z : Shipment I U) :=
  MM.Result.mk (z.value.1,z.value.2.map f.ack) z.cost

theorem stage_ok (f : Translation I U K) (A : I → I → U) (L : Finset I) (ord : I → X)
    (d : Turn I X U) (s : Stage q I U) :
    stage (f.matrix A) L ord (f.turn d) (f.stageState s) =
      f.stageOut (stage A L ord d s) := by
  have e := f.turn_ok A L ord d s.table
  unfold Checks at e
  simp only [stage,stageOut,stageState,e,output,more_ok]

theorem batch_ok (f : Translation I U K) (A : I → I → U) (L : Finset I) (ord : I → X)
    (ds : List (Turn I X U)) (s : Stage q I U) :
    batch (f.matrix A) L ord (ds.map f.turn) (f.stageState s) =
      f.shipment (batch A L ord ds s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,batch,stage_ok,stageOut,ih,shipment]


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

