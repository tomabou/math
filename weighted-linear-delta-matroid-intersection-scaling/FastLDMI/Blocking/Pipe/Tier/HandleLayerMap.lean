import FastLDMI.Blocking.Pipe.Tier.HandleProgram

/-! A whole parser band, including mask refilling, has exactly the same interpreted shipment and time. -/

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

variable [Fintype I] [Fintype X] [Field K] [DecidableEq K]
open Boot
variable {r : Tagged.Rows I U} {w : Zone I X K}

theorem layer_ok (h : f.row r.zero = 0) (w : Zone I X K)
    (q : Room w.plan.slot) (α : Panel I) (bs : List Bool) (ts : List (Turn I X U)) :
    Wire.layer (Station.use w (f.matrix r.matrix)) q α bs (ts.map f.turn) =
      f.shipment (Tagged.layer r w q α bs ts) := by
  have v : (Station.use w (f.matrix r.matrix)).matrix = f.matrix r.matrix := rfl
  have l : (Station.use w (f.matrix r.matrix)).live = w.live := rfl
  have t : (Station.use w (f.matrix r.matrix)).plan = w.plan := rfl
  simp only [Wire.layer,Tagged.layer,boot_ok h,v,l,t,project,batch_ok,shipment,fill_ok]

theorem up_ok (h : f.row r.zero = 0) (w : Zone I X K)
    (q : Room w.plan.slot) (L H : Finset I) (z : Shipment I U)
    (bs : List Bool) (ts : List (Turn I X U)) :
    Wire.up (Station.use w (f.matrix r.matrix)) q L H (f.shipment z) bs (ts.map f.turn) =
      f.shipment (Tagged.up r w q L H z bs ts) := by
  have e : Wire.layer (((Station.use w (f.matrix r.matrix)).atLive L).slab H) q z.value.1 bs
      (ts.map f.turn) = f.shipment (Tagged.layer r ((w.atLive L).slab H) q z.value.1 bs ts) :=
    layer_ok h ((w.atLive L).slab H) q z.value.1 bs ts
  simp only [Wire.up,Tagged.up,shipment,e]
  rfl

end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

