import FastLDMI.Blocking.Pipe.Tier.HandleArrayMap

/-! The observed initial table and setup clock are exactly those of a tagged deployment. -/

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

theorem arrays_ok (h : f.row r.zero = 0) (w : Zone I X K) :
    Boot.arrays (Station.use w (f.matrix r.matrix)) = project f.cells (Tagged.arrays r w) := by
  have d : (Station.use w (f.matrix r.matrix)).dex = w.dex := rfl
  have a : (Station.use w (f.matrix r.matrix)).dia = w.dia := rfl
  simp only [Boot.arrays,Tagged.arrays,d,a,clear_ok h,project,install_ok]

theorem boot_ok (h : f.row r.zero = 0) (w : Zone I X K)
    (q : Room w.plan.slot) (α : Panel I) :
    Wire.boot (Station.use w (f.matrix r.matrix)) q α =
      project f.stageState (Tagged.boot r w q α) := by
  simp only [Wire.boot,Tagged.boot,arrays_ok h,project]
  rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

