import FastLDMI.Blocking.Pipe.Tier.HandleDecode

/-! Origin answers and mask refilling cannot observe a row representation. -/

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

def project (g : R → S) (a : Result R) := MM.Result.mk (g a.value) a.cost

theorem seed_ok (f : Translation I U K) (x : Reply I U) :
    seed (f.reply x) = project f.ack (seed x) := by
  cases x with
  | loss => rfl
  | win t => cases t <;> rfl

theorem bottom_ok (f : Translation I U K) (x : List (Reply I U)) :
    bottom (x.map f.reply) = project (List.map f.ack) (bottom x) := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.map_cons,bottom,seed_ok,ih,project]

theorem origin_ok (f : Translation I U K) (x : List (Reply I U)) :
    origin (x.map f.reply) = f.shipment (origin x) := by
  simp only [origin,shipment,bottom_ok,project]

theorem fill_ok (f : Translation I U K) (ds : List Bool) (rs : List (Ack I U)) :
    refill ds (rs.map f.ack) = project (List.map f.ack) (refill ds rs) := by
  induction ds generalizing rs with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => simp only [refill,ih,project,List.map_cons,ack]
    | true =>
      cases rs with
      | nil => rfl
      | cons a rs => simp only [List.map_cons,refill,ih,project]


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

