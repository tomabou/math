import FastLDMI.Blocking.Pipe.Tier.HandleAddresses

/-! The actual direct reconstruction uses a zero template, one address per vector, and supplies no numeric matrix to its parser or table interpreter. -/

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

variable [Fintype I] [Fintype X] [Field K] [DecidableEq K]
open Boot
namespace Tagged

theorem compact_ok (A : I → I → K) (u : Compact I X K) :
    (interpret A).compact ((stored I K).compact u) = u := by
  have one : (interpret A).slip ∘ (stored I K).slip = (id : Slip I X K → _) := by
    funext x
    have d : (interpret A).stroke ∘ (stored I K).stroke = (id : Stroke I X K → _) :=
      funext (stroke_ok A)
    simp only [Function.comp_apply,Translation.slip,List.map_map,d,List.map_id,id_eq]
  have a : (interpret A).reply ∘ (stored I K).reply = (id : Reply I K → _) :=
    funext (ack_ok A)
  simp only [Translation.compact,List.map_map,one,a,List.map_id]

theorem offers_ok (A : I → I → K) (bs : List (Bid D I K)) :
    (bs.map (stored I K).bid).map (interpret A).bid = bs := by
  have a : (interpret A).bid ∘ (stored I K).bid = (id : Bid D I K → _) := by
    funext x
    rfl
  rw [List.map_map,a,List.map_id]

def rebuild (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (u : Compact I X K) :=
  -- Stored row handles have the resident pointer tag in the input buffers.
  direct (addresses I K) w q hs (bs.map (stored I K).bid) ((stored I K).compact u)

theorem rebuild_ok (w : Zone I X K) (A : I → I → K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (u : Compact I X K) :
    Wire.direct (Station.use w A) q hs bs u =
      Translation.project (interpret A).chart
        (rebuild w q hs bs u) := by
  have a := Translation.direct_ok (f:=interpret A) (r:=addresses I K) rfl
    w q hs (bs.map (stored I K).bid) ((stored I K).compact u)
  rw [offers_ok,compact_ok] at a
  exact a


end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

