import FastLDMI.Blocking.Pipe.Tier.HandleRequests

/-! The hop and flat parsers agree on both successful and malformed streams. -/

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

variable {fuel a₀ : List (Stroke I X U)} {rs : List (Ack I U)}

theorem read_hop (f : Translation I U K) (fuel s : List (Stroke I X U)) (rs : List (Ack I U)) :
    f.Reads f.hop (Parser.hop fuel s rs)
      (Parser.hop (fuel.map f.stroke) (s.map f.stroke) (rs.map f.ack)) := by
  induction fuel generalizing s rs with
  | nil => rfl
  | cons u fuel ih =>
    cases s with
    | nil => rfl
    | cons t s =>
      cases t with
      | descend e p =>
        cases p with
        | none =>
          cases rs with
          | nil => rfl
          | cons r rs =>
            simp only [List.map_cons,stroke,Parser.hop,won]
            rfl
        | some p =>
          rcases p with ⟨i,a⟩
          simp only [List.map_cons,stroke,Parser.hop]
          refine Reads.enter ((ih s rs).request ?_)
          intro x b t us
          cases b
          · exact (ih t us).request fun _ _ _ _ => rfl
          rfl
      | _ => rfl

theorem read_plain (f : Translation I U K) (fuel s : List (Stroke I X U)) (rs : List (Ack I U)) :
    f.Reads f.plain (Parser.plain fuel s rs)
      (Parser.plain (fuel.map f.stroke) (s.map f.stroke) (rs.map f.ack)) := by
  cases s with
  | nil => rfl
  | cons t s =>
    cases t with
    | flat a b p =>
      cases p with
      | none => rfl
      | some p =>
        rcases p with ⟨e,x,z⟩
        simp only [List.map_cons,stroke,Option.map_some,loaded,Parser.plain]
        exact Reads.enter ((f.read_hop fuel s rs).request fun _ _ _ _ => rfl)
    | _ => rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

