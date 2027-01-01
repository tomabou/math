import FastLDMI.Blocking.Pipe.Tier.HandleParseHop

/-! Pair grammar consumes the same two subintervals, with successful early returns and failures preserved. -/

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

theorem read_fight (f : Translation I U K) (fuel s : List (Stroke I X U)) (rs : List (Ack I U)) :
    f.Reads f.fight (Parser.fight fuel s rs)
      (Parser.fight (fuel.map f.stroke) (s.map f.stroke) (rs.map f.ack)) := by
  induction fuel generalizing s rs with
  | nil => rfl
  | cons u fuel ih =>
    cases s with
    | nil => rfl
    | cons t s =>
      cases t with
      | beginAt a b o =>
        cases o with
        | same => rfl
        | proxy x y i j =>
          simp only [List.map_cons,stroke,Parser.fight]
          exact Reads.enter ((f.read_hop fuel s rs).request fun _ _ _ _ => rfl)
        | clear =>
          cases s with
          | nil => rfl
          | cons e s =>
            cases e with
            | wipe w =>
              simp only [List.map_cons,stroke,Parser.fight]
              exact Reads.enter ((f.read_plain fuel s rs).request fun _ _ _ _ => rfl)
            | split k =>
              simp only [List.map_cons,stroke,Parser.fight]
              refine Reads.enter ((ih s rs).request ?_)
              intro x b t us
              cases b
              · exact (ih t us).request fun _ _ _ _ => rfl
              rfl
            | _ => rfl
      | _ => rfl

theorem read_turn (f : Translation I U K) (fuel s : List (Stroke I X U)) (rs : List (Ack I U)) :
    f.Reads f.turn (Parser.turn fuel s rs)
      (Parser.turn (fuel.map f.stroke) (s.map f.stroke) (rs.map f.ack)) := by
  cases s with
  | nil => rfl
  | cons t s =>
    cases t with
    | issue j b =>
      cases b with
      | false => rfl
      | true =>
        simp only [List.map_cons,stroke,Parser.turn]
        exact Reads.enter ((f.read_fight fuel s rs).request fun _ _ _ _ => rfl)
    | _ => rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

