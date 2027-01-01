import FastLDMI.Blocking.Pipe.Tier.HandleParseFight

/-! The deterministic descent performs the very same tag tests and obtains the same local instructions, interpreted row for row. -/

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

theorem read_many (f : Translation I U K) (fuel s : List (Stroke I X U)) (rs : List (Ack I U)) :
    f.Reads (List.map f.turn) (Parser.many fuel s rs)
      (Parser.many (fuel.map f.stroke) (s.map f.stroke) (rs.map f.ack)) := by
  induction fuel generalizing s rs with
  | nil => cases s <;> rfl
  | cons u fuel ih =>
    cases s with
    | nil => rfl
    | cons t s =>
      simp only [List.map_cons,Parser.many]
      refine Reads.enter ((f.read_turn fuel (t::s) rs).request ?_)
      intro _ _ us vs
      exact (ih us vs).request fun _ _ _ _ => rfl

theorem decode_ok (f : Translation I U K) (s : List (Stroke I X U)) (rs : List (Ack I U)) :
    Parser.decode (s.map f.stroke) (rs.map f.ack) =
      let a := Parser.decode s rs
      ⟨a.value.map f.turn,a.cost⟩ := by
  have e := f.read_many s s rs
  unfold Reads at e
  dsimp only [Parser.decode]
  rw [e]
  dsimp only [observed]
  cases (Parser.many s s rs).value <;> rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

