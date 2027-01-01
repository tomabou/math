import FastLDMI.Blocking.Pipe.Tier.HandleDirectMap

/-! A row address is a tag and one pointer. The constant functions below are views of one address at arbitrary row indices, without allocating an array of tags. -/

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

inductive Address (I K : Type)
  | resident (x : I → K)
  | delayed (column : I)

def stored (I K : Type) : Translation I K (Address I K) :=
  ⟨fun x _ => .resident x⟩

def addresses (I K : Type) [Field K] : Rows I (Address I K) :=
  ⟨fun _ => .resident 0,fun j _ => .delayed j⟩

def interpret (A : I → I → K) : Translation I (Address I K) K :=
  ⟨fun u i => match u i with
    | .resident x => x i
    | .delayed j => A j i⟩

theorem row_ok (A : I → I → K) (x : I → K) :
    (interpret A).row ((stored I K).row x) = x := rfl

theorem ack_ok (A : I → I → K) (a : Reply I K) :
    (interpret A).reply ((stored I K).reply a) = a := by
  cases a with
  | loss => rfl
  | win t =>
    suffices h : (interpret A).plan ((stored I K).plan t) = t by
      exact congrArg Reply.win h
    induction t with
    | base => rfl
    | add _ _ ih | put _ _ _ _ ih => simp only [Translation.plan,row_ok,ih]

theorem stroke_ok (A : I → I → K) (x : Stroke I X K) :
    (interpret A).stroke ((stored I K).stroke x) = x := by
  cases x with
  | wipe p => cases p <;> rfl
  | flat a b p => cases p <;> rfl
  | _ => rfl


end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

