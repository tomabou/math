import FastLDMI.Blocking.Pipe.Tier.HandleRebuilder

/-! Pointer dispatch during decoding, with an actual delayed-cell call at a matrix address and a resident lookup at any stored row. -/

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

variable [Fintype I] [Field K] [DecidableEq K] {o : Arms.Dag.Order I}
namespace Tagged
open Chord

structure Access (I K : Type) where
  pending : ℕ
  delayed : I → I → Result K

def Access.read (p : Access I K) (x : I → Address I K) (i : I) :=
  match x i with
  | .resident y => Chord.inspect p.pending y i
  | .delayed j => p.delayed j i

def Access.Valid (p : Access I K) (A : I → I → K) :=
  ∀ j i, p.delayed j i = Chord.inspect p.pending (A j) i

theorem Access.Valid.read_ok {p : Access I K} {A : I → I → K}
    (h : p.Valid A) (x : I → Address I K) (i : I) :
    p.read x i = Chord.inspect p.pending ((interpret A).row x) i := by
  simp only [Access.read,interpret,Chord.inspect]
  cases x i with
  | resident => rfl
  | delayed j => exact h j i

def Access.descend (p : Access I K) (H : Finset I) :
    List I → (I → Address I K) → Result (List I)
  | [],_ => ⟨[],readNode 0 + produce 1⟩
  | i::xs,x =>
    if i ∈ H then
      let z := p.read x i
      if z.value = 0 then
        let y := descend p H xs x
        ⟨y.value,readNode 2 + fetch1 + test1 + callWith 3 + z.cost +
          test1 + callWith 5 + y.cost + produce 1⟩
      else
        let y := descend p H xs (fun _ => .delayed i)
        ⟨i::y.value,readNode 2 + fetch1 + test1 + callWith 3 + z.cost +
          test1 + fetch1 + callWith 5 + y.cost + formNode 2 + produce 1⟩
    else
      let y := descend p H xs x
      ⟨y.value,readNode 2 + fetch1 + test1 + callWith 5 + y.cost + produce 1⟩


end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

