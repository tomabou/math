import FastLDMI.Blocking.Pipe.Tier.HandleAccess

/-! Each recursive plan step acts on an address. In particular a newly visited matrix column is passed as its index alone. -/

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
open Chord RestorePlan
variable {p : Access I K} {B : I → I → K}

theorem Access.Valid.descend_ok (h : p.Valid B) (H : Finset I)
    (xs : List I) (x : I → Address I K) :
    p.descend H xs x = Chord.descend p.pending B H xs ((interpret B).row x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons i xs ih =>
    simp only [Access.descend,Chord.descend,h.read_ok,ih]
    rfl

def Access.replay (p : Access I K) (o : Arms.Dag.Order I)
    (t : ℕ → Option I) (w : Bins I) :
    LayoutPlan I (Address I K) → Finset I → Result (Finset I)
  | .base i j,R =>
    let z := invoke (clearCode K o.axis) ()
    let u := takeRow i R z.value
    let v := takeRow j R u.value
    ⟨v.value,readNode 2 + callWith 1 + z.cost + 2*callWith 3 + u.cost + v.cost + produce 1⟩
  | .add i q,R =>
    let bit := blocked R i
    let u := replay p o t w q R
    let v := insertOne i bit.value u.value
    ⟨v.value,readNode 2 + callWith 2 + bit.cost + callWith 7 +
      u.cost + callWith 3 + v.cost + produce 1⟩
  | .put a H x q,R =>
    let y := claim w (t a) R
    let k := readNode 4 + fetch1 + callWith 3 + y.cost + readNode 1
    match y.value with
    | none =>
      let z := replay p o t w q R
      ⟨z.value,k + callWith 7 + z.cost + produce 1⟩
    | some js =>
      let v := Chord.write R js
      let d := p.descend H js x
      let z := replay p o t w q v.value
      let u := Chord.write z.value d.value
      ⟨u.value,k + callWith 2 + v.cost + callWith 5 + d.cost +
        callWith 7 + z.cost + callWith 2 + u.cost + produce 1⟩

theorem Access.Valid.replay_ok (h : p.Valid B) (o : Arms.Dag.Order I)
    (t : ℕ → Option I) (w : Bins I) (v : LayoutPlan I (Address I K)) (R : Finset I) :
    p.replay o t w v R =
      Chord.replay o p.pending B t w ((interpret B).layout v) R := by
  induction v generalizing R with
  | base => rfl
  | add _ _ ih => simp only [Access.replay,Translation.layout,Chord.replay,ih]
  | put a _ _ _ ih =>
    simp only [Access.replay,Translation.layout,Chord.replay,ih,h.descend_ok]
    cases k : (claim w (t a) R).value <;> rfl


end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

