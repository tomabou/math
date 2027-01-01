import FastLDMI.Blocking.Pipe.Tier.HandleSelected

/-! All visited slots use the access routine. The winning label is unchanged, so the result just borrows its resident pointer. -/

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
variable {p : Access I K} {B : I → I → K}

def Access.pick (p : Access I K) (o : Arms.Dag.Order I)
    (t : ℕ → Option I) (w : Bins I) (b : Lite.Chart D I (Address I K)) :
    Result (Option (Bid D I K × Finset I)) :=
  match b.selection with
  | none => ⟨none,fetch1 + readNode 0 + formNode 0 + produce 1⟩
  | some (bid,q) =>
    let z := invoke (clearCode K o.axis) ()
    let v := p.replay o t w q z.value
    ⟨some ((interpret (0 : I → I → K)).bid bid,v.value),fetch1 + readNode 1 + fields 2 + callWith 1 + z.cost +
      callWith 7 + v.cost + formNode 2 + formNode 1 + produce 1⟩

def Access.reconstruct (a : Access I K) (r : Room o) (T : Finset I)
    (φ : I → I) (b : Lite.Chart D I (Address I K)) : Result (Chord.Choice D I K) :=
  let p := Chord.resolve r T φ b
  let u := a.pick o p.value.tips p.value.bins b
  ⟨(u.value,p.value.bins.color),callWith 4 + p.cost + fields 2 +
    callWith 6 + u.cost + fetch1 + produce 2⟩

theorem Access.Valid.pick_ok (h : p.Valid B) (o : Arms.Dag.Order I)
    (t : ℕ → Option I) (w : Bins I) {b : Lite.Chart D I (Address I K)}
    (r : Resident b) :
    p.pick o t w b = Chord.pick o p.pending B t w ((interpret B).chart b) := by
  unfold Access.pick Chord.pick Translation.chart
  cases k : b.selection with
  | none => rfl
  | some x =>
    obtain ⟨y,d⟩ := r x k
    rcases x with ⟨b',q⟩
    change b' = (stored I K).bid y at d
    subst b'
    simp only [Option.map_some,Translation.finalPair,h.replay_ok]
    rfl

theorem Access.Valid.reconstruct_ok (h : p.Valid B) (r : Room o)
    (T : Finset I) (φ : I → I) {b : Lite.Chart D I (Address I K)}
    (s : Resident b) :
    p.reconstruct r T φ b = Chord.reconstruct r p.pending B T φ ((interpret B).chart b) := by
  simp only [Access.reconstruct,Chord.reconstruct,h.pick_ok o _ _ s]
  rfl

end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

