import FastLDMI.Blocking.Pipe.Scalar.Raw

/-! Scalar polling code for all eleven continuation tags of the second driver. The only direct matrix operands are the credited columns and the suffix tile. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

def rawNext (w : Zone I X K) (ps : Pl) : Cu → CargoOut I X K
  | .start q m => some (pause,chooseB w.plan q m q.face.left (q.face.right w.plan))
  | .branch q m k => some (spend w.flag (weight w.paid k q.face),
      branchB w.paid w.T w.plan q m k)
  | .bottom q m => some (pause,bottomB w.live w.plan q m)
  | .flat q m a b => some (spend w.flag (slope w.plan.row w.H (m.book.val a) (m.book.val b)),
      flatB w.live w.plan q m a b)
  | .walk q m sk e t x h => dispatchWalk w.plan w.matrix ps q m sk e t x h
  | .pop q m sk e h => some (pause,unwound q m sk e h)
  | .confirm q m V => some (pause,.back q.φ (tie m q.face.left (q.face.right w.plan)) q.tail V)
  | .back φ m h V => some (pause,afterB w.paid w.T w.plan φ m V h)
  | _ => none

def chooseStart : Program w 6950
    (fun x : Start I X K => chooseB w.plan x.1 x.2 x.1.face.left (x.1.face.right w.plan)) := by
  let p := Program.arg w (Start I X K)
  exact Program.cap ((p.first.pair (p.last.pair (p.first.lhs.pair p.first.rhs))).seq
    (choose w)) (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
def pollCode : Program w 44000
    (fun z : Pl × Cu => rawNext w z.1 z.2) := by
  let p := Program.arg w (Pl × Cu)
  let z := fun U => Program.no w (Pl × U) (Pulse I Mt × Cu)
  let a := z (Idle I X K)
  let b := ((chooseStart w).silent Mt).snd Pl
  let c := z (Start I X K)
  let d := (((chargeBranch w).seq (fee w)).finish (goBranch w)).snd Pl
  let e := ((atBottom w).silent Mt).snd Pl
  let t := Program.arg w (Flat I X K)
  let f := ((t.last.seq ((slopeAt w).seq (fee w))).finish (emitFlat w)).snd Pl
  let g := sendWalk w
  let h := ((unwindHook w).silent Mt).snd Pl
  let i := z (Eat I X K)
  let j := ((confirmCode w).silent Mt).snd Pl
  let k := ((afterCode w).silent Mt).snd Pl
  let end₀ := h.matchPair (i.matchPair (j.matchPair k))
  let mid := d.matchPair (e.matchPair (f.matchPair (g.matchPair end₀)))
  let acts := a.matchPair (b.matchPair (c.matchPair mid))
  refine (Program.cap ((p.first.pair (p.last.view .cur)).seq acts)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨ps,s⟩;cases s <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
