import FastLDMI.Blocking.Pipe.Scalar.PollB

/-! The auxiliary references of the same cursor are advanced by explicit scalar programs. The search uses exactly the same tile and pending address as the emission. -/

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

abbrev KeyState (I X : Type) := (X → Option I) × List (Option I)

def rawKeys (w : Zone I X K) (t : KeyState I X) : Cu → KeyState I X
  | .start q m => (t.1,chosenBits w.plan t.1 m q.face.left (q.face.right w.plan))
  | .branch q m k => (branchBits w.paid t.1 m k q.face,[])
  | .bottom q m => (bottomBits w.live t.1 w.plan q m,[])
  | .flat _ m a b => flatBits w.live w.plan t.1 m a b
  | .walk _ m _ e _ x _ => (t.1,descendBits w.plan w.matrix t.1 m e x t.2)
  | _ => t

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
def metaCode : Program w 12000 (fun z : KeyState I X × Cu => rawKeys w z.1 z.2) := by
  let D := KeyState I X
  let p := Program.arg w (KeyState I X × Cu)
  let same := fun U => Program.left w D U
  let a := same (Idle I X K)
  let t := Program.arg w (KeyState I X × Start I X K)
  let y := t.last.first
  let z := t.first.first.pair (t.last.last.pair (y.lhs.pair y.rhs))
  let b := t.first.first.pair (z.seq (chooseKeys w))
  let c := same (Start I X K)
  let v := Program.arg w (KeyState I X × Branch I X K)
  let d := ((v.first.first.pair v.last).seq (keysBranch w)).pair (Program.empty w _ (Option I))
  let e := ((t.first.first.pair t.last).seq (keysBottom w)).pair (Program.empty w _ (Option I))
  let u := Program.arg w (KeyState I X × Flat I X K)
  let f := (u.first.first.pair u.last.last).seq (deltaKeys w)
  let l := Program.arg w (KeyState I X × Walk I X K)
  let r := l.last.last
  let n := r.last.last.first.pair (r.last.last.last.last.first.pair l.first.last)
  let x := l.first.first.pair (r.first.pair n)
  let g := l.first.first.pair (x.seq (walkKeys w))
  let end₀ := (same (Pop I X K)).matchPair ((same (Eat I X K)).matchPair
    ((same (Confirm I X K)).matchPair (same (ReturnB I X K))))
  let mid := d.matchPair (e.matchPair (f.matchPair (g.matchPair end₀)))
  let code := a.matchPair (b.matchPair (c.matchPair mid))
  refine (Program.cap ((p.first.pair (p.last.view .cur)).seq code) (by decide)).asFunction ?_
  rintro ⟨t,s⟩;cases s <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
