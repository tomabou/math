import FastLDMI.Blocking.Pipe.Scalar.KeysB

/-! Concrete state of the branch cursor. A received token extends the column mask and updates the directory temperature. A successful poll advances the auxiliary keys alongside the cursor. -/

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

abbrev Physical (I X K : Type) := (Finset I × Cursor I X K) × KeyState I X

def Zone.granted (w : Zone I X K) (F : Finset I) : Zone I X K := {w with stock := F}

def acquire (c : Machine I X) (T : Finset I) (r : Physical I X K)
    (z : Shipment I X K) : Physical I X K :=
  ((grant c T r.1.1 z,takeInput T z r.1.2),(admissionBits r.2.1 r.1.2 z.1,r.2.2))

def inspectB (w : Zone I X K) (r : Physical I X K) : Output I Mt (Physical I X K) :=
  match rawNext w r.2.2 r.1.2 with
  | none => none
  | some (e,s) => some (e,((r.1.1,s),rawKeys w r.2 r.1.2))

def acquireCode : Program w 8000 (fun q : Physical I X K × Shipment I X K =>
    acquire w.plan w.T q.1 q.2) := by
  let p := Program.arg w (Physical I X K × Shipment I X K)
  let v := p.first.first
  let t := p.first.last
  let z := p.last
  let f := (v.first.pair z).seq (grantCode w)
  let s := (v.last.pair z).seq (takeInputCode w)
  let k := (t.first.pair (v.last.pair z.first)).seq (admissionCode w)
  exact Program.cap ((f.pair s).pair (k.pair t.last)) (by decide)

def inspectCode : Program w 57000 (inspectB w) := by
  let D := Physical I X K
  let p := Program.arg w D
  let z := p.first.last
  let n := (p.last.last.pair z).seq (pollCode w)
  let m := (p.last.pair z).seq (metaCode w)
  let P := Pulse I Mt × Cu
  let u := Program.right w D P
  let s := ((p.first.first.fst P).pair u.last).pair (m.fst P)
  let g := (u.first.pair s).yes
  refine (Program.cap (Program.opt n (Program.no w _ _) g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x
  unfold inspectB
  dsimp only [id_eq]
  cases rawNext w x.2.2 x.1.2 <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
