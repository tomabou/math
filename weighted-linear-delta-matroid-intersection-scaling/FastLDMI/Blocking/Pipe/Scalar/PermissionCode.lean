import FastLDMI.Blocking.Pipe.Scalar.LinkCode

/-! Received requests enlarge a materialized bit table. A purported split must both be ordinary and carry exactly its representative before it can affect the stack. -/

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

def expandCode : Program w 140
    (fun q : Finset I × Option I => expand q.1 q.2) := by
  let p := Program.arg w (Finset I × Option I)
  refine (Program.cap (Program.opt p.last p.first
    ((p.first.fst I).setI (Program.right w _ I))) (by decide)).asFunction ?_
  rintro ⟨_,z⟩;cases z <;> rfl

def grantCode : Program w 730 (fun q : Finset I × Shipment I X K =>
    grant w.plan w.T q.1 q.2) := by
  let p := Program.arg w (Finset I × Shipment I X K)
  let a := (p.first.pair p.last.last).seq (expandCode w)
  let b := (a.pair (p.last.seq (firstFee w))).seq (expandCode w)
  exact Program.cap ((b.pair (p.last.seq (secondFee w))).seq (expandCode w)) (by decide)

def paidTag : Program w 80 (fun q : Option I × I => decide (q.1 = some q.2)) := by
  let p := Program.arg w (Option I × I)
  let a := (Program.right w _ I).index w.dia (p.last.fst I)
  refine (Program.cap (Program.opt p.first (Program.flag w _ false) a)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨v,_⟩;cases v <;> simp

def certifyCode : Program w 250 (fun q : (I → I) × Shipment I X K =>
    certify w.T q.1 q.2) := by
  let p := Program.arg w ((I → I) × Shipment I X K)
  let k := Program.right w ((I → I) × Shipment I X K) I
  let a := ((p.last.last.fst I).pair ((p.first.fst I).ri k)).seq (paidTag w)
  let ok := ((Read.ordinary w _).mi k).conj a
  let h := Program.branch ok (k.on .chit_fork) (.make .chit_leaf)
  let r := Program.matchPair (Q:=Pt × Bool) (.make .chit_leaf)
    (Program.matchPair (Q:=Unit) (.make .chit_leaf) h)
  refine (Program.cap ((p.pair (p.last.first.view .chit)).seq r)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨φ,z,t⟩
  cases z with
  | item | leaf => rfl
  | fork k =>
    simp [chitView,Sum.elim,certify]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
