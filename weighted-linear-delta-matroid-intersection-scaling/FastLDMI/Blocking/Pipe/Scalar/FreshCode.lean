import FastLDMI.Blocking.Pipe.Scalar.PermissionCode

/-! An insertion into the directory either reuses an existing reference or clears one deferred key. Maintaining that distinction uses the same ordinary name membership branch. -/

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

def warmCell : Program w 140
    (fun q : Cl × X => warm q.1 q.2) := by
  let p := Program.arg w (Cl × X)
  exact Program.cap (p.first.putX p.last (Program.no w _ I)) (by decide)

def acceptCell : Program w 240
    (fun q : Cl × Ta × X => Conveyor.accept q.1 q.2.1 q.2.2) := by
  let p := Program.arg w (Cl × Ta × X)
  let u := ((p.last.first.on .tape_book).on .memo_used).mx p.last.last
  refine (Program.cap (Program.branch u p.first ((p.first.pair p.last.last).seq (warmCell w)))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Conveyor.accept]

def installKeys : Program w 1450
    (fun q : Cl × Ta × Pt => installed q.1 q.2.1 q.2.2) := by
  let p := Program.arg w (Cl × Ta × Pt)
  let j := p.last.last
  let s := p.last.first
  let a := j.on .packet_a
  let k := (p.first.pair (s.pair a)).seq (acceptCell w)
  let m := (s.pair (a.pair (j.on .packet_x))).seq (admitCell w)
  exact Program.cap ((k.pair (m.pair (j.on .packet_b))).seq (acceptCell w)) (by decide)

def admissionCode : Program w 1650 (fun q : Cl × Cu × Chit I X K =>
    admissionBits q.1 q.2.1 q.2.2) := by
  let p := Program.arg w (Cl × Cu × Chit I X K)
  let H := (I → I) × Ta
  let j := Program.right w ((Cl × Cu × Chit I X K) × H) (Pt × Bool)
  let s := Program.right w (Cl × Cu × Chit I X K) H
  let z := p.first.fst H
  let a := ((z.fst (Pt × Bool)).pair ((s.last.fst (Pt × Bool)).pair j.first)).seq
    (installKeys w)
  let y := Program.cases ((p.last.last.fst H).view .chit) a (z.fst (Unit ⊕ I))
  refine (Program.cap (Program.cases (p.last.first.view .cur) y (p.first.fst _))
    (by decide)).asFunction ?_
  rintro ⟨k,s,t⟩;cases s <;> cases t <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
