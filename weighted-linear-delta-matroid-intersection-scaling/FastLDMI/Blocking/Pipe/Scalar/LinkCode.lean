import FastLDMI.Blocking.Pipe.Scalar.ShelfCode

/-! The two class masks are united by one row-axis sweep. The single updated reference and the merged key table are then stored in the directory. -/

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

abbrev LinkKey (X I K : Type) := ActiveTape X I K × X × X

def tieCode : Program w 700 (fun q : LinkKey X I K => tie q.1 q.2.1 q.2.2) := by
  let p := Program.arg w (LinkKey X I K)
  let s := p.first
  let a := p.last.first
  let b := p.last.last
  let book := s.on .tape_book
  let key := book.on .memo_key
  let mask := book.on .memo_mask
  let joined := (mask.rx (key.rx a)).joinBits (mask.rx (key.rx b))
  let out := mask.putX (key.rx a) joined
  let v := (key.joinGates a b).pair out
  let m := ((book.on .memo_used).pair ((book.on .memo_val).pair v)).on .memo
  let r := (s.on .tape_listed).pair ((s.on .tape_child).pair (s.on .tape_spare))
  refine (Program.cap ((m.pair r).on .tape)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x
  simp [tie,Tape.attach,Tape.transfer,link]
  refine ⟨rfl,?_⟩
  funext i;simp [Memo.joined,hold,Function.update_apply]

def repayCode : Program w 760
    (fun q : Ta × Option (X × X) => repay q.1 q.2) := by
  let p := Program.arg w (Ta × Option (X × X))
  let a := (p.first.fst (X × X)).pair (Program.right w _ (X × X))
  refine (Program.cap (Program.opt p.last p.first (a.seq (tieCode w))) (by decide)).asFunction ?_
  rintro ⟨_,l⟩;cases l <;> rfl

namespace Program
variable {w : Zone I X K}

def keyAt {f : P → Ta} {g : P → X} (s : Program w n f) (a : Program w m g) :=
  ((s.on .tape_book).on .memo_key).rx a

def valAt {f : P → Ta} {g : P → X} (s : Program w n f) (a : Program w m g) :=
  ((s.on .tape_book).on .memo_val).rx a

def spare {f : P → Ta} {g : P → X} (s : Program w n f) (a : Program w m g) :=
  (s.on .tape_spare).headD a

def suffixList {f : P → Ta} (s : Program w n f) := (s.on .tape_spare).tail

def recordAt {f : P → Ta} {g h : P → X} (s : Program w n f) (a : Program w m g)
    (b : Program w t h) :=
  (s.pair (a.pair b)).seq (tieCode w)

def saveAt {f : P → Ta} {g : P → X} {h : P → I → K} (s : Program w n f)
    (a : Program w m g) (x : Program w t h) (flag : Bool) :=
  (s.pair (a.pair (s.suffixList.pair (x.pair (Program.flag w _ flag))))).seq (writeCell w)

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
