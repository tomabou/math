import FastLDMI.Blocking.Pipe.Scalar.ReceiveCode

/-! Label and proxy reads for the second cursor. Finding a proxy means scanning a specific fiber and selecting its last slot in the public order. -/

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

def leftName : Program w 80 (@Face.left I K X) := by
  let t := Program.arg w (Ln × X)
  refine (Program.cap ((Program.expose (w:=w) .face).seq
    ((Program.make .packet_a).switch t.last)) (by decide)).asFunction ?_
  intro x;cases x <;> rfl

def rightName : Program w 100 (Face.right (K:=K) w.plan) := by
  let t := Program.arg w (Ln × X)
  refine (Program.cap ((Program.expose (w:=w) .face).seq
    ((Program.make .packet_b).switch (t.first.on .lane_j).ord))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;cases x <;> rfl

def proxyAt : Program w 450 (fun x : Ta × X => w.plan.proxy x.1 x.2) := by
  let p := Program.arg w (Ta × X)
  let u := p.first.on .tape_listed
  let z := (p.first.on .tape_book).on .memo_key
  let h := (Read.slot w _).pair (u.pair (z.pair p.last))
  exact Program.cap (h.seq (.xLoop w 375 (proxyCode K w.dex))) (by decide)

def replacement : Program w 490 (fun x : Ta × X => w.plan.replace x.1 x.2) :=
  Program.cap ((proxyAt w).get (Program.right w _ X)) (by decide)

def consumeRow : Program w 670
    (fun x : I → K => spot w.plan.row w.live x) :=
  Program.cap ((Read.live w _).testRow (Program.arg w (I → K))) (by decide)

def consumeBlock : Program w 670
    (fun x : I → K => spot w.plan.row w.H x) :=
  Program.cap ((Read.suffix w _).testRow (Program.arg w (I → K))) (by decide)

def fee : Program w 50 (fun x : K => spend (I:=I) (X:=X) w.flag x) := by
  let v := (Read.mode w K).conj (Program.arg w K).isZero.neg
  refine (Program.cap ((Program.no w _ Mt).note (Program.no w _ I) v)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [spend]

namespace Program
variable {w : Zone I X K}

def lhs {f : P → Tb} (p : Program w n f) := (p.on .task_face).seq (leftName w)
def rhs {f : P → Tb} (p : Program w n f) := (p.on .task_face).seq (rightName w)

def proxy {f : P → Ta} {g : P → X} (p : Program w n f) (q : Program w m g) :=
  (p.pair q).seq (proxyAt w)

def replace {f : P → Ta} {g : P → X} (p : Program w n f) (q : Program w m g) :=
  (p.pair q).seq (replacement w)

def off {f : P → Option Q} (p : Program w n f) :
    Program w (n+10+1+1+1) (fun x => decide (f x = none)) := by
  refine p.present.neg.asFunction ?_
  intro x;cases f x <;> rfl

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
