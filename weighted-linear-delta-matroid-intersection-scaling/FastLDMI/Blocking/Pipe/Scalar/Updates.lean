import FastLDMI.Blocking.Pipe.Scalar.BidStage

/-! Scalar array updates by tabulation. A row-valued cell holds a reference. In particular a deferred vector is copied without evaluating any of its entries. -/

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

def putCode (K : Type) [Field K] [DecidableEq K] [DecidableEq P] [Fintype P] (d : Axis P) :
    Code K (110*(d.len+1)) (fun x : (P → Q) × P × Q =>
      Function.update x.1 x.2.1 x.2.2) := by
  let q := Code.input K (((P → Q) × P × Q) × P)
  let test := q.last.index d q.first.last.first
  let old := q.first.first.atIdx d q.last
  refine Code.asFunction (Code.cap (Code.tab d (Code.branch test q.first.last.last old)) ?_) ?_
  · simp only [Micro.Atom.time];ring_nf;omega
  intro x;funext a;simp [Function.update_apply]

def setCode (K : Type) [Field K] [DecidableEq K] [DecidableEq P] [Fintype P] (d : Axis P) :
    Code K (90*(d.len+1)) (fun x : Finset P × P => insert x.2 x.1) := by
  let q := Code.input K ((Finset P × P) × P)
  let test := q.last.index d q.first.last
  refine Code.asFunction (Code.cap (Code.mask d (test.disj (q.first.first.mem d q.last))) ?_) ?_
  · simp only [Micro.Atom.time];ring_nf;omega
  intro x;ext a;simp

namespace Program
variable {w : Zone I X K}

def putX {f : P → X → Q} {g : P → X} {h : P → Q} (b : Program w n f)
    (x : Program w m g) (r : Program w t h) :=
  (b.pair (x.pair r)).seq (.xLoop w 110 (putCode K w.dex))

def setX {f : P → Finset X} {g : P → X} (b : Program w n f) (x : Program w m g) :=
  (b.pair x).seq (.xLoop w 90 (setCode K w.dex))

def setI {f : P → Finset I} {g : P → I} (b : Program w n f) (x : Program w m g) :=
  (b.pair x).seq (.iLoop w 90 (setCode K w.dia))

def empty (w : Zone I X K) (P Q : Type) :
    Program w 1 (fun _ : P => ([] : List Q)) := .access .nil

def init (w : Zone I X K) (P : Type) :
    Program w 1 (fun _ : P => (0 : ℕ)) := .fixed (.atom .init)

def headD {f : P → List Q} {g : P → Q} (x : Program w n f) (y : Program w m g) :=
  (x.pair y).via .head
def cons {g : P → List Q} (x : Program w n f) (y : Program w m g) :=
  (x.pair y).via .store
def single (x : Program w n f) := x.cons (Program.empty w P Q)
def tail {f : P → List Q} (x : Program w n f) := x.via .tail

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
