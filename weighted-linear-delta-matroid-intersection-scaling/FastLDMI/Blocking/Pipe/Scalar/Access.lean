import FastLDMI.Blocking.Pipe.Scalar.Builders

/-! Program fragments for reading the stage configuration. Matrix access is limited to a gated row or an individually guarded expansion of a diagonal row. -/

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

namespace Read

def row (P : Type) : Program w 1 (fun _ : P => w.plan.row.key) := .access .row
def slot (P : Type) : Program w 1 (fun _ : P => w.plan.slot.key) := .access .slot
def ids (P : Type) : Program w 1 (fun _ : P => w.plan.ord) := .access .ids
def base (P : Type) : Program w 1 (fun _ : P => w.plan.base) := .access .base
def suffix (P : Type) : Program w 1 (fun _ : P => w.H) := .access .suffix
def ordinary (P : Type) : Program w 1 (fun _ : P => w.T) := .access .ordinary
def live (P : Type) : Program w 1 (fun _ : P => w.live) := .access .live
def sources (P : Type) : Program w 1 (fun _ : P => w.sources) := .access .sources
def publicNames (P : Type) : Program w 1 (fun _ : P => w.publicNames) := .access .publicNames
def copies (P : Type) : Program w 1 (fun _ : P => w.ports.copyTag) := .access .copies
def inverse (P : Type) : Program w 1 (fun _ : P => frozen w.plan) := .access .inverse
def receipts (P : Type) : Program w 1 (fun _ : P => invoice w.plan w.T) := .access .receipts
def stock (P : Type) : Program w 1 (fun _ : P => w.stock) := .access .stock
def mode (P : Type) : Program w 1 (fun _ : P => w.flag) := .access .mode
def zeroBits (P : Type) : Program w 1 (fun _ : P => (∅ : Finset I)) := .access .zeroBits
def zeroRow (P : Type) : Program w 1 (fun _ : P => (0 : I → K)) := .access .zeroRow

def serial : Program w 4 w.ports.serial :=
  (Program.access (w:=w) .serial).asFunction w.clipped_serial

def stamp : Program w 4 w.stamp :=
  (Program.access (w:=w) .stamp).asFunction w.clipped_stamp

def gated : Program w 4 w.paid := .access .gated

def diag : Program w 127 w.diag := .diagonal

def before : Program w 7 (fun x : I × I => decide (x.2 < x.1)) := by
  refine (Program.access (w:=w) .ordinal).asFunction ?_
  intro x;simp [w.plan.row.increasing.lt_iff_lt]

end Read

namespace Program
variable {w}

def hard {f : P → I} (p : Program w n f) := p.seq (Read.gated w)
def tile {f : P → I} (p : Program w n f) := p.seq (Read.diag w)
def ord {f : P → I} (p : Program w n f) := (Read.ids w P).ri p
def root {f : P → I} (p : Program w n f) := (Read.base w P).ri p

def firstI {f g : P → I} (p : Program w n f) (q : Program w m g) :=
  ((p.pair q).seq (Read.before w)).neg

def testRow {f : P → Finset I} {g : P → I → K} (s : Program w n f)
    (a : Program w m g) := ((Read.row w P).pair (s.pair a)).seq
      (iLoop w 640 (spotCode K w.dia))

def testPair {f : P → Finset I} {g h : P → I → K} (s : Program w n f)
    (a : Program w m g) (b : Program w t h) :=
  ((Read.row w P).pair (s.pair (a.pair b))).seq
    (iLoop w 1800 (probeCode K w.dia))

def collapse {f : P → Finset I} {g : P → I → K} (s : Program w n f)
    (a : Program w m g) :=
  (s.pair a).seq (iLoop w 100 (eraseCode K w.dia))

def subRow {f : P → I} {g h : P → I → K} (k : Program w n f)
    (a : Program w m g) (b : Program w t h) :=
  (k.pair (a.pair b)).seq (iLoop w 150 (triangular K w.dia))

def joinBits {f g : P → Finset I} (p : Program w n f) (q : Program w m g) :=
  (p.pair q).seq (iLoop w 100 (sharedCode K w.dia))

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
