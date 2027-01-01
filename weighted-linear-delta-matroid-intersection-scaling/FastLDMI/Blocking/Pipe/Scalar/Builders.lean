import FastLDMI.Blocking.Pipe.Scalar.ProgramTime

/-! Typed combinators for stack frames, scalar arithmetic and finite-axis lookups. -/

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

namespace Program

def arg (w : Zone I X K) (P : Type) : Program w 1 (@id P) :=
  .fixed (Code.input K P)

def left (w : Zone I X K) (P Q : Type) : Program w 1 (@Prod.fst P Q) :=
  .fixed (Code.left K P Q)
def right (w : Zone I X K) (P Q : Type) : Program w 1 (@Prod.snd P Q) :=
  .fixed (Code.right K P Q)

def fst (p : Program w n f) (J : Type) := (left w P J).seq p
def snd (p : Program w n f) (J : Type) := (right w J P).seq p

def use {g : Q → R} (p : Program w n f) (u : Micro.Atom K g) :=
  p.seq (.fixed (.atom u))

def on {g : Q → R} (p : Program w n f) (e : FrameOp w m g) :=
  p.seq (.make e)

def via {g : Q → R} (p : Program w n f) (e : View w m g) :=
  p.seq (.access e)

def view {g : Q → R} (p : Program w n f) (e : MatchOp w g) :=
  p.seq (.expose e)

def first {f : P → Q × R} (p : Program w n f) := p.seq (left w Q R)
def last {f : P → Q × R} (p : Program w n f) := p.seq (right w Q R)

def yes (p : Program w n f) := p.use .yes
def no (w : Zone I X K) (P Q : Type) : Program w 1 (fun _ : P => (none : Option Q)) :=
  .fixed (.atom (@Micro.Atom.no K _ _ P Q))

def binary {k : Q × R → J} (p : Program w n f) (r : Program w m g) (t : Micro.Atom K k) :=
  (p.pair r).use t

def atIdx {f : P → J → R} (p : Program w n f) (a : Axis J)
    (r : Program w m h) := p.binary r (.read a)

def mem [DecidableEq J] {f : P → Finset J} (p : Program w n f) (a : Axis J)
    (r : Program w m h) := p.binary r (.test a)

def index [DecidableEq J] {f : P → J} (p : Program w n f) (a : Axis J)
    (r : Program w m h) := p.binary r (.eq a)

def ri {f : P → I → R} {g : P → I} (p : Program w n f) (r : Program w m g) :=
  p.atIdx w.dia r
def rx {f : P → X → R} {g : P → X} (p : Program w n f) (r : Program w m g) :=
  p.atIdx w.dex r

def mi {f : P → Finset I} {g : P → I} (p : Program w n f) (r : Program w m g) :=
  p.mem w.dia r
def mx {f : P → Finset X} {g : P → X} (p : Program w n f) (r : Program w m g) :=
  p.mem w.dex r
def isZero {f : P → K} (p : Program w n f) := p.use .isZero
def neg {f : P → Bool} (p : Program w n f) := p.use .not
def conj {f g : P → Bool} (p : Program w n f) (r : Program w m g) := p.binary r .both
def disj {f g : P → Bool} (p : Program w n f) (r : Program w m g) := p.binary r .either

def get {f : P → Option Q} {g : P → Q} (p : Program w n f) (d : Program w t g) :
    Program w (n+3+t+1) (fun x => (f x).getD (g x)) := by
  refine (Program.opt p d (right w _ _)).asFunction ?_
  intro x;cases f x <;> rfl

def present {f : P → Option Q} (p : Program w n f) :=
  p.seq (.fixed (bit K))

def zero (w : Zone I X K) (P : Type) : Program w 1 (fun _ : P => (0 : K)) :=
  .fixed (.atom .zero)
def flag (w : Zone I X K) (P : Type) (v : Bool) : Program w 1 (fun _ : P => v) :=
  .fixed (.atom (.flag v))

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
