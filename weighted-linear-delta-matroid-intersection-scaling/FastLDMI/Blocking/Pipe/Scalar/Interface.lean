import FastLDMI.Blocking.Pipe.Scalar.Divide

/-! A driver is realized in two entries. The polling entry can only emit a message or block for one argument. The second entry actually consumes that argument and supplies the new state. -/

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

abbrev Output (I O J : Type) := Option (Pulse I O × J)

def poll : Act I P Q R → Output I Q R
  | .need _ => none
  | .give e t => some (e,t)

def accept (p : Driver I P Q R) (x : R × P) : R :=
  match p x.1 with
  | .need f => f x.2
  | .give _ _ => x.1

def report (p : Driver I P Q R) (s : R) := poll (p s)

namespace Program
variable {w : Zone I X K}

def switch {f : P → R} {g : Q → R} (p : Program w n f) (q : Program w m g) :=
  Program.cases (arg w (P ⊕ Q)) (p.snd (P ⊕ Q)) (q.snd (P ⊕ Q))

def matchPair {f : P × Q → J} {g : P × R → J} (p : Program w n f)
    (q : Program w m g) :=
  let a := arg w ((P × (Q ⊕ R)) × Q)
  let b := arg w ((P × (Q ⊕ R)) × R)
  Program.cases (right w P (Q ⊕ R)) ((a.first.first.pair a.last).seq p)
    ((b.first.first.pair b.last).seq q)

def note {f : P → Option Q} {g : P → Option I} {h : P → Bool} (x : Program w n f)
    (y : Program w m g) (z : Program w t h) :=
  (x.pair (y.pair z)).on .pulse

def emit {f : P → Q} {g : P → Option I} (x : Program w n f)
    (y : Program w m g) :=
  x.yes.note y (flag w P false)

def finish {f : P → Pulse I Q} (x : Program w n f) (y : Program w m g) :=
  (x.pair y).yes

def quiet (w : Zone I X K) (P Q : Type) : Program w 20
    (fun _ : P => (pause : Pulse I Q)) :=
  Program.cap (note (no w P Q) (no w P I) (flag w P false)) (by decide)

def silent (x : Program w n f) (R : Type) := (quiet w P R).finish x

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
