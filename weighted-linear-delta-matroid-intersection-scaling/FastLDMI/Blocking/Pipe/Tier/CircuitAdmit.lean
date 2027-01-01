import FastLDMI.Blocking.Pipe.Tier.CircuitLink

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]


def admit (a : X) (x : I → K) (s : Table q I K) : Result (Table q I K × Unit) :=
  dispatch (if a ∈ s.used then done () s else add a x s)

def receive (j : Packet I X K) (s : Table q I K) : Result (Table q I K × Unit) :=
  chain (admit j.a j.x s) fun _ s => admit j.b j.y s

def fresh (w : Option (X × (I → K))) (s : Table q I K) : Result (Table q I K × Unit) :=
  dispatch (match w with
    | none => done () s
    | some (a,x) => add a x s)

def load (f : ForkData I X K) (s : Table q I K) : Result (Table q I K × Unit) :=
  dispatch (match f.loan with
    | none => done () s
    | some (a,_) => add a f.value s)

theorem Stores.admit (h : Stores R s b₀) (a : X) (x : I → K) :
    Run R s (PacketLog.admit b₀ a x) (trivialOut I) (Wire.admit a x s) 2 := by
  rw [Wire.admit,h.used,PacketLog.admit]
  split
  · exact (h.done (P:=trivialOut I) trivial).dispatch
  exact (h.add a x).dispatch

theorem Stores.receive (h : Stores R s b₀) (j : Packet I X K) :
    Run R s (PacketLog.putPacket b₀ j) (trivialOut I) (Wire.receive j s) 5 := by
  unfold Wire.receive
  refine (h.admit j.a j.x).chain (m:=2) ?_
  intro s₁ _ _ h₁ _
  exact h₁.admit j.b j.y

theorem Stores.fresh (h : Stores R s b₀) (w : Option (X × (I → K))) :
    Run R s (insertFresh b₀ w) (trivialOut I) (Wire.fresh w s) 2 := by
  cases w with
  | none => exact (h.done (P:=trivialOut I) trivial).dispatch
  | some w => exact (h.add w.1 w.2).dispatch

theorem Stores.load (h : Stores R s b₀) (f : ForkData I X K) :
    Run R s (f.load b₀) (trivialOut I) (Wire.load f s) 2 := by
  unfold Wire.load ForkData.load
  cases f.loan with
  | none => exact (h.done (P:=trivialOut I) trivial).dispatch
  | some w => exact (h.add w.1 f.value).dispatch


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
