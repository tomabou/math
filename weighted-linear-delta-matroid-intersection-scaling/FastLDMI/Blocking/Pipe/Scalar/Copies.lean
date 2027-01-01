import FastLDMI.Blocking.Pipe.Scalar.FrontCode

/-! One-slot relay and prefetch transducers. All invoice computation uses a single externally indexed table lookup after inspecting immediate tags. -/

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

def storeSome : Program w 20 (fun z : Option P × P =>
    match z.1 with | none => some z.2 | some _ => z.1) :=
  Program.cap (Program.opt (Program.left w _ P) (Program.right w _ P).yes
    ((Program.left w (Option P) P).fst P)) (by simp only [Micro.Atom.time];decide)

def simpleRelay {f : P → Pulse I Q} (e : Program w n f) :
    Program w (n+25) (fun z : Option P =>
      match z with | none => none | some x => some (f x,(none : Option P))) := by
  exact Program.cap (Program.opt (Program.arg w (Option P)) (Program.no w _ _)
    ((e.snd (Option P)).finish (Program.no w _ P)))
    (by simp only [Micro.Atom.time];omega)

def relay {f : P → Option I} (p : Program w n f) :
    Compiled w (n+65) (prefetch f) where
  read := ((storeSome w).cap (by omega)).asFunction (by rintro ⟨v,z⟩;cases v <;> rfl)
  look := ((simpleRelay w ((Program.arg w P).emit p)).cap
    (by simp only [Micro.Atom.time];omega)).asFunction (by intro x;cases x <;> rfl)

def firstFee : Program w 100 (preA (K:=K) w.plan w.T) := by
  let p := Program.arg w (Shipment I X K)
  let a := ((Program.arg w (Packet I X K × Bool)).first.on .packet_a).seq
    ((Read.receipts w X).rx (.arg w X))
  refine (Program.cap ((p.first.view .chit).seq (a.switch (Program.no w (Unit ⊕ I) I)))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨x,_⟩;cases x <;> rfl

def secondFee : Program w 100 (preB (K:=K) w.plan w.T) := by
  let p := Program.arg w (Shipment I X K)
  let a := ((Program.arg w (Packet I X K × Bool)).first.on .packet_b).seq
    ((Read.receipts w X).rx (.arg w X))
  refine (Program.cap ((p.first.view .chit).seq (a.switch (Program.no w (Unit ⊕ I) I)))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨x,_⟩;cases x <;> rfl

def leftFee : Program w 45 (postA (K:=K) w.plan w.T) := by
  let p := Program.arg w (Mail X I K)
  let b := (Read.receipts w _).rx (Program.right w (Mail X I K) X)
  refine (Program.cap (Program.opt (p.on .mail_tag) (Program.no w _ I) b)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x
  change (match x.tag with | none => _ | some a => invoice w.plan w.T a) = _
  unfold postA;cases x.tag <;> rfl

def rightFee : Program w 25 (postB (K:=K) w.plan w.T) :=
  Program.cap ((Read.receipts w _).rx ((Program.arg w (Mail X I K)).on .mail_anchor))
    (by simp only [Micro.Atom.time];decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
