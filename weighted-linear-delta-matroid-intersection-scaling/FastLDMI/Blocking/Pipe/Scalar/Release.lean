import FastLDMI.Blocking.Pipe.Scalar.Concrete

/-! The left relay reads only the public tag. Its output is delivered before erasing the suffix of the left vector in the right relay. The right operand is still a reference at this point. -/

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



local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

variable {src dst : Cursor I X K} {s₀ s₁ : ActiveTape X I K} {q₀ q₁ : TaskB I X K}
    {cold : X → Option I} {ps : List (Option I)} {G : Finset I}
    {ep : Pulse I (Mail X I K)} {tk : Chit I X K} {z : Shipment I X K}
    {r : Physical I X K}

def atLeft (w : Zone I X K) : Driver I Mt Mt (Option Mt) :=
  prefetch (postA w.plan w.T)

def atRight (w : Zone I X K) : Driver I Mt Mt (Option Mt) :=
  prefetch (postB w.plan w.T)

def handOver (w : Zone I X K) : Driver I Mt Mt (Option Mt)
  | none => .need (fun x => some (resolve w.H x))
  | some x => .give (ink (postB w.plan w.T) x) none

def shifted (w : Zone I X K) (p q : Option Mt) := p = q.map (resolve w.H)

theorem left_sim (w : Zone I X K) :
    Sim (atLeft w) (atLeft w) (resolve w.H) (resolve w.H) (shifted w) where
  need := by
    rintro _ x u rfl h
    cases x with
    | none => cases h;exact ⟨some,rfl,fun _ => rfl⟩
    | some => contradiction
  give := by
    rintro _ x e s rfl h
    cases x with
    | none => contradiction
    | some y =>
      cases h
      exact ⟨ink (postA w.plan w.T) y,none,rfl,rfl,rfl⟩

theorem right_sim (w : Zone I X K) :
    Sim (atRight w) (handOver w) (resolve w.H) id Eq where
  need := by
    rintro x _ u rfl h
    cases x with
    | none => cases h;exact ⟨_,rfl,fun _ => rfl⟩
    | some => contradiction
  give := by
    rintro x _ e s rfl h
    cases x with
    | none => contradiction
    | some y =>
      cases h
      exact ⟨ink (postB w.plan w.T) y,none,rfl,rfl,rfl⟩

def releaseCode (w : Zone I X K) : Compiled w 300 (handOver w) where
  read := by
    let p := Program.arg w (Option Mt × Mt)
    let v := (p.last.seq (resolveCode w)).yes
    refine (Program.cap (Program.opt p.first v (p.first.fst Mt))
      (by simp only [Micro.Atom.time];decide)).asFunction ?_
    rintro ⟨j,x⟩;cases j <;> rfl
  look := (((relay w (rightFee w)).look).cap (by decide)).asFunction
    (by intro j;cases j <;> rfl)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
