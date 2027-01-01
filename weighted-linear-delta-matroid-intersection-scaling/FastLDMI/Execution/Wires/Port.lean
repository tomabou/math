import FastLDMI.Execution.Listing.Compile

/-! # Typed inputs to time-monad procedures

A port can only route its input to one of the declared procedures.
The input of a multi-argument port is a tuple of the existing words.
Neither an output nor a cost can be supplied at a use of a port. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

inductive Port : {X : Type} → (X → CallTree.Payment) → Type → Type → Type 1
  | leaf {A B : Type} (f : A → Pulse B) : Port (fun x => ⟨_,f x⟩) A B
  | start {A B C : Type} (w : Pages A B C) : Port (Page.read w) (A × ℕ) (B × ℕ)
  | expand {A B C : Type} (w : Pages A B C) : Port (Page.read w) (B × ℕ) (B × ℕ)
  | commit {A B C : Type} (w : Pages A B C) : Port (Page.read w) (B × ℕ × ℕ) C
  | ask {A U V X : Type} (w : Session A U V X) : Port (Demand.read w) (A × ℕ × ℕ) U
  | prepare {A U V X : Type} (w : Session A U V X) : Port (Demand.read w) U (Option V)
  | ref {A U V X : Type} (w : Session A U V X) : Port (Demand.read w) V V
  | solve {A U V X : Type} (w : Session A U V X) : Port (Demand.read w) V X
  | reply {A U V X : Type} (w : Session A U V X) : Port (Demand.read w) (A × X) (A × ℕ)

namespace Port

def key : Port k A B → A → X
  | .leaf _, x => x
  | .start _, (a,n) => .start a n
  | .expand _, (b,n) => .expand b n
  | .commit _, (b,s,p) => .commit b s p
  | .ask _, (a,b) => .ask a b
  | .prepare _, u => .prepare u
  | .ref _, v => .ref v
  | .solve _, v => .solve v
  | .reply _, (a,x) => .reply a x

theorem type_ok (p : Port k A B) (x : A) : (k (p.key x)).1 = B := by
  cases p <;> rfl

def issue (p : Port k A B) (x : A) : B × Script X :=
  let u := p.key x
  let q := k u
  (cast (p.type_ok x) q.2.val,input u)

theorem issue_exact (p : Port k A B) (x : A) :
    HEq (p.issue x).1 (k (p.key x)).2.val ∧
    project k (p.issue x).2 = Subcalls.eval (k (p.key x)).2 := by
  exact ⟨cast_heq _ _,rfl⟩
end Port

end
end FastLDMI.Wires
