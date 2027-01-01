import FastLDMI.Blocking.Pipe.Scalar.PulseStep

/-! Replay one column. A local hit inherits the pending bit of its predecessor. A miss consumes the crossing answer only at a selected root. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

structure Mark where
  possible : Bool
  pending : Bool
  pointer : ℕ

def mark (x : Pulse n) (D : Finset (Fin n)) (θ : CursorMap n)
    (i : Fin n) (d : Option (Fin n)) : Result Mark :=
  match d with
  | some j => ⟨⟨true,decide (j ∈ x.ask),0⟩,test1+fetch1+fetch1+produce 3⟩
  | none =>
    let c := test1+fetch1+test1
    if i ∈ D then ⟨⟨decide (θ i ≠ 0),false,θ i⟩,c+fetch1+test1+produce 3⟩
    else ⟨⟨true,true,0⟩,c+produce 3⟩

def bitWrite (F : Finset (Fin n)) (i : Fin n) (b : Bool) :=
  if b then insert i F else F.erase i

@[simp] theorem bitWrite_self (F : Finset (Fin n)) (i : Fin n) (b : Bool) :
    i ∈ bitWrite F i b ↔ b = true := by cases b <;> simp [bitWrite]

theorem bitWrite_away (d : u ≠ v) (F : Finset (Fin n)) (b : Bool) :
    u ∈ bitWrite F v b ↔ u ∈ F := by cases b <;> simp [bitWrite,d]

def record (x : Pulse n) (i : Fin n) (pos : ℕ) (a : Mark) : Pulse n :=
  ⟨bitWrite x.live i a.possible,bitWrite x.ask i a.pending,
    Function.update x.pos i pos, Function.update x.cross i a.pointer⟩

def submit (x : Pulse n) (D : Finset (Fin n)) (θ : CursorMap n) (i : Fin n)
    (a : Find n) := record x i a.pos (mark x D θ i a.dest).value

def ballot (A : Readout n I K) (L D : Finset (Fin n)) (θ : CursorMap n)
    (i : Fin n) (x : Pulse n) : Result (Pulse n) :=
  if i ∈ L then
    let t := seek A x.live i 0 (x.pos i) 0
    let a := mark x D θ i t.value.dest
    ⟨record x i t.value.pos a.value,
      fetch1+test1+fields 4+fetch1+callWith 6+t.cost+fields 3+
      callWith 5+a.cost+fields 3+4*store1+produce 4⟩
  else ⟨x,fetch1+test1+produce 1⟩

theorem same_record {z : Mark} (d : u ≠ v) : Same x₀ (record x₀ v i z) u := by
  simp only [Same,record,bitWrite_away d,Function.update_of_ne d,iff_self,
    true_and, and_true]

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
