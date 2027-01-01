import FastLDMI.Blocking.Pipe.Scalar.Inquiry

/-! Place cursors into the common survey array and take a local slice of the answer. The survey may also start directly at the global cap for newly crossing columns. -/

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

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

variable (y : Inquiry n N V W K)

def padded (p : CursorMap n) (i : Fin N) :=
  if d : y.offset ≤ i.val ∧ i.val-y.offset < n then
    p ⟨i.val-y.offset,d.2⟩
  else 0

theorem pad_slot (p : CursorMap n) (i : Fin n) : y.padded p (y.slot i) = p i := by
  have l : y.offset ≤ (y.slot i).val ∧ (y.slot i).val-y.offset < n := by simp [slot]
  rw [padded,dif_pos l]
  congr
  simp [slot]

def scatter (p : CursorMap n) :=
  tabulate (Bound.given N) (fun i => Result.mk (y.padded p i)
    (fetch1+arith1+2*test1+fetch1+pass1))

theorem scatter_eq (p : CursorMap n) : y.scatter p = ⟨y.padded p,3+N*9⟩ :=
  MM.tabulate_uniform (Bound.given N) (y.padded p) _

def gather (p : CursorMap N) :=
  tabulate (Bound.given n) (fun i => Result.mk (p (y.slot i)) (fetch1+arith1+fetch1))

theorem gather_eq (p : CursorMap N) : y.gather p = ⟨fun i => p (y.slot i),3+n*6⟩ :=
  MM.tabulate_uniform (Bound.given n) (fun i => p (y.slot i)) _

def send (F : Finset (Fin n)) (p : CursorMap n) : Result (CursorMap n) :=
  let b := y.jobs F
  let a := y.scatter p
  let t := y.table.run b.value a.value y.steps
  let z := y.gather t.value
  ⟨z.value,fields 3+2*callWith 2+b.cost+a.cost+callWith 4+t.cost+
    callWith 2+z.cost+produce 1⟩

def fresh (F : Finset (Fin n)) : Result (CursorMap n) :=
  let q := alloc n y.steps
  let t := y.send F q.value
  ⟨t.value,fetch1+callWith 2+q.cost+callWith 3+t.cost+produce 1⟩

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
