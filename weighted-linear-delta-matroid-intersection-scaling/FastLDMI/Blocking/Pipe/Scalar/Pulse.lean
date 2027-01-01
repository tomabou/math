import FastLDMI.Blocking.Pipe.Scalar.ForecastTime

/-! Local replay keeps masks of possible and unresolved columns. The mathematical truth set and true crossing cursors occur only in the specification. -/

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

structure Pulse (n : ℕ) where
  live : Finset (Fin n)
  ask : Finset (Fin n)
  pos : CursorMap n
  cross : CursorMap n

def Reaches (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (j : Fin n) (k : ℕ) :=
  χ j ≠ 0 ∨ ∃ i, A.yes R j i ∧ i.val < k

structure Faithful (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (x : Pulse n) : Prop where
  inner : x.ask ⊆ x.live
  safe : R ⊆ x.live
  known : x.live \ x.ask ⊆ R
  bounded : Below x.pos
  via : ∀ i ∈ x.ask, i ∈ R ↔ Reaches A R χ i (x.pos i)

def Same (x y : Pulse n) (i : Fin n) :=
  (i ∈ x.live ↔ i ∈ y.live) ∧ (i ∈ x.ask ↔ i ∈ y.ask) ∧
    x.pos i = y.pos i ∧ x.cross i = y.cross i

def Confirm (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (y : Pulse n) (i : Fin n) :=
  (y.pos i = 0 → y.cross i = χ i) ∧
  (y.pos i ≠ 0 → ∃ j, A.yes R i j ∧ y.pos i = j.val + 1)

structure Shift (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (x y : Pulse n) : Prop where
  live : y.live ⊆ x.live
  ask : y.ask ⊆ x.ask
  lower : ∀ i, y.pos i ≤ x.pos i
  covers : ∀ i j, A.yes R i j → j.val < x.pos i → j.val < y.pos i
  same : ∀ i ∉ x.ask, Same x y i
  close : ∀ i ∈ x.ask, i ∉ y.ask → Confirm A R χ y i

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
