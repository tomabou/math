import NR15.Root.Events

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}

/-- A physical position stores the incoming and outgoing axes. The three
numbers are the common-input group id, opening time and exclusive expiry. -/
abbrev Place := (Name × Name) × ℕ × ℕ × ℕ
def place (col row : Name) (group born stop : ℕ) : Place := ((col,row),group,born,stop)

/-- Extent, source cutoff, active (including retrospectively visible
positions), and data at a position. Retired positions leave holes. -/
abbrev Board := (ℕ × ℕ) × Mem Bool × Mem Place
def board (extent sources : ℕ) (live : Mem Bool) (data : Mem Place) : Board :=
  ((extent,sources),live,data)
def extent (b : Board) := b.1.1
def sources (b : Board) := b.1.2
def active (b : Board) := b.2.1
def transit (b : Board) (i : ℕ) := decide (i < extent b) && active b i && decide (sources b ≤ i)
def incoming (b : Board) (i : ℕ) := (b.2.2 i).1.1.1
def outgoing (b : Board) (i : ℕ) := (b.2.2 i).1.2.1
def ink (b : Board) (i : ℕ) := (b.2.2 i).1.1.2
def hue (b : Board) (i : ℕ) := (b.2.2 i).1.2.2
def family (b : Board) (i : ℕ) := (b.2.2 i).2.1
def born (b : Board) (i : ℕ) := (b.2.2 i).2.2.1
def expiry (b : Board) (i : ℕ) := (b.2.2 i).2.2.2
def existsAt (b : Board) (i t : ℕ) :=
  decide (i < extent b) && active b i && decide (born b i ≤ t) && decide (t < expiry b i)
def gate (b : Board) (j i : ℕ) :=
  transit b j && decide (i < j) && existsAt b i (born b j)
def axis (b : Board) (D : Factors F) : Columns F := fun j i =>
  if gate b j i then access D (outgoing b i) (incoming b j) else 0

/-- Each distinct terminal gets a local index, including a representative
time of the trial. A sequence of tests may repeat the same index. -/
abbrev Target := Name × ℕ
/-- Serial number, committed prefix size, and two local indices. -/
abbrev Match := (ℕ × ℕ) × ℕ × ℕ
def event (serial takeCount l r : ℕ) : Match := ((serial,takeCount),l,r)
/-- Full consumable count, number of targets, target data,
number of tests, tests in order. -/
abbrev Tape := ℕ × (ℕ × Mem Target) × ℕ × Mem Match
def tape (count size : ℕ) (terms : Mem Target) (tests : ℕ) (trial : Mem Match) : Tape :=
  (count,(size,terms),tests,trial)
def size (t : Tape) := t.2.1.1
def tests (t : Tape) := t.2.2.1
def trial (t : Tape) := t.2.2.2
def target (t : Tape) := t.2.1.2
def color (t : Tape) (i : ℕ) := (target t i).1.2
def endpoint (b : Board) (D : Factors F) (t : Tape) : Columns F := fun j i =>
  if existsAt b i (target t j).2 then access D (outgoing b i) (target t j).1.1 else 0
def leftOf (b : Board) (D : Factors F) (t : Tape) (j : ℕ) :=
  endpoint b D t (trial t j).2.1
def rightOf (b : Board) (D : Factors F) (t : Tape) (j : ℕ) :=
  endpoint b D t (trial t j).2.2

/-- Count consumed and success serial+1. -/
def progress (t : Tape) (id : ℕ) :=
  if id = 0 then (t.1,0) else ((trial t (id-1)).1.2,(trial t (id-1)).1.1+1)
abbrev Verdict := (ℕ × ℕ) × (ℕ × Mem ℕ) × Mem Bool
/-- Projection inputs include the new board before liveness scanning,
the switched-column mask, and exact coefficients Y[row,pivot]. -/
abbrev Change (F : Type) := (Board × Factors F) × Mem Bool × Grid F


end NR15.Gate
