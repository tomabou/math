import NR15.Balance.Rate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}

def crop (b : Board) (m : ℕ) := Gate.board m (sources b) (active b) b.2.2
def strip (t : Tape) (l k : ℕ) := tape t.1 l (target t) k (trial t)

/-- Extent through a test, number of distinct targets, bounds on
positions and targets, first all and then just black.  The entry
at tests t gives the same bounds on exhaustion of the tape. -/
abbrev Meter := Mem ((ℕ × ℕ) × ℕ × ℕ)
def limit (a : Meter) (j : ℕ) := (a j).1.1
def terms (a : Meter) (j : ℕ) := (a j).1.2
def usage (a : Meter) (j : ℕ) (β : Bool) := if β then (a j).2.2 else (a j).2.1
def quota (u : Spec) (a : Meter) (j : ℕ) :=
  usage a j false * (4*short u) + usage a j true * tall u

def bandSites (c : Board) (lo hi : ℕ) :=
  (sites c).filter fun i => lo ≤ i ∧ i < hi

structure Calibrated (b c : Board) (D : Factors F) (t : Tape) (a : Meter) : Prop where
  last : limit a (tests t) = extent c
  endAt : terms a (tests t) = size t
  row : ∀ j ≤ tests t, extent b ≤ limit a j ∧ limit a j ≤ extent c
  target : ∀ j ≤ tests t, terms a j ≤ size t
  trials : ∀ j < tests t, ∀ i ≤ j,
    (trial t i).2.1 < terms a j ∧ (trial t i).2.2 < terms a j
  support : ∀ j < tests t, ∀ i ≤ j, ∀ k ∈ rows c, limit a j ≤ k →
    leftOf c D t i k = 0 ∧ rightOf c D t i k = 0
  amount : ∀ j ≤ tests t, ∀ β,
    (colored (ink c) (bandSites c (extent b) (limit a j)) β).card +
    (colored (color t) (range (terms a j)) β).card ≤ usage a j β

def receipt (t : Tape) (i : ℕ) := if i = 0 then tests t else i-1
structure Found (b c : Board) (D : Factors F) (t : Tape) (P : Finset ℕ)
    (i : ℕ) (v : Verdict) (a : Meter) (m : ℕ) (mask : Mem Bool) : Prop where
  chosen : Chosen c D t P i v
  low : extent b ≤ m
  high : m ≤ extent c
  through : ∃ j ≤ tests t, receipt t i ≤ j ∧ m = limit a j
  finished : i = 0 → m = extent c
  settled : Settled (crop c m) D mask
  small : Chosen (keep (crop c m) mask) D t P i v


end NR15.Gate
