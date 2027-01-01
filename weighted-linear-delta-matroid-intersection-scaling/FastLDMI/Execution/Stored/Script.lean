import FastLDMI.Execution.Stored.Works
import FastLDMI.Execution.Roster.Detail

/-! # The operand alphabet with finite saved records -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

/-- The complete alphabet depends only on the dimensions and field. -/
def slots (n x y : ℕ) :=
  let i := labels n x y
  Cache.SizePlan.room (rows i) i (Global.size i)

def solver (n x y : ℕ) (K : Type) [Field K] [DecidableEq K] : Slate.Solver K :=
  Cache.SizePlan.solver K (Global.size (labels n x y))

abbrev EntryType (n x y : ℕ) (K : Type) :=
  Instruction (rows (labels n x y)) (labels n x y) K (slots n x y)

abbrev Script (n x y : ℕ) (K : Type) :=
  List (EntryType n x y K)

def lower (test : ZeroOracle z) (n x y : ℕ)
    (j : EntryType n x y K) : Roster.Symbol n x y K :=
  letI := test.equality
  j.word (solver n x y K)

def decode (test : ZeroOracle z) (n x y : ℕ)
    (d : Script n x y K) : Roster.Transcript n x y K :=
  d.map (lower test n x y)

def Ready (test : ZeroOracle z) (n x y : ℕ)
    (q : Roster.Transcript n x y K) :=
  letI := test.equality
  let i := labels n x y
  let σ := solver n x y K
  let k := (slots n x y)
  ∀ v ∈ q, Supported (ResidentAt σ k (columns (rows i) i)) (Prepared σ k) v

def Active (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :=
  letI := test.equality
  Works (clockBook a K n x y) (solver n x y K) (slots n x y)

end
end FastLDMI.Saved
