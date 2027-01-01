import FastLDMI.Movement.Coverage
import FastLDMI.Movement.Time
import FastLDMI.Execution.Roster.Ledger

/-! # Selecting the actual dimension-dependent service table -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Transcript n x y K}

def install {g : Hardware} (v : g.Valid) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Services n x y K :=
  table v (g.program v) (Global.shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out (lowerSource v K (size (labels n x y)))

def action (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Services n x y K :=
  install a.property K n x y

theorem install_coverage {g : Hardware} (v : g.Valid) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Coverage (install v K n x y) (Roster.select v K n x y) :=
  coverage v (g.program v)
    (Global.shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out (lowerSource v K (size (labels n x y)))

theorem covers (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : Coverage (action a K n x y) (Roster.action a K n x y) :=
  install_coverage a.property K n x y

def tokens (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (q : Transcript n x y K) : List Token :=
  letI := test.equality
  q.map (Roster.read ((machine a).selected K n x y) (action a K n x y))

theorem refines (a : IntegerAlgorithm) (test : ZeroOracle z) (q : Transcript n x y K) :
    List.Forall₂ Refines (tokens a test n x y q) (Roster.tokens a test n x y q) := by
  letI := test.equality
  exact (covers a K n x y).stream _ q

end
end FastLDMI.Movement
