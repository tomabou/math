import FastLDMI.ServiceSteps.Stream

/-! # Instantiating the instruction set with the chosen algorithm -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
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

abbrev Frame (n x y : ℕ) (K : Type) := Effect (rows (labels n x y)) (labels n x y) K
abbrev Symbol (n x y : ℕ) (K : Type) := Item (rows (labels n x y)) (labels n x y) K

def install {g : Hardware} (v : g.Valid) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Setup (rows (labels n x y)) (labels n x y) K :=
  ⟨g,v,g.program v,_,_,_,Global.shape _ (prepareDims_chosen v.positive n x y),
    (prepareDims g.degree n x y).out,lowerSource v K (size (labels n x y))⟩

theorem install_eq {g : Hardware} (v : g.Valid) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) :
    (install v K n x y).original = Movement.install v K n x y := by
  simp only [install,Setup.original,Movement.install]

def unfoldCalls (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) : List (Frame n x y K) :=
  letI := test.equality
  stream ((machine a).selected K n x y) (install a.property K n x y) q

def ticks (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :
    Symbol n x y K → ℕ :=
  letI := test.equality
  charge ((machine a).selected K n x y) (install a.property K n x y)

def cost (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Symbol n x y K)) := (w.map (ticks a test n x y)).sum

def block (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (f : Frame n x y K) := cost a test n x y f.trace

end
end FastLDMI.ServiceSteps
