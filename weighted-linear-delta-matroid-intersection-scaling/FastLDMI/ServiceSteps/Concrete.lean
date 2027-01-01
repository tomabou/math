import FastLDMI.ServiceSteps.FineWord

/-! # The chosen integer algorithm with both search steps expanded -/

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

abbrev Detail (n x y : ℕ) (K : Type) :=
  ResultBlock (rows (labels n x y)) (labels n x y) K
abbrev Op (n x y : ℕ) (K : Type) := Fine (rows (labels n x y)) (labels n x y) K

def elaborate (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) : List (Detail n x y K) :=
  letI := test.equality
  enterAll ((machine a).selected K n x y) (install a.property K n x y) q

def fee (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) : Op n x y K → ℕ :=
  letI := test.equality
  price ((machine a).selected K n x y) (install a.property K n x y)

def bill (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) := (w.map (fee a test n x y)).sum

def unitCost (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (f : Detail n x y K) := bill a test n x y f.code

theorem bill_eq (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (l : List (Detail n x y K)) :
    bill a test n x y (code l) = (l.map (unitCost a test n x y)).sum := by
  induction l with
  | nil => rfl
  | cons v w ih =>
    change bill a test n x y (v.code ++ code w) =
      unitCost a test n x y v + (w.map (unitCost a test n x y)).sum
    rw [← ih,bill,List.map_append,List.sum_append]
    rfl

end
end FastLDMI.ServiceSteps
