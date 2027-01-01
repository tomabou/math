import FastLDMI.ServiceSteps.Charges

/-! # Unique division of the service trace with phase and cost evidence -/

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

def restored (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (q : Transcript n x y K) :=
  cost a test n x y (trace (unfoldCalls a test n x y q)) + residual a test n x y q

def Segments (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) :=
  ∃ ls : List (Transcript n x y K),
    List.Forall₂ (certified a test n x y) (jobs r.operations) ls ∧
    services q = ls.flatten ∧
    ls.map (restored a test n x y) = (jobs r.operations).map Job.ticks ∧
    ∀ v : List (Transcript n x y K), services q = v.flatten →
      v.map (restored a test n x y) = (jobs r.operations).map Job.ticks → v = ls

theorem segments (e : Evaluates a test J s r) (d : Roster.Executes a test J t q) :
    Segments a test r q := by
  letI := test.equality
  obtain ⟨ls,u,k,b,g⟩ := Roster.itemized e d
  have hr : restored (K:=K) a test n x y =
      Roster.spend ((machine a).selected K n x y) (Roster.action a K n x y) :=
    funext (books a test n x y)
  rw [Segments,hr]
  refine ⟨ls,?_,k,b,g⟩
  exact u.imp (fun j q z => certifies a test n x y j q z)

end
end FastLDMI.ServiceSteps
