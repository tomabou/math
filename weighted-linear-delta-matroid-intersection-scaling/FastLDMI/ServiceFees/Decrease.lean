import FastLDMI.ServiceFees.Selected

/-! # Strict decrease and exact preservation on ordered subsequences -/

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

variable {u v w u' v' : List (Op n x y K)}

theorem sublist_le (a : IntegerAlgorithm) (test : ZeroOracle z) (h : List.Sublist v w) :
    bill a test n x y v + w.length ≤ bill a test n x y w + v.length := by
  exact sublist_budget (fee (K:=K) a test n x y) h
    (fun i _ => fee_pos a test n x y i)

theorem length_le (a : IntegerAlgorithm) (test : ZeroOracle z) (w : List (Op n x y K)) :
    w.length ≤ bill a test n x y w := by
  have h := sublist_le a test (List.nil_sublist w)
  simpa only [List.length_nil,Nat.add_zero,bill,List.map_nil,List.sum_nil,zero_add] using h

theorem sublist_strict (a : IntegerAlgorithm) (test : ZeroOracle z)
    (h : List.Sublist v w) (ne : v ≠ w) :
    bill a test n x y v < bill a test n x y w := by
  have k := sublist_le a test h
  have l := h.length_le
  have g : v.length ≠ w.length := fun e => ne (h.eq_of_length e)
  omega

theorem sublist_iff (a : IntegerAlgorithm) (test : ZeroOracle z)
    (h : List.Sublist v w) :
    bill a test n x y v = bill a test n x y w ↔ v = w := by
  constructor
  · intro e
    by_contra u
    exact (sublist_strict a test h u).ne e
  exact fun e => congrArg _ e

end
end FastLDMI.ServiceSteps
