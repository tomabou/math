import FastLDMI.ServiceSteps.Issued

/-! # Removing any group of frames strictly decreases the measured work -/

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

/-- Charge a whole removed subsequence without identifying equal entries. -/
theorem sublist_budget {α : Type*} (f : α → ℕ) {v w : List α}
    (h : List.Sublist v w) (p : ∀ i ∈ w, 0 < f i) :
    (v.map f).sum + w.length ≤ (w.map f).sum + v.length := by
  induction h with
  | slnil => simp
  | cons a sub ih =>
    specialize ih (fun i u => p i (List.mem_cons_of_mem _ u))
    have k := p a (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
  | cons₂ a sub ih =>
    specialize ih (fun i u => p i (List.mem_cons_of_mem _ u))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem drop_cost {v w : List (Frame n x y K)}
    (p : ∀ i ∈ w, 0 < block a test n x y i)
    (h : List.Sublist v w) (ne : v ≠ w) :
    cost a test n x y (trace v) < cost a test n x y (trace w) := by
  rw [total,total]
  have k := sublist_budget (block (K:=K) a test n x y) (v:=v) (w:=w) h p
  have l := h.length_le
  have b : v.length ≠ w.length := fun e => ne (h.eq_of_length e)
  omega

end
end FastLDMI.ServiceSteps
