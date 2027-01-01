import FastLDMI.Audit.Mass.Chain
import FastLDMI.Audit.Price.Leaves

/-! # The exact outer clock pays for the number of updates -/

open LDMI
namespace FastLDMI.Audit.Mass
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 420000

variable {K : Type} [Field K] [DecidableEq K] {n x y W d T : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Price.Core n x y K}
open Global.Concrete
variable {f : Forest (Price.seat n x y q)} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : List (Page q)}
    {v : Vouchers} {k : Global.Prices}

theorem command_time (c : Command (Raw.machine p)) : 1 ≤ c.ticks := by
  obtain ⟨x,q,y,t,h⟩ := c
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  change 1 ≤ _ + 1 + _
  omega

theorem paid_request (a : Bottom (Price.seat n x y q))
    (h : Price.leafRequest a ≠ none) : 1 ≤ a.cost := by
  cases a with
  | reduction | scaling => exact (h rfl).elim
  | nested l =>
    cases l with
    | entry | retrieval | finalOp | field => exact (h rfl).elim
    | engine i =>
      cases i with
      | instruction => exact (h rfl).elim
      | command c =>
        change 1 ≤ 0 + c.ticks
        rw [Nat.zero_add]
        exact command_time c

theorem count_calls (l : List (Bottom (Price.seat n x y q))) :
    (l.filterMap Price.leafRequest).length ≤ (l.map Bottom.cost).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases h : Price.leafRequest a with
    | none => exact ih.trans (Nat.le_add_left _ _)
    | some c =>
      rw [List.length_cons,Nat.add_comm]
      exact Nat.add_le_add (paid_request a (by rw [h];simp)) ih

theorem lengthbook (l : List (Page p)) :
    ((l.map Price.sectionOf).flatMap Price.Segment.actions).length = queue l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih]
    change (itinerary a).length + queue l = quantity a + queue l
    rw [itinerary,List.length_map]
    rfl

theorem clock (eq : Price.segments f = l.map Price.sectionOf) : queue l ≤ CallTree.total f := by
  have r : (Price.requests f).length ≤ CallTree.total f := count_calls _
  rw [Price.actions,eq,lengthbook] at r
  exact r


end
end FastLDMI.Audit.Mass
