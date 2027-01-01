import FastLDMI.ServiceFees.Calls

/-! # A disjoint partition of all primitives and named calls -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Audit.MarkedTrace (Run)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}

def bare : Action m i K → Option Primitive
  | .inl k => some k
  | .inr _ => none

def named : Action m i K → Option (Named m i K)
  | .inl _ => none
  | .inr k => some k

def primitives (v : List (Fine m i K)) := (v.map route).filterMap bare
def invocations (v : List (Fine m i K)) := (v.map route).filterMap named

theorem separate (p : Bank m i K) (s : Setup m i K) (l : List (Action m i K)) :
    l.length = (l.filterMap bare).length + (l.filterMap named).length ∧
    (l.map (rate p s)).sum = (l.filterMap bare).length +
      ((l.filterMap named).map (namedCost p s)).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons t l ih =>
    cases t <;>
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.filterMap_cons,bare,named,rate] <;>
      omega

theorem split_fine (p : Bank m i K) (s : Setup m i K) (l : List (Fine m i K)) :
    l.length = (primitives l).length + (invocations l).length ∧
    fineCost p s l = (primitives l).length +
      ((invocations l).map (namedCost p s)).sum := by
  have e := separate p s (l.map route)
  have r : rate p s ∘ route = price p s := funext (route_rate p s)
  rw [List.length_map,List.map_map,r] at e
  exact e

end
end FastLDMI.ServiceSteps
