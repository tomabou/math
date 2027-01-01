import FastLDMI.ServiceSteps.Decode

/-! # The preset precedes all repeated pairs in every batch -/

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

open Roster

def pair : List Roster.Phase := [.prepare,.solve]

theorem repeated (k : ℕ) :
    (rounds k).filterMap visible = (List.replicate (k+1) pair).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rounds,List.filterMap_append,ih]
    conv => rhs; rw [List.replicate_succ,List.flatten_cons]
    rfl

theorem expand_visible (k : ℕ) :
    (List.replicate k Roster.Phase.expand).filterMap visible = List.replicate k .expand := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.filterMap_cons,ih]
    rfl

theorem page_visible (k : ℕ) :
    (pageRun k).filterMap visible = pageRun k := by
  simp only [pageRun,List.filterMap_append,List.filterMap_cons,expand_visible]
  rfl

/-- A single preset is followed by one pair for each iteration of
a batch, including the final iteration. Page operations have no preset. -/
def Shape : Listing.Label i → List Roster.Phase → Prop
  | .rebuild,v | .watch _,v => v = [.setup]
  | .batch _,v => ∃ k, v = .setup :: (List.replicate (k+1) pair).flatten
  | .prepare _,v => ∃ k, v = pageRun k
  | _,v => v = []

theorem shaped {z : Listing.Label i} {D c : ℕ} {u : List Roster.Phase}
    (h : Fits D z u c) : Shape z (u.filterMap visible) := by
  cases z with
  | batch α =>
    obtain ⟨k,rfl,_⟩ := h
    exact ⟨k,congrArg (List.cons Roster.Phase.setup) (repeated k)⟩
  | prepare α =>
    obtain ⟨k,rfl,_⟩ := h
    exact ⟨k,page_visible k⟩
  | _ => obtain ⟨rfl,_⟩ := h; rfl

theorem complete {z : Listing.Label i} {D : ℕ} {w : List (Roster.Word m i K)}
    (p : Bank m i K) (s : Setup m i K) (h : Roster.Complete D z w) :
    Shape z (markers (trace (stream p s w))) := by
  rw [marker_stream]
  exact shaped h.2

end
end FastLDMI.ServiceSteps
