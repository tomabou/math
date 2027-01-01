import FastLDMI.ServiceSteps.Lifts
import FastLDMI.ServiceSteps.Header

/-! # Both sides of a search request, including the exposed-data path -/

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

def reference (x : A) : Steps.Evaluation A := ⟨x,[.load]⟩

def demand (s : Setup m i K) (α : I → ℤ) : DemandT → Effect m i K
  | .ask x b => scalar (Audit.MarkedTrace.ask x b)
  | .prepare x => execute s (.prepare x)
  | .ref x => scalar (reference x)
  | .solve x => execute s (.solve x)
  | .reply x p => marked (Audit.MarkedTrace.respond s.controller α x p)

theorem demand_paid (p : Bank m i K) (s : Setup m i K)
    (α : I → ℤ) (a : DemandT) :
    (demand s α a).Paid p s
      (Listing.Demand.read (Upper.search s.controller s.rig s.find α) a) := by
  cases a with
  | ask x b => exact scalar_paid p s _ _ (Audit.MarkedTrace.ask_exact x b)
  | prepare x => exact execute_paid p s (.prepare x)
  | ref x => exact scalar_paid p s (reference x) (Pulse.ref x) ⟨rfl,rfl⟩
  | solve x => exact execute_paid p s (.solve x)
  | reply x b => exact marked_paid p s _ _ (Audit.MarkedTrace.respond_exact s.controller α x b)

end
end FastLDMI.ServiceSteps
