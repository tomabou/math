import FastLDMI.ServiceSteps.Demand

/-! # Charging a setup symbol only on the setup branch -/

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

def rebuild (s : Setup m i K) : Option (Cache.Raw T I K) → Effect m i K
  | none => header s
  | some x => marked (Audit.MarkedTrace.boot s.controller x)

def watch (s : Setup m i K) (α : I → ℤ) : Option (Packet T I K) → Effect m i K
  | none => header s
  | some x => marked (Audit.MarkedTrace.watch s.controller α x)

def batch (s : Setup m i K) (α : I → ℤ) : Option DemandT → Effect m i K
  | none => header s
  | some x => demand s α x

theorem rebuild_paid (p : Bank m i K) (s : Setup m i K) (x : Option (Cache.Raw T I K)) :
    (rebuild s x).Paid p s (s.original .rebuild x) := by
  cases x with
  | none => exact header_paid p s
  | some x => exact marked_paid p s _ _ (Audit.MarkedTrace.boot_exact s.controller x)

theorem watch_paid (p : Bank m i K) (s : Setup m i K) (α : I → ℤ) (x : Option (Packet T I K)) :
    (watch s α x).Paid p s (s.original (.watch α) x) := by
  cases x with
  | none => exact header_paid p s
  | some x => exact marked_paid p s _ _ (Audit.MarkedTrace.watch_exact s.controller α x)

theorem batch_paid (p : Bank m i K) (s : Setup m i K) (α : I → ℤ) (x : Option DemandT) :
    (batch s α x).Paid p s (s.original (.batch α) x) := by
  cases x with
  | none => exact header_paid p s
  | some x => exact demand_paid p s α x

end
end FastLDMI.ServiceSteps
