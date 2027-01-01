import FastLDMI.ServiceFees.Entry
import FastLDMI.ServiceFees.Marked
import FastLDMI.ServiceFees.Procedures
import FastLDMI.Execution.Boundary.Installed

/-! # All instruction prices are positive, even on unreachable arguments -/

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

theorem charge_positive (h : Boundary.Ready p) (s : Setup m i K)
    (v : Item m i K) : 0 < charge p s v := by
  cases v with
  | outer | localStep | control | scalar => exact Nat.zero_lt_one
  | boundary g => exact h.positive g
  | marked b => exact marked_pos s b
  | moving b => exact movement_pos b
  | preset => exact preset_pos s
  | procedure u => exact work_pos s u

theorem price_positive (h : Boundary.Ready p) (s : Setup m i K)
    (v : Fine m i K) : 0 < price p s v := by
  cases v with
  | keep k => exact charge_positive h s k
  | entry k => exact entry_pos s k

end
end FastLDMI.ServiceSteps
