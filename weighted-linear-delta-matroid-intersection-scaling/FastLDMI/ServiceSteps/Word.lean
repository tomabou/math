import FastLDMI.ServiceSteps.Dispatch

/-! # The residual control and boundary expressions -/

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

def line (p : Bank m i K) : Boundary.Line m i K → Effect m i K
  | .unit u => ⟨.direct u,[.localStep u]⟩
  | .method g => ⟨.value ⟨_,(Boundary.run p g).val⟩,[.boundary g]⟩

def executeWord (p : Bank m i K) (s : Setup m i K) : Roster.Word m i K → Effect m i K
  | .outer e => ⟨.outer e,[.outer e]⟩
  | .control e => ⟨.control e,[.control e]⟩
  | .line u => line p u
  | .service z x => dispatch s z x

theorem word_paid (p : Bank m i K) (s : Setup m i K) (w : Roster.Word m i K) :
    (executeWord p s w).Meets p s (Roster.read p s.original w) := by
  cases w with
  | outer e => exact ⟨rfl,rfl⟩
  | control e => exact ⟨rfl,rfl⟩
  | line x =>
    cases x with
    | unit => exact ⟨rfl,rfl⟩
    | method => exact ⟨rfl,Nat.add_zero _⟩
  | service z x => exact dispatch_paid p s z x

end
end FastLDMI.ServiceSteps
