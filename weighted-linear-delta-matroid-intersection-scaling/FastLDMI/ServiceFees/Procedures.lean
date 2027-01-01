import FastLDMI.ServiceFees.Actions

/-! # Lower bounds for page transitions and closed routines -/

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

theorem work_pos (s : Setup m i K) (v : Procedure m i K) :
    0 < (work s v).2.time := by
  cases v with
  | prepare =>
    simp only [work,Global.Cache.Rig.prepare]
    exact link_pos _ _
  | solve =>
    simp only [work,Setup.find,Platter.Concrete.search]
    exact link_pos _ _
  | page α x =>
    cases x <;>
      simp only [work,Listing.Page.read,Pages.fixed,Tier.Tail.startAt,
        Tier.Tail.stepAt,Tier.Tail.finishAt] <;>
      exact link_pos _ _
  | sizes =>
    simp only [work]
    exact link_pos _ _
  | single | advance =>
    simp only [work]
    exact call_pos _
  | high =>
    simp only [work,Movement.high]
    exact link_pos _ _

end
end FastLDMI.ServiceSteps
