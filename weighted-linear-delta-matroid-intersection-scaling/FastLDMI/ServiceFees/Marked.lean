import FastLDMI.ServiceFees.Actions

/-! # Positive costs of all six marked handlers -/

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

theorem marked_pos (s : Setup m i K) (v : Audit.MarkedTrace.Item T I K) :
    0 < Audit.MarkedTrace.ticks s.controller v := by
  cases v with
  | step => exact Nat.zero_lt_one
  | call f =>
    cases f with
    | basis =>
      simp only [Audit.MarkedTrace.ticks,Audit.MarkedTrace.perform,Global.Cache.execute]
      exact link_pos _ _
    | install =>
      simp only [Audit.MarkedTrace.ticks,Audit.MarkedTrace.perform,Setup.controller,
        Global.Concrete.strip,Marked.control,Global.Cache.Rig.side,Global.Cache.Rig.install]
      exact link_pos _ _
    | watch =>
      simp only [Audit.MarkedTrace.ticks,Audit.MarkedTrace.perform,Setup.controller,
        Global.Concrete.strip,Marked.control,Summit.handler,Summit.watch]
      exact link_pos _ _
    | pivot =>
      simp only [Audit.MarkedTrace.ticks,Audit.MarkedTrace.perform,Forward.pivot]
      exact link_pos _ _
    | exchange =>
      simp only [Audit.MarkedTrace.ticks,Audit.MarkedTrace.perform,Setup.controller,
        Global.Concrete.strip,Marked.control,Summit.handler,Summit.pivot]
      exact link_pos _ _
    | next =>
      simp only [Audit.MarkedTrace.ticks,Audit.MarkedTrace.perform,Setup.controller,
        Global.Concrete.strip,Marked.control,Global.Cache.Rig.side,Global.Cache.Rig.next,
        Global.Cache.Rig.adjust]
      exact link_pos _ _

end
end FastLDMI.ServiceSteps
